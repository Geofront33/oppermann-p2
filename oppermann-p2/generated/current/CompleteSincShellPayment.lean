import CompleteSincShellTransport
import OccupiedBoxGeometry

/-! The common-shell moments price the physical high-long comparison
boxes after the four marked and parity groups have been collected. -/

namespace OppermannP2.CompleteSincShellPayment

open Finset Real
open LegendreP2.FullScore (Cell)
open TentTailCount (reference logReference cutoff)
open TailHeight (height2 height2_log)
open PrefixCrossedMomentsAudit (dyad)
open ScoreSieveWordMasks (comparisonCost)
open HeadTailBoxKernel (tailFee)
open private dyad_add dyad_order dyad_pos dyad_inv dyad_rpow cast_axis G_pos
  from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private axis_scaling from ImprovedInverseMoments

noncomputable section

def positiveDyad (h : ℝ) (k : Cell) : ℝ :=
  dyad ((1/2:ℝ)*k.1+k.2-(3/8:ℝ)*h)

def inverseDyad (h : ℝ) (k : Cell) : ℝ :=
  dyad ((5/4:ℝ)*((k.1:ℝ)+k.2)-(3/4:ℝ)*h)

def tailDyad (h r : ℝ) (k : Cell) : ℝ :=
  1024*dyad (2*(k.1:ℝ)+3*(k.2:ℝ))/(π^2*r*dyad h)

def boxExtras (h r : ℝ) (k : Cell) (rho eta : ℝ) : ℝ :=
  eta*(160*rho*positiveDyad h k+140*inverseDyad h k)+tailDyad h r k

theorem boxExtras_eq {n : ℕ} {h r : ℝ} (hread : h = height2 n) (xp : 0 < reference n)
    (k : Cell) (rho eta : ℝ) :
    boxExtras h r k rho eta =
      eta*(160*rho*((2^k.1:ℕ):ℝ)^(1/2:ℝ)*((2^k.2:ℕ):ℝ)/(reference n)^(3/8:ℝ)+
        140*(((2^k.1:ℕ):ℝ)*((2^k.2:ℕ):ℝ))^(5/4:ℝ)/(reference n)^(3/4:ℝ))+
      1024*((2^k.1:ℕ):ℝ)^2*((2^k.2:ℕ):ℝ)^3/(π^2*r*reference n) := by
  have Xread : reference n = dyad h := by
    rw [hread,dyad,rpow_def_of_pos (by norm_num),mul_comm,height2_log,exp_log xp]
  rw [Xread]
  have p := axis_scaling k (a:=1/2) (b:=1) (c:=3/8) (h:=h)
  simp only [rpow_one,one_mul] at p
  have i := axis_scaling k (a:=5/4) (b:=5/4) (c:=3/4) (h:=h)
  rw [←mul_rpow (by positivity) (by positivity)] at i
  rw [show (5/4:ℝ)*k.1+(5/4:ℝ)*k.2 = (5/4:ℝ)*((k.1:ℝ)+k.2) by ring] at i
  have t : ((2^k.1:ℕ):ℝ)^2*((2^k.2:ℕ):ℝ)^3 = dyad (2*(k.1:ℝ)+3*(k.2:ℝ)) := by
    rw [cast_axis,cast_axis,←rpow_natCast,←rpow_natCast,dyad_rpow,dyad_rpow,←dyad_add]
    push_cast
    congr 1
    ring
  have read : (160:ℝ)*rho*((2^k.1:ℕ):ℝ)^(1/2:ℝ)*((2^k.2:ℕ):ℝ)/(dyad h)^(3/8:ℝ)
      = 160*rho*positiveDyad h k := by
    unfold positiveDyad
    rw [←p]
    ring
  have readI : (140:ℝ)*(((2^k.1:ℕ):ℝ)*((2^k.2:ℕ):ℝ))^(5/4:ℝ)/(dyad h)^(3/4:ℝ) =
      140*inverseDyad h k := by unfold inverseDyad; rw [←i]; ring
  unfold boxExtras tailDyad
  rw [read,readI,←t]
  ring

private theorem card_shell (T : Finset Cell) {h : ℝ} (h0 : 0 ≤ h)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h) :
    (T.card:ℝ) ≤ (h+1)^2 := by
  let L := range (⌊h⌋₊+1)
  have subset : T ⊆ L ×ˢ L := by
    intro k hk
    have u : (k.1:ℝ) ≤ h := by linarith only [area k hk, h0, (Nat.cast_nonneg k.2 : (0:ℝ) ≤ k.2)]
    have v : (k.2:ℝ) ≤ h := by linarith only [area k hk, h0, (Nat.cast_nonneg k.1 : (0:ℝ) ≤ k.1)]
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor u)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor v))⟩
  have c := card_le_card subset
  rw [card_product] at c
  simp only [L,card_range] at c
  have realC : (T.card:ℝ) ≤ ((⌊h⌋₊:ℝ)+1)^2 := by
    push_cast at *
    exact_mod_cast (show T.card ≤ (⌊h⌋₊+1)^2 by simpa only [pow_two] using c)
  have b : (⌊h⌋₊:ℝ)+1 ≤ h+1 := by linarith only [Nat.floor_le h0]
  exact realC.trans (pow_le_pow_left₀ (by positivity) b 2)

private theorem tail_each {h r : ℝ} (rad : 0.4949*dyad (h/2) ≤ r)
    (k : Cell) (area : (k.1:ℝ)+k.2 ≤ 0.55*h) (short : (k.2:ℝ) ≤ 0.1584*h) :
    tailDyad h r k ≤ 256*dyad (-0.2416*h) := by
  have r0 : 0 ≤ r := (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.4949) (dyad_pos (h/2)).le).trans rad
  have top : dyad (2*(k.1:ℝ)+3*(k.2:ℝ)) ≤ dyad (1.2584*h) :=
    dyad_order (by linarith only [area,short])
  have den0 : 0 < π^2*(0.4949*dyad (h/2))*dyad h :=
    mul_pos (by have := dyad_pos (h/2); positivity) (dyad_pos h)
  have size : π^2*(0.4949*dyad (h/2))*dyad h ≤ π^2*r*dyad h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rad (sq_nonneg π)) (dyad_pos _).le
  have pull : π^2*(0.4949*dyad (h/2))*dyad h = (π^2*0.4949)*dyad (h/2+h) := by
    rw [dyad_add]
    ring
  unfold tailDyad
  calc
    _ ≤ 1024*dyad (1.2584*h)/(π^2*r*dyad h) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left top (by norm_num)) (by
        have := dyad_pos h; positivity)
    _ ≤ 1024*dyad (1.2584*h)/(π^2*(0.4949*dyad (h/2))*dyad h) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (dyad_pos _).le) den0 size
    _ = (1024/(π^2*0.4949))*dyad (-0.2416*h) := by
      rw [pull]
      have exponent : dyad (1.2584*h)/(dyad (h/2+h)) = dyad (-0.2416*h) := by
        rw [div_eq_mul_inv,dyad_inv,←dyad_add]
        congr 1
        ring
      rw [←exponent]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right CompleteSincShellRay.tail_coefficient (dyad_pos _).le

theorem sum_extras (T : Finset Cell) {h r : ℝ} (h0 : 0 ≤ h)
    (rad : 0.4949*dyad (h/2) ≤ r) (rho eta : Cell → ℝ)
    (rho0 : ∀ k ∈ T, 0 ≤ rho k) (rhoHalf : ∀ k ∈ T, rho k ≤ 1/2)
    (etaCap : ∀ k ∈ T, eta k ≤ 1.644)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (long : ∀ k ∈ T, 0.426*h ≤ (k.1:ℝ))
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ 0.1584*h) :
    (∑ k ∈ T, boxExtras h r k (rho k) (eta k)) ≤ 1.644*CompleteSincShellRay.budget h := by
  have each (k : Cell) (hk : k ∈ T) :
      boxExtras h r k (rho k) (eta k) ≤
        1.644*(80*positiveDyad h k+140*inverseDyad h k)+256*dyad (-0.2416*h) := by
    have p0 : 0 ≤ positiveDyad h k := (dyad_pos _).le
    have i0 : 0 ≤ inverseDyad h k := (dyad_pos _).le
    have localPrice : 160*rho k*positiveDyad h k+140*inverseDyad h k ≤
        80*positiveDyad h k+140*inverseDyad h k := by
      have b := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (rhoHalf k hk) (by norm_num : (0:ℝ) ≤ 160)) p0
      linarith only [b]
    unfold boxExtras
    exact add_le_add (mul_le_mul (etaCap k hk) localPrice (by have := rho0 k hk; positivity) (by norm_num))
      (tail_each rad k (area k hk) (short k hk))
  have p := CompleteSincShellPrices.positive_long_moment T (rho:=fun _ => 1) area long (fun _ _ => le_rfl)
  simp only [one_mul] at p
  change (∑ k ∈ T,positiveDyad h k) ≤ _ at p
  have i := CompleteSincShellPrices.inverse_moment T h0 area short
  change (∑ k ∈ T,inverseDyad h k) ≤ _ at i
  have t := mul_le_mul_of_nonneg_right (card_shell T h0 area)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) (dyad_pos (-0.2416*h)).le)
  have a := mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 80)
  have b := mul_le_mul_of_nonneg_left i (by norm_num : (0:ℝ) ≤ 140)
  have c := mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 1.644)
  calc
    _ ≤ ∑ k ∈ T, (1.644*(80*positiveDyad h k+140*inverseDyad h k)+256*dyad (-0.2416*h)) :=
      sum_le_sum each
    _ ≤ 1.644*(80*(dyad (-0.038*h)*2*PrefixCrossedMomentsAudit.G (1/2))+
          140*(dyad (-0.0625*h)*PrefixCrossedMomentsAudit.G (5/4)*(0.1584*h+1)))+
        (h+1)^2*(256*dyad (-0.2416*h)) := by
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      exact add_le_add c (by linarith only [t])
    _ ≤ _ := by
      unfold CompleteSincShellRay.budget
      have t0 := mul_nonneg (sq_nonneg (h+1)) (dyad_pos (-0.2416*h)).le
      nlinarith only [t0]

theorem paid_extras {n : ℕ} {r V : ℝ} (height : 1077 ≤ height2 n)
    (rad : 0.4949*dyad (height2 n/2) ≤ r)
    (volume : 0.56 ≤ V*((31/250:ℝ)*logReference n))
    (T : Finset Cell) (rho eta : Cell → ℝ)
    (rho0 : ∀ k ∈ T, 0 ≤ rho k) (rhoHalf : ∀ k ∈ T, rho k ≤ 1/2)
    (etaCap : ∀ k ∈ T, eta k ≤ 1.644)
    (area : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*height2 n)
    (long : ∀ k ∈ T, 0.426*height2 n ≤ (k.1:ℝ))
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ 0.1584*height2 n) :
    let J := tailFee 1 (comparisonCost (ShiftedTailTransport.comparisonAddressSize n))
    J*(∑ k ∈ T, r*boxExtras (height2 n) r k (rho k) (eta k)) ≤ 0.00005460*(r*V) := by
  intro J
  let h := height2 n
  have h0 : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1077).trans height
  have Lp : 0 < logReference n := by
    rw [←height2_log]
    exact mul_pos ((by norm_num : (0:ℝ)<1077).trans_le height) (log_pos (by norm_num))
  have r0 : 0 ≤ r := (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.4949) (dyad_pos (h/2)).le).trans rad
  have V0 : 0 ≤ V := (pos_of_mul_pos_left ((by norm_num : (0:ℝ)<0.56).trans_le volume) (by positivity)).le
  have Jread : 1.644*J = CompleteSincShellRay.fee n := by
    unfold J CompleteSincShellRay.fee ShiftedAddresses.paddedSize ShiftedTailTransport.comparisonAddressSize
    rw [max_comm]
  have J0 : 0 ≤ J := by
    have address : 1 ≤ ShiftedTailTransport.comparisonAddressSize n :=
      (by norm_num : (1:ℝ) ≤ 1000000).trans (le_max_right _ _)
    have cost : 0 ≤ comparisonCost (ShiftedTailTransport.comparisonAddressSize n) := by
      unfold comparisonCost
      exact add_nonneg (by norm_num) (mul_nonneg (by norm_num) (log_nonneg address))
    change 0 ≤ comparisonCost (ShiftedTailTransport.comparisonAddressSize n)*
      (2*comparisonCost (ShiftedTailTransport.comparisonAddressSize n)+1)^2
    positivity
  have B0 : 0 ≤ CompleteSincShellRay.budget h := by
    unfold CompleteSincShellRay.budget
    have d₁ := (dyad_pos (-0.038*h)).le
    have d₂ := (dyad_pos (-0.0625*h)).le
    have d₃ := (dyad_pos (-0.2416*h)).le
    have g₁ := (G_pos (by norm_num : (0:ℝ) < 1/2)).le
    have g₂ := (G_pos (by norm_num : (0:ℝ) < 5/4)).le
    positivity
  have fit : 1 ≤ V*(((31/250:ℝ)/0.56)*logReference n) := by linarith only [volume]
  have sumBound := sum_extras T h0 rad rho eta rho0 rhoHalf etaCap area long short
  calc
    _ = (J*r)*(∑ k ∈ T,boxExtras h r k (rho k) (eta k)) := by rw [←mul_sum]; ring
    _ ≤ (J*r)*(1.644*CompleteSincShellRay.budget h) :=
      mul_le_mul_of_nonneg_left sumBound (mul_nonneg J0 r0)
    _ = r*CompleteSincShellRay.fee n*CompleteSincShellRay.budget h := by rw [←Jread]; ring
    _ ≤ (r*CompleteSincShellRay.fee n*CompleteSincShellRay.budget h)*
        (V*(((31/250:ℝ)/0.56)*logReference n)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left fit (by rw [←Jread]; positivity :
        0 ≤ r*CompleteSincShellRay.fee n*CompleteSincShellRay.budget h)
    _ = (((31/250:ℝ)/0.56)*logReference n*CompleteSincShellRay.fee n*CompleteSincShellRay.budget h)*(r*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (CompleteSincShellRay.normalized_high height) (mul_nonneg r0 V0)

#print axioms boxExtras_eq
#print axioms sum_extras
#print axioms paid_extras

end
end OppermannP2.CompleteSincShellPayment
