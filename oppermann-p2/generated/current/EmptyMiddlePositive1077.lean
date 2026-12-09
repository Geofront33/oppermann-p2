import EmptyMiddleRay1230
import OddSmallPairMass

/-! A single near-corner density bound pays the positive frequency moment
of the actual empty-middle row family. -/

namespace OppermannP2.EmptyMiddlePositive1077

open Finset Real
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TentTailCount (reference cutoff)
open TailHeight (height2)
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open PrefixCrossedMomentsAudit (dyad G)
open ShiftedIdentityTensor (positivePrice)
open ShiftedIdentityMoments (positiveFactor positiveMoment)
open PositiveNarrowTransport (rho rho_nonneg rho_le_one)
open OddSmallPairMass (nearMass actual_short_card actual_near_mass rounded_near_moment)
open private dyad_add dyad_pos G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open private ratio_power from EmptyMiddleRay1230
open private geom_bound from PositiveNarrowVector

noncomputable section

private def density (k : ℕ) : ℝ := ((nearMass k:ℝ)^2)/2

private theorem density_nonneg (k : ℕ) : 0 ≤ density k := div_nonneg (sq_nonneg _) (by norm_num)

private theorem real_moment :
    (∑ k∈range 16,density k*dyad (-(k:ℝ)/2))+dyad (-(16:ℝ)/2)*G (1/2) ≤ 0.067 := by
  let q : ℝ := 0.707107
  have cmp : (PositiveNarrowVector.q:ℝ) ≤ q := by norm_num [q,PositiveNarrowVector.q]
  have power (k : ℕ) : dyad (-(k:ℝ)/2) ≤ q^k :=
    (ratio_power k).trans (pow_le_pow_left₀ (by norm_num [PositiveNarrowVector.q]) cmp k)
  have other : G (1/2) ≤ (1-q)⁻¹ := geom_bound.trans (inv_anti₀ (by norm_num [q]) (sub_le_sub_left cmp 1))
  have near : (∑ k∈range 16,density k*dyad (-(k:ℝ)/2)) ≤ ∑ k∈range 16,density k*q^k :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (power k) (density_nonneg k)
  have deep := mul_le_mul (power 16) other (G_pos (by norm_num)).le
    (show 0 ≤ q^16 by unfold q; positivity)
  have rational := (Rat.cast_le (K:=ℝ)).mpr rounded_near_moment
  rw [show ((0.067:ℚ):ℝ)=0.067 by norm_num] at rational
  exact (add_le_add near deep).trans (by
    simpa only [q,density,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,
      Rat.cast_sub,Rat.cast_inv,Rat.cast_one,Rat.cast_ofNat,div_eq_mul_inv,
      show ((0.707107:ℚ):ℝ)=0.707107 by norm_num] using rational)

theorem actual_positive_sum {n : ℕ} {terminal : ℕ → ℤ} {r : ℝ} (theta : Theta4)
    (height : 1077 ≤ height2 n) (large : 3 ≤ cutoff n)
    (choices : ∀ q∈ordinarySet (reference n),∃ w>0,(terminal q,w)∈law q)
    (radius : (0.4949:ℝ)*dyad (height2 n/2) ≤ r)
    (T : Finset Cell) (valid : ∀ x∈T,(x.2:ℝ) ≤ 0.1584*height2 n ∧ (x.1:ℝ)+x.2 ≤ 0.55*height2 n) :
    (∑ x∈T,positivePrice (2^x.1) (2^x.2) (dyad (height2 n)) r (rho n terminal x)) ≤
      positiveFactor 0.4949 (height2 n)*(dyad (0.3542*height2 n)*G (1/2)*0.067) := by
  let h := height2 n
  have caps (x : Cell) (hx : x∈T) :
      let k := ⌊0.1584*h-(x.2:ℝ)⌋₊
      rho n terminal x ≤ if k<16 then density k else 1 := by
    intro k
    by_cases active : k<16
    · rw [ite_eq_left active]
      have nonneg : 0 ≤ (0.1584:ℝ)*height2 n-(x.2:ℝ) := sub_nonneg.mpr (valid x hx).1
      have near : (0.1584:ℝ)*height2 n-(x.2:ℝ) < (k:ℝ)+1 := Nat.lt_floor_add_one _
      have near16 : (0.1584:ℝ)*height2 n-(x.2:ℝ) ≤ 16 :=
        near.le.trans (by exact_mod_cast (Nat.succ_le_of_lt active))
      have count := actual_short_card (terminal:=terminal) (k:=x) height near16 large choices
      have moment := actual_near_mass theta height active nonneg near
      have norm : HeadTailPairDensity.mass (OccupiedNarrowBandEnergy.band n 0.4444 x.2) =
          NarrowBandEnergy.harmonic (OccupiedNarrowBandEnergy.band n 0.4444 x.2) := by
        simp only [HeadTailPairDensity.mass,NarrowBandEnergy.harmonic,one_div]
      rw [norm] at count
      have h0 : 0 ≤ NarrowBandEnergy.harmonic (OccupiedNarrowBandEnergy.band n 0.4444 x.2) := by
        unfold NarrowBandEnergy.harmonic
        positivity
      have pay := pow_le_pow_left₀ h0 moment 2
      unfold rho density
      apply (div_le_iff₀ (by positivity : (0:ℝ)<((2^x.2:ℕ):ℝ))).mpr
      refine count.trans ?_
      calc
        _ ≤ ((2^x.2:ℕ):ℝ)*(nearMass k:ℝ)^2/2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pay (by positivity)) (by norm_num)
        _ = _ := by ring
    · rw [ite_eq_right active]
      exact rho_le_one large
  have area := PositiveNarrowRay.crossed_positive T valid 0 16 density (fun _ => 0)
    density_nonneg (fun _ => le_rfl) (rho n terminal) (by
      intro x hx
      simpa only [Nat.not_lt_zero,ite_false,mul_one] using caps x hx)
  have shape : (0.55*height2 n+0.1584*height2 n)/2=0.3542*height2 n := by ring
  have pow0 : dyad (-(0:ℝ)/2)=1 := by norm_num [dyad]
  simp only [shape,Nat.cast_zero,pow0,zero_add,mul_one] at area
  have up := area.trans (mul_le_mul_of_nonneg_left real_moment
    (mul_nonneg (dyad_pos _).le (G_pos (by norm_num)).le))
  let F := positiveFactor 0.4949 h
  have F0 : 0 ≤ F := by unfold F positiveFactor; have := (dyad_pos (-3*h/8)).le; positivity
  calc
    _ ≤ ∑ x∈T,F*(rho n terminal x*dyad ((x.1:ℝ)/2+x.2)) := by
      apply sum_le_sum
      intro x hx
      simpa only [F,positiveMoment,show ∀ a:ℝ,(1/2:ℝ)*a=a/2 by intro a; ring] using
        ShiftedIdentityMoments.positive_le x (by norm_num) (rho_nonneg n terminal x) radius
    _ = F*(∑ x∈T,rho n terminal x*dyad ((x.1:ℝ)/2+x.2)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left up F0

#print axioms actual_positive_sum

end
end OppermannP2.EmptyMiddlePositive1077
