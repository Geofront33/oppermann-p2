import OppermannP2.Analytic.AdaptiveD9IntegratedReciprocal
import OppermannP2.Analytic.AdaptiveD9LocalMass

/-! Reprice a full marked-prime bit using the integrated short reciprocal
bound and Abel summation. -/

namespace OppermannP2.AdaptiveD9IntegratedMarkMass

open Finset Real LegendreP2
open LegendreP2.DusartReduction
open LegendreP2.DyadicPrimeMass (log_bounds)
open FinePrimeMass (boundary boundary_log block_geometry)
open private weighted_prefix_error from OppermannP2.Analytic.AdaptiveD9LocalMass
open private round_div from OppermannP2.Analytic.PrimeMass
open private JointDusart.log_pow_div_sqrt from OppermannP2.Analytic.JointDusart

noncomputable section

set_option Elab.async false
set_option maxRecDepth 12000

def radius (a : ℕ) : ℝ := 63*(a:ℝ)/(8000*(2:ℝ)^(a/32:ℕ))

theorem prefix_error {a : ℕ} (alo : 752 ≤ a) {t : ℝ}
    (inside : t ∈ Set.Icc (boundary a) (boundary (a+16))) :
    D t-D (boundary a) ≤ radius a := by
  let A := boundary a
  let M := boundary (a+8)
  have apos : 0 < A := by unfold A boundary; positivity
  have least : (2:ℝ)^25 ≤ A := by
    unfold A boundary
    rw [←rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (752:ℝ) ≤ (a:ℝ) := by exact_mod_cast alo
    push_cast
    linarith
  have first : A ≤ M := FineD9.boundary_mono (by omega)
  have span (k : ℕ) : log (boundary (k+8))-log (boundary k) ≤ 1/2 := by
    rw [boundary_log,boundary_log]
    push_cast
    have eq : (((k:ℝ)+8)/16)*log 2-(k:ℝ)/16*log 2=log 2/2 := by ring
    rw [eq]
    linarith only [log_two_lt_d9]
  have la : 26 ≤ log A := by
    have geom := block_geometry (show a < a+16 by omega) (by omega) (show 26 ≤ 69*a/1600 by omega)
    exact (show (26:ℝ) ≤ ((69*a/1600:ℕ):ℝ) by exact_mod_cast (show 26 ≤ 69*a/1600 by omega)).trans geom.2.2.1
  let c := log A/sqrt A
  have positive : 0 ≤ c := div_nonneg (by linarith only [la]) (sqrt_nonneg _)
  have error : D t-D A ≤ 0.18*c := by
    by_cases low : t ≤ M
    · have lt := (log_le_log (apos.trans_le inside.1) low)
      have w : log t-log A ≤ 1/2 := (sub_le_sub_right lt _).trans (span a)
      have h := (abs_le.mp (SchoenfeldUpstream.short_reciprocal_integrated TailPrimeInputsRH.rh
        least inside.1 w)).2
      linarith only [h,positive]
    · have mt : M ≤ t := le_of_not_ge low
      have lt := log_le_log ((apos.trans_le first).trans_le mt) inside.2
      have w : log t-log M ≤ 1/2 := (sub_le_sub_right lt _).trans (by
        simpa only [Nat.add_assoc] using span (a+8))
      have left := (abs_le.mp (SchoenfeldUpstream.short_reciprocal_integrated TailPrimeInputsRH.rh
        least first (span a))).2
      have right := (abs_le.mp (SchoenfeldUpstream.short_reciprocal_integrated TailPrimeInputsRH.rh
        (least.trans first) mt w)).2
      have mono : log M/sqrt M ≤ c := by
        have h := JointDusart.log_pow_div_sqrt (k:=1) (by decide) apos
          ((by norm_num : (2:ℝ)*(1:ℕ) ≤ 26).trans la) first
        simpa only [pow_one] using h
      linarith only [left,right,mono]
  have logA : log A ≤ 0.7*a/16 := by
    rw [show log A = (a:ℝ)/16*log 2 from boundary_log a]
    have lp : (0:ℝ) ≤ (a:ℝ)/16 := by positivity
    have log2 : log (2:ℝ) ≤ 0.7 := by linarith only [log_two_lt_d9]
    exact (mul_le_mul_of_nonneg_left log2 lp).trans_eq (by ring)
  have sqrtA : (2:ℝ)^(a/32:ℕ) ≤ sqrt A := by
    apply Real.le_sqrt_of_sq_le
    rw [←pow_mul,←rpow_natCast]
    unfold A boundary
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (32*(a/32:ℕ):ℝ) ≤ a := by exact_mod_cast (Nat.mul_div_le a 32)
    push_cast
    linarith
  apply error.trans
  calc
    0.18*c ≤ 0.18*((0.7*a/16)/((2:ℝ)^(a/32:ℕ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (div_le_div_of_nonneg_right logA (sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) sqrtA)
    _ = radius a := by unfold radius; ring

private def signedWord (Q a b Y : ℕ) : ℤ :=
  let d := b-a
  Int.subNatNat (Elementary.up (Q*d) a) (Q*d^2/(2*a^2)) +
    (Elementary.up (Q*d^3) (3*a^3):ℤ) + (Elementary.up (63*a*Q) (8000*2^(a/32)):ℤ) -
      ((Q*d/Y:ℕ):ℤ)

def word (Q a b Y : ℕ) : ℕ := (signedWord Q a b Y).toNat

/-- The height-independent part of the signed reciprocal debit. -/
def baseWord (Q a b : ℕ) : ℤ := signedWord Q a b 0

theorem word_eq_base (Q a b Y : ℕ) :
    word Q a b Y = (baseWord Q a b - ((Q*(b-a)/Y:ℕ):ℤ)).toNat := by
  simp [word,baseWord,signedWord]

theorem word_sound (Q : ℕ) {a b Y : ℕ} (alo : 752 ≤ a) (order : a < b) (span : b ≤ a+16)
    (top : b ≤ Y) :
    (Q:ℝ)*(∑ p ∈ FinePrimeMass.block a b,(1-log p/log (boundary Y))/p) ≤ word Q a b Y := by
  obtain ⟨ha,ab,_,_,ratio⟩ := block_geometry order span (by omega)
  have cap : log (boundary b) ≤ log (boundary Y) := by rw [boundary_log,boundary_log]; gcongr
  have basic := weighted_prefix_error ha ab (show 0 ≤ radius a by unfold radius; positivity) cap
    (fun t ht => prefix_error alo ⟨ht.1,ht.2.trans (FineD9.boundary_mono span)⟩)
  have a0 : 0 < a := by omega
  have y0 : 0 < Y := by omega
  let d := b-a
  have bd : (d:ℝ) = (b:ℝ)-a := Nat.cast_sub order.le
  have shape : (log (boundary b)-log (boundary a))/log (boundary Y) = (d:ℝ)/Y := by
    rw [boundary_log,boundary_log,boundary_log,bd]
    field_simp [(log_pos (by norm_num : (1:ℝ)<2)).ne']
  rw [ratio,shape,←bd] at basic
  have expo := (log_bounds (by positivity : 0 ≤ (d:ℝ)/a)).2
  have bound := mul_le_mul_of_nonneg_left
    (basic.trans (add_le_add (sub_le_sub_right expo _) le_rfl)) (Nat.cast_nonneg Q)
  have r0 := (round_div (Q*d) a a0).2
  have r1 := (round_div (Q*d^2) (2*a^2) (by positivity)).1
  have r2 := (round_div (Q*d^3) (3*a^3) (by positivity)).2
  have r3 := (round_div (63*a*Q) (8000*2^(a/32)) (by positivity)).2
  have r4 := (round_div (Q*d) Y y0).1
  push_cast at r0 r1 r2 r3 r4
  have trunc : (signedWord Q a b Y:ℝ) ≤ (word Q a b Y:ℕ) := by
    unfold word
    exact_mod_cast Int.self_le_toNat (signedWord Q a b Y)
  refine le_trans ?_ trunc
  unfold signedWord
  change _ ≤ ((Int.subNatNat (Elementary.up (Q*d) a) (Q*d^2/(2*a^2)) +
    (Elementary.up (Q*d^3) (3*a^3):ℤ) + (Elementary.up (63*a*Q) (8000*2^(a/32)):ℤ) -
      ((Q*d/Y:ℕ):ℤ):ℤ):ℝ)
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_subNatNat]
  unfold FinePrimeMass.block
  unfold radius at bound
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow] at r0 r1 r2 r3 r4 bound ⊢
  exact by linarith only [r0,r1,r2,r3,r4,bound]

theorem firstWord : word HalfTable.scale 772 784 3888 = 108529954761 := by decide +kernel

theorem firstBlock : (HalfTable.scale:ℝ)*
    (∑ p ∈ FinePrimeMass.block 772 784,(1-log p/log (boundary 3888))/p) ≤ 108529954761 := by
  have estimate := word_sound HalfTable.scale (a:=772) (b:=784) (Y:=3888)
    (by decide) (by decide) (by decide) (by decide)
  exact estimate.trans_eq (congrArg (fun x : ℕ => (x:ℝ)) firstWord)

#print axioms prefix_error
#print axioms word_sound
#print axioms firstBlock

end

end OppermannP2.AdaptiveD9IntegratedMarkMass
