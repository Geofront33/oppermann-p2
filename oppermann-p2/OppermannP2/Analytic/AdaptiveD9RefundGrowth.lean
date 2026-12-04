import OppermannP2.Analytic.AdaptiveD9RefundReuse

/-! Larger pair gaps can increase the entire original checked refund.
Survival through score 190 caps an original positive pair gap at 622. -/

namespace OppermannP2.AdaptiveD9RefundGrowth

open Finset LegendreP2 SievePointwise
open DyadicPrimeMass (boundary Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (scale halfTableVolume)
open AdaptiveD9RefundReuse (RefundBound)
open private HalfTable.halfTableVolume_nonneg from OppermannP2.HalfTableD9

private theorem score_lower {n A m p : ℕ}
    (hm : m ∈ halfSupport n A (boundary 190)) (hp : p ∈ m.primeFactorsList.dedup) :
    (190:ℝ) ≤ score p := by
  have fac := List.mem_dedup.mp hp
  have lower := (mem_halfSupport.mp hm).2 p (Nat.prime_of_mem_primeFactorsList fac)
    (Nat.dvd_of_mem_primeFactorsList fac)
  have bpos : 0 < boundary 190 := by unfold boundary; positivity
  have logs := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) bpos lower
  have eval : Real.logb 2 (boundary 190) = (190:ℝ)/4 := by
    unfold boundary
    rw [Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [eval] at logs
  unfold score
  linarith

private theorem increase {J Y δ : ℕ} (gap : J=Y+1002+δ) {t : ℝ} (tLo : 380 ≤ t) :
    ((622+(δ:ℝ))/622)*max 0 (1957-955-t) ≤ max 0 ((J:ℝ)-Y-t) := by
  have diff : (J:ℝ)-Y = 1002+δ := by
    have h : (J:ℝ) = (Y:ℝ)+1002+δ := by exact_mod_cast gap
    linarith
  rw [diff]
  by_cases positive : 0 ≤ (1957:ℝ)-955-t
  · rw [max_eq_right positive]
    apply le_max_of_le_right
    have h := mul_nonneg (Nat.cast_nonneg δ : (0:ℝ) ≤ δ) (sub_nonneg.mpr tLo)
    linarith only [h]
  · rw [max_eq_left (le_of_not_ge positive), mul_zero]
    exact le_max_left _ _

private theorem refund_growth {n A m J Y δ : ℕ} (gap : J=Y+1002+δ)
    (hm : m ∈ halfSupport n A (boundary 190)) :
    ((622+(δ:ℝ))/622)*refund 1957 955 m ≤ refund J Y m := by
  have scoreAll (p : ℕ) (hp : p ∈ m.primeFactorsList.dedup) := score_lower hm hp
  unfold refund
  revert scoreAll
  generalize m.primeFactorsList.dedup = ps
  intro scoreAll
  cases ps with
  | nil => simp
  | cons p qs =>
    have sp := scoreAll p (List.mem_cons_self)
    have sq (q : ℕ) (hq : q ∈ qs) := scoreAll q (List.mem_cons_of_mem p hq)
    clear scoreAll
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact add_le_add (increase gap (by linarith [sq q List.mem_cons_self]))
        (ih (fun j hj => sq j (List.mem_cons_of_mem q hj)))

def bumpedWord (Y δ oldWord : ℕ) : ℕ := ((622+δ)*oldWord*955)/(622*Y)

/-- A single directed division certifies the increased word at any
larger score gap, using the same prime pairs and Rosser polynomials. -/
theorem bump {n A J Y δ oldWord : ℕ} (gap : J=Y+1002+δ)
    (prior : RefundBound 1957 955 n A oldWord) :
    RefundBound J Y n A (bumpedWord Y δ oldWord) := by
  let c : ℝ := (622+(δ:ℝ))/622
  have scaleC : 0 ≤ c := by dsimp [c]; positivity
  have divBound : ((bumpedWord Y δ oldWord:ℕ):ℝ)*(622*(Y:ℝ)) ≤ (622+(δ:ℝ))*oldWord*955 := by
    exact_mod_cast Nat.div_mul_le_self ((622+δ)*oldWord*955) (622*Y)
  have dir : (bumpedWord Y δ oldWord:ℝ)*Y ≤ c*((oldWord:ℝ)*955) := by
    dsimp only [c]
    linarith only [divBound]
  have normal : 0 ≤ halfTableVolume n 190 := HalfTable.halfTableVolume_nonneg n 190
  unfold RefundBound at prior ⊢
  calc
    _ ≤ (c*((oldWord:ℝ)*955))*halfTableVolume n 190 := mul_le_mul_of_nonneg_right dir normal
    _ = c*((oldWord:ℝ)*955*halfTableVolume n 190) := by ring
    _ ≤ c*((scale:ℝ)*∑ m ∈ halfSupport n A (boundary 190), halfTent n A m*refund 1957 955 m) :=
      mul_le_mul_of_nonneg_left prior scaleC
    _ = (scale:ℝ)*∑ m ∈ halfSupport n A (boundary 190), halfTent n A m*(c*refund 1957 955 m) := by
      rw [mul_left_comm, mul_sum]
      simp only [mul_left_comm c (halfTent n A _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (refund_growth gap hm)
        (show 0 ≤ halfTent n A m from le_max_left ..)) (Nat.cast_nonneg _)

/-- Reprice all selected boxes and also account for the larger gap. -/
theorem refund_bound (theta : Theta4) (root : ThetaRoot) {n A k J Y δ oldWord : ℕ}
    (height : 2^(1956+k) ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1))
    (gap : J=Y+1002+δ)
    (cert : oldWord ≤ (∑ i ∈ range 614, AdaptiveD9RefundReuse.pairWord k i) + 6969263148) :
    RefundBound J Y n A (bumpedWord Y δ oldWord) := by
  have prior := AdaptiveD9RefundReuse.refund_bound (J := 1957) (Y := 955) theta root height hA
    (by decide) cert
  have e : oldWord*955/955 = oldWord := Nat.mul_div_cancel _ (by decide)
  rw [e] at prior
  exact bump gap prior

end OppermannP2.AdaptiveD9RefundGrowth
