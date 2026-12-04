import OppermannP2.HalfJointChannelMass

/-! Affine interpolation between two checked signed residuals. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Joint (linear linear_ge)
open HalfGreaves.Recurrence (hardWeight_nonneg multiples)

theorem signed_between {Q n A d : ℕ} {base P : Finset ℕ} (w : ℕ→ℝ) (signChoice : Bool)
    {left right target first last : ℝ} (width : left<right) (lo : left≤target) (hi : target≤right)
    (firstBound : signed Q n A d (jointWeight n A base P w left) signChoice ≤ first)
    (lastBound : signed Q n A d (jointWeight n A base P w right) signChoice ≤ last) :
    signed Q n A d (jointWeight n A base P w target) signChoice ≤
      ((right-target)*first+(target-left)*last)/(right-left) := by
  let F (r : ℝ) := signed Q n A d (jointWeight n A base P w r) signChoice
  let K := sign signChoice*hardMass Q n A d (base∪P)
  have shift (r : ℝ) : F r=F left+(r-left)*K := by
    have eq := signed_translate Q n A d base P w left (r-left) signChoice
    rw [show left+(r-left)=r by ring] at eq
    change F r=F left+(r-left)*K
    dsimp only [F,K]
    linear_combination eq
  have affine : F target = ((right-target)*F left+(target-left)*F right)/(right-left) := by
    rw [eq_div_iff (sub_ne_zero.mpr width.ne')]
    rw [shift target,shift right]
    ring
  change F target ≤ _
  rw [affine]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr width.le)
  exact add_le_add (mul_le_mul_of_nonneg_left firstBound (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left lastBound (sub_nonneg.mpr lo))

def interpolatedWord (left right target first last : ℤ) : ℤ :=
  ceilZ ((right-target)*first+(target-left)*last) (right-left).toNat

/-- The signed integer interpolation used by `signedAt`, including
outward rounding for negative tabulated words. -/
theorem signed_between_words {Q n A d : ℕ} {base P : Finset ℕ} (w : ℕ→ℝ) (signChoice : Bool)
    {left right target first last : ℤ} (width : left<right) (lo : left≤target) (hi : target≤right)
    (firstBound : signed Q n A d (jointWeight n A base P w left) signChoice ≤ first)
    (lastBound : signed Q n A d (jointWeight n A base P w right) signChoice ≤ last) :
    signed Q n A d (jointWeight n A base P w target) signChoice ≤
      (interpolatedWord left right target first last:ℝ) := by
  have positive : 0 < (right-left).toNat := by omega
  have den : ((right-left).toNat:ℝ) = (right:ℝ)-(left:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr width.le)
  have enclosure := signed_between (left:=(left:ℝ)) (right:=(right:ℝ)) (target:=(target:ℝ))
    w signChoice (by exact_mod_cast width)
    (by exact_mod_cast lo) (by exact_mod_cast hi) firstBound lastBound
  have round := ceilZ_bound ((right-target)*first+(target-left)*last) positive
  push_cast at round
  rw [den] at round
  exact enclosure.trans round

/-- Moving an earlier residual to a new address charges only the zero-hit mass. -/
theorem signed_at_translated_word {Q n A d : ℕ} {base P : Finset ℕ} (w : ℕ→ℝ) (up : Bool)
    {anchor target atAnchor positive negative : ℤ}
    (stored : signed Q n A d (jointWeight n A base P w anchor) up ≤ atAnchor)
    (forward : hardMass Q n A d (base∪P) ≤ positive)
    (reverse : -hardMass Q n A d (base∪P) ≤ negative) :
    signed Q n A d (jointWeight n A base P w target) up ≤
      (atAnchor+linear (if up then target-anchor else -(target-anchor)) positive negative:ℤ) := by
  have charged := signed_translate_bound (increment:=target-anchor) stored forward reverse
  have location : (anchor:ℝ)+((target:ℝ)-anchor)=target := by ring
  rw [Int.cast_sub,location] at charged
  exact charged

/-- The value at a negative sign can also be read directly from the
zero-hit channel whenever the requested residual is nonnegative. -/
theorem signed_at_negative_fallback {Q n A d : ℕ} {base P : Finset ℕ} (w : ℕ→ℝ) (target : ℕ)
    {cap : ℝ} (cap_nonnegative : 0≤cap) (weights : ∀ p ∈ P,0≤w p ∧ w p≤cap)
    {positive negative : ℤ}
    (forward : hardMass Q n A d (base∪P) ≤ positive)
    (reverse : -hardMass Q n A d (base∪P) ≤ negative) :
    signed Q n A d (jointWeight n A base P w target) false ≤
      (min 0 (linear (-(target:ℤ)) positive negative):ℤ) := by
  have main := (signed_fallback cap_nonnegative (base:=base) Q n A d w weights target).2
  have data : 0 ≤ hardMass Q n A d (base∪P) := by
    unfold hardMass signed multiples
    simp only [sign,ite_true,one_mul]
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg (fun m _ => by split <;> first | exact hardWeight_nonneg .. | positivity)
  rw [signed_eq_hard]
  simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul,Int.cast_min,Int.cast_zero]
  apply le_min
  · exact main.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg target)) data)
  · have rounded := linear_ge (c:=-(target:ℤ)) forward reverse
    rw [Int.cast_neg,Int.cast_natCast] at rounded
    exact main.trans rounded

#print axioms signed_between_words
#print axioms signed_at_negative_fallback

end OppermannP2.HalfTerminalQuadratic
