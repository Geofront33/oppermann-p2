import OppermannP2.HalfJointChannels
import OppermannP2.HalfTerminalQuadraticWords

/-! The fallback, extrapolation and truncation offers used alongside the quadratic one. -/

namespace OppermannP2.HalfTerminalQuadratic

open Finset LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Joint (linear linear_ge hits actual emptyWeight singleWeight value)
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.BlockSieve (divisor)
open LegendreP2.Joint.Direct25 (term)
open HalfGreaves.Recurrence (hardWeight hardWeight_nonneg multiples)
open private half_candidate from OppermannP2.HalfJointChannels

theorem marked_fallback_words {Q n A d : ℕ} {base P : Finset ℕ} (w : ℕ→ℝ)
    {a b baseWord positive negative : ℤ} (cap_nonnegative : 0≤b)
    (weights : ∀ p∈P,0≤w p ∧ w p≤b) (baseBound : hardMass Q n A d base ≤ baseWord)
    (newPositive : hardMass Q n A d (base∪P) ≤ positive)
    (newNegative : -hardMass Q n A d (base∪P) ≤ negative) :
    signed Q n A d (jointWeight n A base P w a) true ≤
        (b*baseWord+linear (a-b) positive negative:ℤ) ∧
      signed Q n A d (jointWeight n A base P w a) false ≤ (linear (-a) positive negative:ℤ) := by
  have nonnegative : (0:ℝ) ≤ b := by exact_mod_cast cap_nonnegative
  have fallback := signed_fallback nonnegative (base:=base) Q n A d w weights a
  constructor
  · rw [Int.cast_add,Int.cast_mul]
    have shift := linear_ge (c:=a-b) newPositive newNegative
    rw [Int.cast_sub] at shift
    exact fallback.1.trans (add_le_add (mul_le_mul_of_nonneg_left baseBound nonnegative) shift)
  · rw [signed_eq_hard]
    simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul]
    have shift := linear_ge (c:=-a) newPositive newNegative
    rw [Int.cast_neg] at shift
    exact fallback.2.trans shift

private theorem zero_residual_nonnegative {Q n A d : ℕ} {base P : Finset ℕ}
    (w : ℕ→ℝ) (weights : ∀ p∈P,0≤w p) : signed Q n A d (jointWeight n A base P w 0) true≥0 := by
  unfold signed multiples
  simp only [sign,ite_true,one_mul]
  apply mul_nonneg (by positivity)
  apply sum_nonneg
  intro m _
  split
  · unfold jointWeight
    apply mul_nonneg (hardWeight_nonneg n A base m)
    unfold actual value singleWeight
    simp only [mul_zero,zero_add]
    split
    · exact sum_nonneg (fun p hp => weights p (mem_filter.mp hp).1)
    · exact le_rfl
  · exact le_rfl

/-- A nonnegative constant term permits extrapolation by the ratio of two positive residuals. -/
theorem marked_scale_word {Q n A d : ℕ} {base P : Finset ℕ} (w : ℕ→ℝ)
    {anchor target previous : ℤ} (positive : 0<anchor) (ordered : anchor≤target)
    (weights : ∀ p∈P,0≤w p)
    (old : signed Q n A d (jointWeight n A base P w anchor) true ≤ previous) :
    signed Q n A d (jointWeight n A base P w target) true ≤ (ceilZ (target*previous) anchor.toNat:ℝ) := by
  let G (r : ℝ) := signed Q n A d (jointWeight n A base P w r) true
  have zero : 0≤G 0 := zero_residual_nonnegative w weights
  have affine (r : ℝ) : G r=G 0+r*hardMass Q n A d (base∪P) := by
    simpa only [G,zero_add,sign,ite_true,one_mul] using signed_translate Q n A d base P w 0 r true
  have hp : (0:ℝ)<anchor := by exact_mod_cast positive
  have ho : (anchor:ℝ)≤target := by exact_mod_cast ordered
  have size : (0:ℝ) ≤ target := hp.le.trans ho
  have bound : G target≤(target:ℝ)*previous/anchor := by
    apply (le_div_iff₀ hp).mpr
    change G anchor ≤ previous at old
    have rhs := mul_le_mul_of_nonneg_left old size
    rw [affine (anchor:ℝ)] at rhs
    rw [affine (target:ℝ)]
    nlinarith only [rhs,mul_nonneg (sub_nonneg.mpr ho) zero]
  have cut := ceilZ_bound (target*previous) (show 0<anchor.toNat by omega)
  have den : (anchor.toNat:ℝ)=anchor := by exact_mod_cast Int.toNat_of_nonneg positive.le
  push_cast at cut
  rw [den] at cut
  exact bound.trans cut

/-- The integer Bonferroni offer, with the optional extra layer needed when the residual becomes negative. -/
theorem marked_truncation_word {Q n A d top : ℕ} {base P B : Finset ℕ} {g : Group}
    (up : Bool) (j : ℕ) (disjoint : Disjoint P B) (w : ℕ→ℝ) (weights : ∀ p∈P,0≤w p)
    (a b : ℤ) (nonnegative : 0≤b) (mark : ∀ p∈B,w p=b)
    (cert : GroupCertificate Q top B g 1) (hQ : 0<Q)
    (cop : ∀ p∈B,d.Coprime p) (valid : legal up j B.card) (room : j*g.score≤top)
    (word : ℕ→ℤ) (correction : ℤ) (correction_nonnegative : 0≤correction)
    (earlier : ∀ i ≤ j, ∀ U∈B.powersetCard i,
      signed Q n A (d*divisor U) (jointWeight n A base P w ((a:ℝ)-i*b)) (flip up i) ≤ word i)
    (extra : j<B.card → 0<((j+1:ℕ):ℤ)*b-a →
      ∃ z : ℤ, (j+1)*g.score≤top ∧
        (∀ U∈B.powersetCard (j+1), hardMass Q n A (d*divisor U) (base∪P) ≤ z) ∧
        (((j+1:ℕ):ℤ)*b-a)*addterm Q g z (j+1) ≤ correction) :
    signed Q n A d (jointWeight n A base (P∪B) w a) up ≤
      ((∑ i∈range (j+1),term Q g word i)+correction:ℤ) := by
  simpa only [Nat.cast_one,Int.natCast_one,one_mul] using half_candidate (Y:=1) up j
    disjoint w weights a b nonnegative mark cert hQ cop valid room word correction correction_nonnegative
    (by simpa only [Nat.cast_one,one_mul] using earlier)
    (by simpa only [Int.natCast_one,one_mul,hardMass] using extra)

#print axioms marked_fallback_words
#print axioms marked_scale_word
#print axioms marked_truncation_word

end OppermannP2.HalfTerminalQuadratic
