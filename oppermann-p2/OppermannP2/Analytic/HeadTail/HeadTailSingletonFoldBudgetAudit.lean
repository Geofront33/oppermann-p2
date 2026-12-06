import OppermannP2.Analytic.HeadTail.HeadTailSingletonBudgetAudit
import OppermannP2.Analytic.HeadTail.HeadTailTailFoldAggregateAudit
import OppermannP2.Analytic.HeadTail.HeadTailExceptionalPriceAudit

/-! Active singleton folds use the original dyadic box geometry and the
same convergent divisor moments as the two-prime tail. -/

namespace OppermannP2.HeadTailSingletonBudget

open Finset Real
open TentTailCount (cutoff reference logReference)
open HeadTailIdentityPrice (positiveMoment inverseMoment)
open HeadTailLowFootprint (height2 boxes)
open HeadTailExceptional (headShortCoordinates)
open HeadTailLowScalar (diagonalMultiplier positiveMultiplier inverseMultiplier diagonalRoot foldedWidth)
open HeadTailTailFoldPrice (diagonalWeight low_fold_positive_mass low_fold_inverse_mass)
open PrefixCrossedMomentsAudit (dyad)
open ScoreSieveCoprime (quotientBase)
open LegendreP2.FullScore (Cell)
open ScoreSievePhysicalAxes (ordinarySet)
open EulerScoreLaw (law)
open private lambda from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit
open private height2_log from OppermannP2.Analytic.HeadTail.HeadTailLowFootprintAudit
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section

/-- First sum the relevant moment on each active set of boxes, then
charge the convergent wheel mass once. -/
private theorem sum_weighted_prices (E : Finset ℕ) (T : ℕ → Finset Cell)
    (w : ℕ → ℝ) (f : Cell → ℝ) {S C : ℝ} (weight0 : ∀ e∈E, 0 ≤ w e) (S0 : 0 ≤ S)
    (perWheel : ∀ e∈E, (∑ k∈T e,f k) ≤ S) (weightSum : (∑ e∈E,w e) ≤ C) :
    (∑ e∈E, w e * ∑ k∈T e,f k) ≤ C*S := by
  calc
    _ ≤ ∑ e∈E,w e * S := sum_le_sum fun e he => mul_le_mul_of_nonneg_left (perWheel e he) (weight0 e he)
    _ = (∑ e∈E,w e)*S := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right weightSum S0

/-- Global singleton nonidentity payment. Each active fold is priced in
its physical rectangle, but its degree and prime-side cap are pre-fold. -/
theorem sum_folded_prices {n A B : ℕ} {terminal : ℕ → ℤ} (E : Finset ℕ) (T : ℕ → Finset Cell)
    (large : 3 ≤ cutoff n) (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (wheel : ∀ e∈E,4001 ≤ e)
    (occupied : ∀ e∈E, ∀ k∈T e, k∈boxes n 0 terminal ∧ (headShortCoordinates n terminal k).Nonempty)
    (limits : ∀ e∈E,∀ k∈T e,e ≤ 2*2^k.1 ∧ e ≤ 2*2^k.2)
    (radius : lambda*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    (∑ e∈E,∑ k∈T e,HeadTailBoxKernel.quotientPrice n A B e (2^k.1) (2^k.2)
      (1/quotientBase (2^k.1) e) 1) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*foldedBody (height2 n) := by
  let h := height2 n
  let r : ℝ := halfRadius (B-A)
  let L := logReference n
  let d := 3.464102*diagonalMultiplier h*dyad (-h/4)
  let p := 10.392306*positiveMultiplier h*dyad (-3*h/8)
  let u := 41.03246*inverseMultiplier h*dyad (-3*h/4)
  let wP (e : ℕ) := (e:ℝ)^(-(3/2):ℝ)
  let wU (e : ℕ) := (e:ℝ)^(-(9/4):ℝ)
  have L0 : 0 < L := by unfold L; linarith only [height]
  have scale : logReference n = h*log 2 := (height2_log n).symm
  have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have h0 : 0 ≤ h := div_nonneg L0.le log0
  have budget0 : 0 ≤ r/L := div_nonneg (by positivity) L0.le
  have d0 : 0 ≤ d := by
    unfold d diagonalMultiplier
    rw [←scale]
    have v := (dyad_pos (-h/4)).le
    positivity
  have p0 : 0 ≤ p := by
    unfold p positiveMultiplier
    rw [←scale]
    have v := (dyad_pos (-3*h/8)).le
    positivity
  have u0 : 0 ≤ u := by
    unfold u inverseMultiplier
    rw [←scale]
    have v := (dyad_pos (-3*h/4)).le
    positivity
  have inside (e : ℕ) (he : e∈E) (k : Cell) (hk : k∈T e) :
      HeadTailBoxKernel.quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) 1 ≤
        (r/L)*(d*(wP e*diagonalWeight r k)+p*(wP e*positiveMoment 1 k)+u*(wU e*inverseMoment 1 k)) :=
    HeadTailTailFoldAggregate.point_price k xp height scale zero_le_one ((by decide : 0 < 4001).trans_le (wheel e he))
      (limits e he k hk).1 (limits e he k hk).2 radius
  have D := HeadTailTailFoldPrice.diagonal_sum E T xp height choices wheel
    (fun e he _ hk => (occupied e he _ hk).1) radius
  have P := sum_weighted_prices E T wP (positiveMoment 1)
    (fun _ _ => rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (sq_nonneg (3.41422:ℝ)) (dyad_pos (0.337*h)).le)
    (fun e he => (opposite_sums (T e) large xp height choices (occupied e he)).1) (low_fold_positive_mass E wheel)
  have U := sum_weighted_prices E T wU (inverseMoment 1)
    (fun _ _ => rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.72548*6.2853) (dyad_pos (0.7185*h)).le)
    (fun e he => (opposite_sums (T e) large xp height choices (occupied e he)).2) (low_fold_inverse_mass E wheel)
  have collect :
      (∑ e∈E,∑ k∈T e,(r/L)*(d*(wP e*diagonalWeight r k)+p*(wP e*positiveMoment 1 k)+u*(wU e*inverseMoment 1 k))) =
      (r/L)*(d*(∑ e∈E,wP e*∑ k∈T e,diagonalWeight r k) +
        p*(∑ e∈E,wP e*∑ k∈T e,positiveMoment 1 k) +
        u*(∑ e∈E,wU e*∑ k∈T e,inverseMoment 1 k)) := by
    simp only [sum_add_distrib,←mul_sum]
  have powersD : dyad (-h/4)*dyad (0.22295*h)=dyad (-0.02705*h) := by
    rw [←dyad_add,show -h/4+0.22295*h= -0.02705*h by ring]
  have powersP : dyad (-3*h/8)*dyad (0.337*h)=dyad (-0.038*h) := by
    rw [←dyad_add,show -3*h/8+0.337*h= -0.038*h by ring]
  have powersU : dyad (-3*h/4)*dyad (0.7185*h)=dyad (-0.0315*h) := by
    rw [←dyad_add,show -3*h/4+0.7185*h= -0.0315*h by ring]
  apply (sum_le_sum (fun e he => sum_le_sum (fun k hk => inside e he k hk))).trans
  rw [collect]
  have summarize := add_le_add (add_le_add (mul_le_mul_of_nonneg_left D d0)
    (mul_le_mul_of_nonneg_left P p0)) (mul_le_mul_of_nonneg_left U u0)
  apply mul_le_mul_of_nonneg_left (summarize.trans_eq ?_) budget0
  unfold d p u foldedBody
  rw [←powersD,←powersP,←powersU]
  ring


/-- The column factor of the actual singleton fold is at most the
coefficient reserved by the low-mark scalar. -/
theorem sum_folded_prices_paid {n A B : ℕ} {terminal : ℕ → ℤ} (E : Finset ℕ)
    (T : ℕ → Finset Cell) (large : 3 ≤ cutoff n) (xp : 0 < reference n)
    (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (wheel : ∀ e∈E,4001 ≤ e)
    (occupied : ∀ e∈E,∀ k∈T e,k∈boxes n 0 terminal ∧ (headShortCoordinates n terminal k).Nonempty)
    (limits : ∀ e∈E,∀ k∈T e,e ≤ 2*2^k.1 ∧ e ≤ 2*2^k.2)
    (radius : lambda*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    0.896*(∑ e∈E,∑ k∈T e,HeadTailBoxKernel.quotientPrice n A B e (2^k.1) (2^k.2)
      (1/quotientBase (2^k.1) e) 1) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(1.162075*foldedBody (height2 n)) := by
  let S := ∑ e∈E,∑ k∈T e,HeadTailBoxKernel.quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) 1
  have nn : 0 ≤ S := sum_nonneg (fun e _ => sum_nonneg (fun k _ =>
    HeadTailBoxKernel.quotientPrice_nonneg n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) 1 zero_le_one))
  have cap : S ≤ ((halfRadius (B-A):ℝ)/logReference n)*foldedBody (height2 n) :=
    sum_folded_prices E T large xp height choices wheel occupied limits radius
  change (0.896:ℝ)*S ≤ _
  exact ((mul_le_mul_of_nonneg_right (show (0.896:ℝ) ≤ 1.162075 by norm_num) nn).trans
    (mul_le_mul_of_nonneg_left cap (by norm_num))).trans_eq (by ring)

/-- On an active nonidentity singleton fold, the divisor is exactly
the physical row prime and the short quotient is the unit. -/
theorem active_head_fold_unit {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (active : e ∈ HeadTailExceptional.headActiveFolds n terminal k) :
    e ∈ headShortCoordinates n terminal k ∧
      ScoreSieveCoprime.dividedAxis (headShortCoordinates n terminal k) e = ({1}:Finset ℕ) := by
  have egt : 1 < e := (by decide : 1 < 4001).trans_le (HeadTailExceptional.head_fold_wheel active)
  have h := HeadTailExceptional.divided_head_short (n:=n) (terminal:=terminal) (k:=k) egt
  have live := (mem_filter.mp active).2.2.1
  by_cases mem : e∈headShortCoordinates n terminal k
  · exact ⟨mem,h.trans (ite_eq_left mem)⟩
  · rw [h,ite_eq_right mem] at live
    simp at live

/-- The actual singleton wheel and occupied fold boxes spend precisely
the reserved folded part of the scalar budget. -/
theorem head_active_fold_budget {n A B : ℕ} {terminal : ℕ → ℤ} (T : Finset Cell)
    (large : 3 ≤ cutoff n) (xp : 0 < reference n) (height : 1000 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (covered : T⊆boxes n 0 terminal)
    (radius : lambda*dyad (height2 n/2) ≤ (halfRadius (B-A):ℝ)) :
    0.896*(∑ e∈HeadTailExceptional.headWheel n terminal T,
      ∑ k∈HeadTailExceptional.headFoldBoxes n terminal T e,
        HeadTailBoxKernel.quotientPrice n A B e (2^k.1) (2^k.2) (1/quotientBase (2^k.1) e) 1) ≤
      ((halfRadius (B-A):ℝ)/logReference n)*(1.162075*foldedBody (height2 n)) := by
  let E := HeadTailExceptional.headWheel n terminal T
  let F := HeadTailExceptional.headFoldBoxes n terminal T
  have wheel (e : ℕ) (he : e∈E) : 4001 ≤ e := by
    obtain ⟨k,_,live⟩ := mem_biUnion.mp he
    exact HeadTailExceptional.head_fold_wheel live
  have occupied (e : ℕ) (_ : e∈E) (k : Cell) (hk : k∈F e) :
      k∈boxes n 0 terminal ∧ (headShortCoordinates n terminal k).Nonempty := by
    obtain ⟨hit,active⟩ := mem_filter.mp hk
    exact ⟨covered hit,⟨e,(active_head_fold_unit active).1⟩⟩
  have limits (e : ℕ) (_ : e∈E) (k : Cell) (hk : k∈F e) :
      e ≤ 2*2^k.1 ∧ e ≤ 2*2^k.2 :=
    HeadTailExceptional.head_fold_limits large (mem_filter.mp hk).2
  exact sum_folded_prices_paid E F large xp height choices wheel occupied limits radius

#print axioms sum_folded_prices
#print axioms sum_folded_prices_paid
#print axioms active_head_fold_unit
#print axioms head_active_fold_budget

end
end OppermannP2.HeadTailSingletonBudget
