import ShiftedTailTransport
import Batteries.Tactic.OpenPrivate

/-! A column chart that retains the test equivalence before imposing
coprimality. The identity rectangle may contain rows and columns with
common factors, so its false masks must be justified at this level. -/

namespace OppermannP2.PivotRectangleSupport

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open EulerScoreLaw (law)
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSievePhysical ScoreSieveWordMasks
open HeadTailCoefficient (Checks signedAxes)
open HeadTailPhysicalCuts (WeakOrder)
open HeadTailAddresses (addressLimit)
open HeadTailFoldTransport (topKey botKey)
open ShiftedTailTransport ShiftedActualProjection
open private short_read_at long_read_at from ShiftedTailTransport
open scoped Classical

noncomputable section

def RetainsTests (n s : ℕ) (boundary : ℝ) (terminal : ℕ → ℤ) (k : Cell)
    (C : Cuts n false) : Prop :=
  ∀ m ∈ tailRowsAt n boundary terminal k, ∀ c ∈ tailColsAt n boundary terminal k false,
    testsAt n s boundary terminal C m c ↔ Checks n s terminal boundary (HeadTailCoefficient.decoded n m c) ∧
      WeakOrder n terminal m c

/-- The same pair of comparison cuts used in the identity fold is valid
on the entire rectangular support of nonempty middle columns. -/
theorem exists_retained_cuts {n s : ℕ} {boundary : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : Theta4) (height : 124 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p) :
    ∃ C : Cuts n false, RetainsTests n s boundary terminal k C := by
  have positive : 0 < addressLimit n := Nat.ceil_pos.mpr (by
    unfold HeadTailAddresses.addressSize
    linarith only [height])
  have pick (c : ℕ) : ∃ U < addressLimit n, ∃ L < addressLimit n,
      ∀ m ∈ tailRowsAt n boundary terminal k, c ∈ tailColsAt n boundary terminal k false →
        (columnTestAt n s boundary terminal U L m c ↔
          Checks n s terminal boundary (HeadTailCoefficient.decoded n m c) ∧ WeakOrder n terminal m c) := by
    by_cases inCols : c ∈ tailColsAt n boundary terminal k false
    · obtain ⟨_,legal,_,_,middle⟩ := long_read_at large inCols
      have nonempty : ScoreSievePhysicalPackets.columnWord n c ≠ [] := by simpa using middle
      have markPositive : 1 ≤ mark n c := by
        rcases mem_insert.mp legal with one | prime
        · simp [one]
        · exact (mem_markedPrimes.mp prime).1.one_lt.le
      obtain ⟨U,hU,L,hL,read⟩ := ShiftedPhysicalCuts.tail_checks_at (s := s) (b := boundary)
        theta height choices markPositive nonempty
      refine ⟨U,hU,L,hL,fun m hm _ => ?_⟩
      obtain ⟨rowOK,_,_,rest,word⟩ := short_read_at large hm
      simpa only [columnTestAt,columnGuardAt,pairTest,endKey,ite_eq_right nonempty,
        topKey,botKey,word,List.drop_succ_cons,List.drop_zero,and_assoc] using
        (read m (headPrime m) (pivotPrime m) rest rowOK word).symm
    · exact ⟨0,positive,0,positive,fun _ _ hc => (inCols hc).elim⟩
  choose U hU L hL support using pick
  exact ⟨⟨U,L,hU,hL⟩,fun m hm c hc => support c m hm hc⟩

/-- The stronger chart also has the original exact coprime coefficient
readout. The extra equivalence is retained for the signed identity term. -/
theorem coefficient_eq {n s m c : ℕ} {boundary : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    {C : Cuts n false} (chart : RetainsTests n s boundary terminal k C)
    (height : 1 ≤ logReference n) (bhi : boundary ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (hm : m ∈ tailRowsAt n boundary terminal k) (hc : c ∈ tailColsAt n boundary terminal k false) :
    coefficientAt n s boundary terminal (m,c) =
      if m.Coprime c ∧ testsAt n s boundary terminal C m c then
        signedAxes n m c*(orderWeight n terminal m c).re else 0 := by
  obtain ⟨rv,_,_,rest,word⟩ := short_read_at large hm
  obtain ⟨cv,_,_,_,middle⟩ := long_read_at large hc
  have nonempty : ScoreSievePhysicalPackets.columnWord n c ≠ [] := by simpa using middle
  have low := long_is_low_at large (mem_filter.mp hc).1
  have head : (ScoreSievePhysicalPackets.rowWord m).take 1 ≠ [] := by simp [word]
  have tail : (ScoreSievePhysicalPackets.rowWord m).drop 1 ≠ [] := by simp [word]
  have read := ShiftedPhysicalCuts.tail_weight_with_order_at (s := s)
    height bhi large choices rv cv low head nonempty tail
  rw [coefficient_of_low_column_at large low,read]
  simp only [orderWeight,ite_eq_right nonempty]
  exact if_congr (and_congr_right fun _ => (chart m hm c hc).symm) rfl rfl

/-- Any row condition implied by a passing pair can be installed in the
identity rectangle without changing its actual signed value. -/
theorem restrict_identity_rows {n A B s : ℕ} {boundary : ℝ} {terminal : ℕ → ℤ}
    {C : Cuts n false} {rows cols : Finset ℕ} (rowProp : ℕ → Prop) [DecidablePred rowProp]
    (required : ∀ m ∈ rows, ∀ c ∈ cols, testsAt n s boundary terminal C m c → rowProp m) :
    foldGroupOn n A B s boundary terminal C 1 rows cols =
      foldGroupOn n A B s boundary terminal C 1 (rows.filter rowProp) cols := by
  unfold foldGroupOn
  simp only [ScoreSieveCoprime.dividedAxis_one,one_mul,sum_filter]
  apply sum_congr rfl
  intro m hm
  by_cases good : rowProp m
  · simp only [ite_eq_left good]
  · rw [ite_eq_right good]
    apply sum_eq_zero
    intro c hc
    have no : ¬ testsAt n s boundary terminal C m c := fun yes => good (required m hm c hc yes)
    simp only [payoffAt,ite_eq_right no]

theorem restrict_identity_of_checks {n A B s : ℕ} {boundary : ℝ} {terminal : ℕ → ℤ}
    {k : Cell} {C : Cuts n false} {rows cols : Finset ℕ}
    (chart : RetainsTests n s boundary terminal k C)
    (rowsSub : rows ⊆ tailRowsAt n boundary terminal k)
    (colsSub : cols ⊆ tailColsAt n boundary terminal k false)
    (rowProp : ℕ → Prop) [DecidablePred rowProp]
    (required : ∀ m ∈ rows, ∀ c ∈ cols,
      Checks n s terminal boundary (HeadTailCoefficient.decoded n m c) →
      WeakOrder n terminal m c → rowProp m) :
    foldGroupOn n A B s boundary terminal C 1 rows cols =
      foldGroupOn n A B s boundary terminal C 1 (rows.filter rowProp) cols :=
  restrict_identity_rows rowProp fun m hm c hc pass =>
    let data := (chart m (rowsSub hm) c (colsSub hc)).mp pass
    required m hm c hc data.1 data.2

#print axioms exists_retained_cuts
#print axioms coefficient_eq
#print axioms restrict_identity_of_checks

end
end OppermannP2.PivotRectangleSupport
