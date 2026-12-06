import OppermannP2.Analytic.HeadTail.HeadTailAddressesAudit
import OppermannP2.Analytic.HeadTail.HeadTailCoefficientAudit

/-! Comparison coordinates for the actual physical axes. -/

namespace OppermannP2.HeadTailPhysicalCuts

open Real Finset TentTailCount HeadTailAddresses HeadTailLowCuts HeadTailCoefficient
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSieveShiftedAssembly ScoreSieveWordMasks
open ScoreSieveLevels (base marked)
open EulerScoreLaw (law charge)
open HeadTailFoldWheel (tailOrderWeight)
open LegendreP2.NestedGeometry («after»)
open LegendreP2.NestedWeights (accepted)
open ScoreSieveScoreGeometry (Pieces)
open private tail_order_zero from OppermannP2.Analytic.HeadTail.HeadTailCoefficientAudit
open scoped Classical

noncomputable section

def columnLevel (n s c : ℕ) : ℕ :=
  capAt (base (logReference n)-s) (fun p => marked (logReference n) p-s) (mark n c)

def columnMode (n c : ℕ) : Bool := markChecked (mark n c)

def suffixMode (n c : ℕ) : Bool := «after» (!columnMode n c) (columnWord n c)

private def pieces (short mid : List ℕ) : Pieces (short.take 1 ++ mid ++ short.drop 1) :=
  ⟨short.take 1, mid, short.drop 1, rfl⟩

def WeakOrder (n : ℕ) (terminal : ℕ → ℤ) (m c : ℕ) : Prop :=
  (HeadTailDecodedSupport.joined (decoded n m c) 1).Pairwise
    (fun p q => actualKey terminal q ≤ actualKey terminal p)

set_option maxHeartbeats 400000 in
/-- The two intervals can be chosen for the whole physical column
before any short coordinate is supplied. -/
theorem tail_checks {n s c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 1000 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (markPositive : 1 ≤ mark n c) (midNonempty : columnWord n c ≠ []) :
    let key := actualKey terminal
    let mid := columnWord n c
    let lvl := columnLevel n s c
    let markLog := log (mark n c:ℝ)
    let cap := b*logReference n
    let D := addressLimit n
    ∃ upper < D, ∃ lower < D,
      ∀ (m head pivot : ℕ) (rest : List ℕ), rowOK n m → rowWord m = head :: pivot :: rest →
        ((Checks n s terminal b (decoded n m c) ∧ WeakOrder n terminal m c) ↔
          mark n c ∈ allMarks (reference n) ∧ fits markLog cap mid ∧
            (top key mid ≤ key head ∧ key head < upper) ∧
            (lower ≤ key pivot ∧ key pivot < bot key mid + 1) ∧
            residualLeft n terminal (suffixMode n c) head (pivot :: rest) < residualRight n lvl mid) := by
  intro key mid lvl markLog cap D
  have midOrdinary (p : ℕ) (h : p ∈ mid) : p ∈ ordinarySet (reference n) := (mem_col_word.mp h).2
  have midOrdered : mid.Pairwise (fun p q => key q ≤ key p) :=
    key_order_of_prime_order choices midOrdinary (Finset.pairwise_sort ..)
  obtain ⟨_,_,upper,upperBound,lower,lowerBound,read⟩ := column_cuts theta height choices (columnMode n c)
    lvl (level_le_base height markPositive) markLog cap mid midNonempty midOrdinary midOrdered
  refine ⟨upper,upperBound,lower,lowerBound,?_⟩
  intro m head pivot rest valid word
  let a := decoded n m c
  have rowOrdinary : ∀ p ∈ head :: pivot :: rest, p ∈ ordinarySet (reference n) := by
    intro p hp
    rw [← word] at hp
    exact row_word_prime valid hp
  have ordinary : a.2.1 ∪ a.2.2 ⊆ ordinarySet (reference n) := by
    intro p hp
    exact (mem_union.mp hp).elim (fun h => valid.2.2 h) (fun h => (mem_inter.mp h).2)
  have rowOrdered : (head :: pivot :: rest).Pairwise (fun p q => key q ≤ key p) := by
    rw [← word]
    exact key_order_of_prime_order choices (fun _ => row_word_prime valid) (Finset.pairwise_sort ..)
  have tests := read head pivot rest (rowOrdinary head List.mem_cons_self)
    (rowOrdinary pivot (by simp)) (fun p hp => rowOrdinary p (by simp [hp])) rowOrdered
  have ordering : WeakOrder n terminal m c ↔
      ([head] ++ mid ++ pivot::rest).Pairwise (fun p q => key q ≤ key p) := by
    change (((rowWord m).take 1) ++ mid ++ (rowWord m).drop 1).Pairwise _ ↔ _
    rw [word]
    rfl
  have routeRead : HeadTailPhysical.Route markLog cap (HeadTailKeyFibre.decodedPieces a 1) ↔
      HeadTailPhysical.Route markLog cap (⟨[head],mid,pivot::rest,rfl⟩ : Pieces ([head]++mid++pivot::rest)) := by
    change HeadTailPhysical.Route markLog cap (pieces (rowWord m) mid) ↔ _
    rw [word]
    rfl
  have rankRead : accepted (fun l q => l-charge q) (fun l q => terminal q < l) (lvl:ℤ)
      (columnMode n c) (HeadTailDecodedSupport.joined a 1) ↔
      accepted (fun l q => l-charge q) (fun l q => terminal q < l) (lvl:ℤ)
        (columnMode n c) ([head]++mid++pivot::rest) := by
    change accepted _ _ _ _ ((rowWord m).take 1 ++ mid ++ (rowWord m).drop 1) ↔ _
    rw [word]
    rfl
  have checkRead : Checks n s terminal b a ∧ WeakOrder n terminal m c ↔
      mark n c ∈ allMarks (reference n) ∧
        (WeakOrder n terminal m c ∧ HeadTailPhysical.Route markLog cap (HeadTailKeyFibre.decodedPieces a 1) ∧
          accepted (fun l q => l-charge q) (fun l q => terminal q < l) (lvl:ℤ)
            (columnMode n c) (HeadTailDecodedSupport.joined a 1)) :=
    ⟨fun ⟨check, order⟩ => ⟨check.mark,order,check.route,check.passes⟩,
      fun ⟨mark,order,route,rank⟩ => ⟨⟨mark,ordinary,route,rank⟩,order⟩⟩
  have result := checkRead.trans
    (and_congr_right (fun _ => (and_congr ordering (and_congr routeRead rankRead)).trans tests))
  constructor
  · intro h
    obtain ⟨marked, headInterval, tailInterval, fitsColumn, rank⟩ := result.mp h
    exact ⟨marked, fitsColumn, headInterval, tailInterval, rank⟩
  · rintro ⟨marked, fitsColumn, headInterval, tailInterval, rank⟩
    exact result.mpr ⟨marked, headInterval, tailInterval, fitsColumn, rank⟩

/-- The guarded normalization already vanishes outside weak order.
Inserting that order into the local check permits a direct rewrite by
the two-interval characterization. -/
theorem tail_weight_with_order {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (xp : 0 < reference n) (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : log (mark n c:ℝ) ≤ b*logReference n)
    (head : (rowWord m).take 1 ≠ []) (mid : columnWord n c ≠ []) (tail : (rowWord m).drop 1 ≠ []) :
    physicalCoefficient n s b terminal m c =
      if m.Coprime c ∧ (Checks n s terminal b (decoded n m c) ∧ WeakOrder n terminal m c) then
        signedAxes n m c * (tailOrderWeight n terminal m c).re else 0 := by
  rw [tail_physical_coefficient xp height large choices rowValid colValid low head mid tail]
  by_cases ordered : WeakOrder n terminal m c
  · simp only [ordered, and_true]
  · simp only [tail_order_zero rowValid choices head mid tail ordered, Complex.zero_re, mul_zero, ite_self]

/-- The exact physical coefficient in a tail rectangle is read from
two key intervals, one residual rank comparison, and column guards. -/
theorem tail_column {n s c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (xp : 0 < reference n)
    (height : 1000 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (colValid : columnOK c) (markPositive : 1 ≤ mark n c)
    (low : log (mark n c:ℝ) ≤ b*logReference n) (midNonempty : columnWord n c ≠ []) :
    let key := actualKey terminal
    let mid := columnWord n c
    let lvl := columnLevel n s c
    let markLog := log (mark n c:ℝ)
    let cap := b*logReference n
    let D := addressLimit n
    ∃ upper < D, ∃ lower < D,
      ∀ (m head pivot : ℕ) (rest : List ℕ), rowOK n m → rowWord m = head :: pivot :: rest →
        physicalCoefficient n s b terminal m c =
          if m.Coprime c ∧ (mark n c ∈ allMarks (reference n) ∧ fits markLog cap mid ∧
            (top key mid ≤ key head ∧ key head < upper) ∧
            (lower ≤ key pivot ∧ key pivot < bot key mid + 1) ∧
            residualLeft n terminal (suffixMode n c) head (pivot :: rest) < residualRight n lvl mid) then
            signedAxes n m c * (tailOrderWeight n terminal m c).re else 0 := by
  intro key mid lvl markLog cap D
  obtain ⟨upper,upperBound,lower,lowerBound,read⟩ := tail_checks (s:=s) (b:=b)
    theta height choices markPositive midNonempty
  refine ⟨upper,upperBound,lower,lowerBound,?_⟩
  intro m head pivot rest valid word
  have nonemptyHead : (rowWord m).take 1 ≠ [] := by simp [word]
  have nonemptyTail : (rowWord m).drop 1 ≠ [] := by simp [word]
  rw [tail_weight_with_order xp height large choices valid colValid low nonemptyHead midNonempty nonemptyTail]
  exact if_congr (and_congr Iff.rfl (read m head pivot rest valid word)) rfl rfl

#print axioms tail_checks
#print axioms tail_weight_with_order
#print axioms tail_column

end
end OppermannP2.HeadTailPhysicalCuts
