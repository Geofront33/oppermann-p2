import ShiftedPhysicalCuts

/-! On an actual singleton row the stop and rank tests are one column interval. -/
namespace OppermannP2.ShiftedSingletonCuts1230

open Real Finset TentTailCount HeadTailPhysicalCuts HeadTailCoefficient HeadTailLowCuts
open HeadTailAddresses hiding addressLimit_eq ordinary_keys
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSieveShiftedAssembly ScoreSieveWordMasks
open EulerScoreLaw (law charge)
open ShiftedAddresses (addressLimit_eq ordinary_keys_at_846)
open HeadTailFoldWheel (headOrderWeight)
open LegendreP2.NestedWeights (accepted)
open ScoreSieveScoreGeometry (Pieces)
open private head_order_zero from OppermannP2.Analytic.HeadTail.HeadTailCoefficientAudit
open scoped Classical

noncomputable section

set_option maxHeartbeats 800000 in
/-- The interval endpoints can be chosen from the column and shift. This readback
also covers a column with no ordinary factors. -/
theorem head_checks {n s c : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p) :
    let key := actualKey terminal
    let mid := columnWord n c
    let _lvl := columnLevel n s c
    let markLog := log (mark n c:ℝ)
    let cap := 0.4444*logReference n
    let D := addressLimit n
    ∃ upper < D, ∃ lower < D, ∀ m head : ℕ, rowOK n m → rowWord m = [head] →
      ((Checks n s terminal 0.4444 (decoded n m c) ∧ WeakOrder n terminal m c) ↔
        mark n c ∈ allMarks (reference n) ∧ fits markLog cap mid ∧
          top key mid ≤ key head ∧ (lower ≤ key head ∧ key head < upper)) := by
  intro key mid lvl markLog cap D
  have ordinaryMid (p : ℕ) (hp : p∈mid) : p∈ordinarySet (reference n) := (mem_col_word.mp hp).2
  have orderMid : mid.Pairwise (fun p q => key q≤key p) :=
    key_order_of_prime_order choices ordinaryMid (Finset.pairwise_sort ..)
  obtain ⟨upper,upperBound,lower,lowerBound,read⟩ := head_with_interval (ordinarySet (reference n))
    (ordinarySet_primes _) (ordinary_keys_at_846 theta height choices) choices (columnMode n c) lvl
    markLog cap mid ordinaryMid orderMid
  have room : keyLimit n < D := by
    dsimp only [D]
    rw [addressLimit_eq (le_trans (by norm_num) height)]
    omega
  refine ⟨upper,upperBound.trans_lt room,lower,lowerBound.trans_lt room,?_⟩
  intro m head valid word
  let a := decoded n m c
  have ordinary : a.2.1 ∪ a.2.2 ⊆ ordinarySet (reference n) := by
    intro q hq
    exact (mem_union.mp hq).elim (fun h => valid.2.2 h) (fun h => (mem_inter.mp h).2)
  have goodHead : head∈ordinarySet (reference n) := row_word_prime valid (by simp [word])
  have ordering : WeakOrder n terminal m c ↔ ([head]++mid).Pairwise (fun p q => key q≤key p) := by
    change (((rowWord m).take 1)++mid++(rowWord m).drop 1).Pairwise _ ↔ _
    simp [word,key]
  have route : HeadTailPhysical.Route markLog cap (HeadTailKeyFibre.decodedPieces a 1) ↔
      HeadTailPhysical.Route markLog cap (⟨[head],mid,[],rfl⟩ : Pieces ([head]++mid++[])) := by
    unfold HeadTailKeyFibre.decodedPieces
    change HeadTailPhysical.Route markLog cap
      (⟨(rowWord m).take 1,mid,(rowWord m).drop 1,rfl⟩ :
        Pieces ((rowWord m).take 1++mid++(rowWord m).drop 1)) ↔ _
    rw [word]
    rfl
  have rankRead : accepted (fun l q => l-charge q) (fun l q => terminal q < l) (lvl:ℤ)
      (columnMode n c) (HeadTailDecodedSupport.joined a 1) ↔
      accepted (fun l q => l-charge q) (fun l q => terminal q < l) (lvl:ℤ)
        (columnMode n c) ([head]++mid) := by
    change accepted _ _ _ _ ((rowWord m).take 1++mid++(rowWord m).drop 1) ↔ _
    simp [word]
  have checkRead : Checks n s terminal 0.4444 a ∧ WeakOrder n terminal m c ↔
      mark n c ∈ allMarks (reference n) ∧
        (WeakOrder n terminal m c ∧ HeadTailPhysical.Route markLog cap (HeadTailKeyFibre.decodedPieces a 1) ∧
          accepted (fun l q => l-charge q) (fun l q => terminal q < l) (lvl:ℤ)
            (columnMode n c) (HeadTailDecodedSupport.joined a 1)) :=
    ⟨fun ⟨check,order⟩ => ⟨check.mark,order,check.route,check.passes⟩,
      fun ⟨mark,order,active,rank⟩ => ⟨⟨mark,ordinary,active,rank⟩,order⟩⟩
  have result := checkRead.trans
    (and_congr_right (fun _ => (and_congr ordering (and_congr route rankRead)).trans (read head goodHead)))
  constructor
  · intro h
    obtain ⟨marked,ordered,interval,fitsColumn⟩ := result.mp h
    exact ⟨marked,fitsColumn,ordered,interval⟩
  · rintro ⟨marked,fitsColumn,ordered,interval⟩
    exact result.mpr ⟨marked,ordered,interval,fitsColumn⟩

/-- Exact singleton coefficient normal form for the one-seam kernel. -/
theorem head_column {n s c : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (colValid : columnOK c) (low : log (mark n c:ℝ) ≤ 0.4444*logReference n) :
    let key := actualKey terminal
    let mid := columnWord n c
    let markLog := log (mark n c:ℝ)
    let cap := 0.4444*logReference n
    let D := addressLimit n
    ∃ upper < D, ∃ lower < D, ∀ m head : ℕ, rowOK n m → rowWord m = [head] →
      physicalCoefficient n s 0.4444 terminal m c =
        if m.Coprime c ∧ (mark n c ∈ allMarks (reference n) ∧ fits markLog cap mid ∧
          top key mid ≤ key head ∧ (lower ≤ key head ∧ key head < upper)) then
            signedAxes n m c*(headOrderWeight n terminal m c).re else 0 := by
  intro key mid markLog cap D
  obtain ⟨upper,upperBound,lower,lowerBound,read⟩ := head_checks (s:=s) (c:=c) theta height choices
  refine ⟨upper,upperBound,lower,lowerBound,?_⟩
  intro m head valid word
  have front : (rowWord m).take 1 ≠ [] := by simp [word]
  have noTail : (rowWord m).drop 1=[] := by simp [word]
  have coefficient := ShiftedCoefficient.head_physical_coefficient_at (s:=s) (b:=0.4444) (le_trans (by norm_num) height) (by norm_num) large choices valid colValid low front noTail
  have guarded : physicalCoefficient n s 0.4444 terminal m c =
      if m.Coprime c ∧ (Checks n s terminal 0.4444 (decoded n m c) ∧ WeakOrder n terminal m c) then
        signedAxes n m c*(headOrderWeight n terminal m c).re else 0 := by
    rw [coefficient]
    by_cases ordered : WeakOrder n terminal m c
    · simp only [ordered,and_true]
    · simp only [head_order_zero valid choices front noTail ordered,Complex.zero_re,mul_zero,ite_self]
  rw [guarded]
  exact if_congr (and_congr Iff.rfl (read m head valid word)) rfl rfl

/-- The column order test and the shortest-prefix stop share the same lower
endpoint in the actual Fourier interval. -/
theorem head_column_interval {n s c : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 846 ≤ logReference n)
    (large : 3 ≤ cutoff n) (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (colValid : columnOK c) (low : log (mark n c:ℝ) ≤ 0.4444*logReference n) :
    let key := actualKey terminal
    let mid := columnWord n c
    let markLog := log (mark n c:ℝ)
    let cap := 0.4444*logReference n
    let D := addressLimit n
    ∃ upper < D, ∃ lower < D, ∀ m head : ℕ, rowOK n m → rowWord m = [head] →
      physicalCoefficient n s 0.4444 terminal m c =
        if m.Coprime c ∧ (mark n c ∈ allMarks (reference n) ∧ fits markLog cap mid ∧
          (lower ≤ key head ∧ key head < upper)) then
            signedAxes n m c*(headOrderWeight n terminal m c).re else 0 := by
  intro key mid markLog cap D
  obtain ⟨upper,upperBound,lower,lowerBound,read⟩ := head_column (s:=s) theta height large choices colValid low
  have room : keyLimit n < D := by
    dsimp only [D]
    rw [addressLimit_eq (le_trans (by norm_num) height)]
    omega
  have topBound : top key mid < D := by
    cases word : mid with
    | nil => simpa [top] using (Nat.zero_le (keyLimit n)).trans_lt room
    | cons q qs =>
      have ordinary : q∈ordinarySet (reference n) := (mem_col_word.mp (show q∈mid by simp [word])).2
      exact (ordinary_keys_at_846 theta height choices q ordinary).trans room
  refine ⟨upper,upperBound,max lower (top key mid),max_lt lowerBound topBound,?_⟩
  intro m head valid word
  rw [read m head valid word]
  refine if_congr ?_ rfl rfl
  simp only [max_le_iff]
  tauto

#print axioms head_checks
#print axioms head_column
#print axioms head_column_interval

end
end OppermannP2.ShiftedSingletonCuts1230
