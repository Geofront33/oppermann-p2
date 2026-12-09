import ShiftedAddressesFromVolume
import ShiftedCoefficient
import OppermannP2.Analytic.HeadTail.HeadTailPhysicalCutsAudit
import Batteries.Tactic.OpenPrivate

/-! The original rectangle cuts on physical columns at the new ray.
Both nonempty and empty middles use the same unchanged address domain. -/
namespace OppermannP2.ShiftedPhysicalCuts

open Real Finset TentTailCount HeadTailLowCuts HeadTailCoefficient
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSieveShiftedAssembly ScoreSieveWordMasks
open EulerScoreLaw (law charge)
open HeadTailFoldWheel (tailOrderWeight)
open LegendreP2.NestedWeights (accepted)
open ScoreSieveScoreGeometry (Pieces)
open HeadTailPhysicalCuts (WeakOrder columnLevel columnMode suffixMode)
open HeadTailAddresses (addressLimit keyLimit residualLeft residualRight residual_exact)
open ShiftedAddresses (column_cuts_of_volume volume_lower ordinary_keys_of_volume level_le_base addressLimit_eq)
open ShiftedCoefficient (tail_physical_coefficient_at empty_middle_physical_coefficient_at)
open private pieces from OppermannP2.Analytic.HeadTail.HeadTailPhysicalCutsAudit
open private tail_order_zero from OppermannP2.Analytic.HeadTail.HeadTailCoefficientAudit

open scoped Classical
noncomputable section

set_option maxHeartbeats 400000 in
/-- The two intervals can be chosen for the whole physical column
before any short coordinate is supplied. -/
theorem tail_checks_at {n s c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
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
  have positive : 1 ≤ logReference n := (by norm_num : (1:ℝ) ≤ 124).trans height
  obtain ⟨_,_,upper,upperBound,lower,lowerBound,read⟩ := column_cuts_of_volume positive
    (volume_lower theta height).le choices (columnMode n c) lvl
    (level_le_base positive markPositive) markLog cap mid midNonempty midOrdinary midOrdered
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
theorem tail_weight_with_order_at {n s m c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (height : 1 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : log (mark n c:ℝ) ≤ b*logReference n)
    (head : (rowWord m).take 1 ≠ []) (mid : columnWord n c ≠ []) (tail : (rowWord m).drop 1 ≠ []) :
    physicalCoefficient n s b terminal m c =
      if m.Coprime c ∧ (Checks n s terminal b (decoded n m c) ∧ WeakOrder n terminal m c) then
        signedAxes n m c * (tailOrderWeight n terminal m c).re else 0 := by
  rw [tail_physical_coefficient_at height bhi large choices rowValid colValid low head mid tail]
  by_cases ordered : WeakOrder n terminal m c
  · simp only [ordered, and_true]
  · simp only [tail_order_zero rowValid choices head mid tail ordered, Complex.zero_re, mul_zero, ite_self]

/-- The exact physical coefficient in a tail rectangle is read from
two key intervals, one residual rank comparison, and column guards. -/
theorem tail_column_at {n s c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 124 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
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
  obtain ⟨upper,upperBound,lower,lowerBound,read⟩ := tail_checks_at (s:=s) (b:=b)
    theta height choices markPositive midNonempty
  refine ⟨upper,upperBound,lower,lowerBound,?_⟩
  intro m head pivot rest valid word
  have nonemptyHead : (rowWord m).take 1 ≠ [] := by simp [word]
  have nonemptyTail : (rowWord m).drop 1 ≠ [] := by simp [word]
  rw [tail_weight_with_order_at (le_trans (by norm_num) height) bhi large choices
    valid colValid low nonemptyHead midNonempty nonemptyTail]
  exact if_congr (and_congr Iff.rfl (read m head pivot rest valid word)) rfl rfl

/-- Exact tail checks on an empty-middle physical column. The upper
sentinel is one above the largest possible ordinary key. -/
theorem empty_column_at {n s c : ℕ} {terminal : ℕ → ℤ} {b : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 124 ≤ logReference n) (bhi : b ≤ 0.467) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (colValid : columnOK c) (markPositive : 1 ≤ mark n c)
    (low : log (mark n c:ℝ) ≤ b*logReference n) (midEmpty : columnWord n c = []) :
    ∃ upper < addressLimit n, ∃ lower < addressLimit n,
      ∀ (m head pivot : ℕ) (rest : List ℕ), rowOK n m → rowWord m = head :: pivot :: rest →
        physicalCoefficient n s b terminal m c =
          if (mark n c ∈ allMarks (reference n) ∧
              fits (log (mark n c:ℝ)) (b*logReference n) (columnWord n c)) ∧
            (0 ≤ actualKey terminal head ∧ actualKey terminal head < upper) ∧
            (lower ≤ actualKey terminal pivot ∧ actualKey terminal pivot < keyLimit n+1) ∧
            residualLeft n terminal (suffixMode n c) head (pivot::rest) <
              residualRight n (columnLevel n s c) (columnWord n c)
          then signedAxes n m c else 0 := by
  let key := actualKey terminal
  let mid := columnWord n c
  let cap := b*logReference n
  let markLog := log (mark n c:ℝ)
  let lvl := columnLevel n s c
  let checked := columnMode n c
  have midOrdinary (q : ℕ) (hq : q ∈ mid) : q ∈ ordinarySet (reference n) := (mem_col_word.mp hq).2
  have first (z : ℕ) : (∀ q ∈ mid, key q ≤ z) ↔ 0 ≤ z := by
    simp only [mid,midEmpty,List.not_mem_nil,false_implies,implies_true,Nat.zero_le]
  have last (z : ℕ) (small : z < keyLimit n) :
      (∀ q ∈ mid,z ≤ key q) ↔ z ≤ keyLimit n := by
    exact ⟨fun _ => small.le,fun _ q hq => by simp [mid,midEmpty] at hq⟩
  have middleSorted : mid.Pairwise (fun p q => key q ≤ key p) := by simp [mid,midEmpty]
  obtain ⟨U,UF,L,LF,read⟩ := tail_with_intervals (D:=keyLimit n) (ordinarySet (reference n))
    (ordinarySet_primes _) (ordinary_keys_of_volume (volume_lower theta height).le choices)
    choices checked lvl markLog cap mid
    midOrdinary middleSorted 0 (keyLimit n) first last
  have size := addressLimit_eq (le_trans (by norm_num) height)
  refine ⟨U,by omega,L,by omega,?_⟩
  intro m p q rest rowValid word
  let a := decoded n m c
  have rowOrd (z : ℕ) (hz : z ∈ p::q::rest) : z ∈ ordinarySet (reference n) :=
    row_word_prime rowValid (word ▸ hz)
  have rowOrdered : (p::q::rest).Pairwise (fun p q => key q ≤ key p) := by
    rw [←word]
    exact key_order_of_prime_order choices (fun _ => row_word_prime rowValid) (Finset.pairwise_sort ..)
  have wholeOrdered : ([p]++mid++(q::rest)).Pairwise (fun p q => key q ≤ key p) := by
    simpa only [mid,midEmpty,List.append_nil,List.singleton_append] using rowOrdered
  have cmp := read p q rest (rowOrd p (by simp)) (rowOrd q (by simp))
    (fun a ha => rowOrd a (by simp [ha])) rowOrdered
  have rank := residual_exact (level_le_base (s:=s) (le_trans (by norm_num) height) markPositive) terminal checked p mid (q::rest)
  change tailTest terminal checked lvl mid p (q::rest) ↔
    residualLeft n terminal (suffixMode n c) p (q::rest) < residualRight n lvl mid at rank
  rw [rank,show actualKey terminal q ≤ keyLimit n ↔ actualKey terminal q < keyLimit n+1 from Nat.lt_succ_iff.symm] at cmp
  have ordinary : a.2.1 ∪ a.2.2 ⊆ ordinarySet (reference n) := by
    intro z hz
    exact (mem_union.mp hz).elim (fun h => rowValid.2.2 h) (fun h => (mem_inter.mp h).2)
  have routeRead : HeadTailPhysical.Route markLog cap (HeadTailKeyFibre.decodedPieces a 1) ↔
      HeadTailPhysical.Route markLog cap (⟨[p],mid,q::rest,rfl⟩ : Pieces ([p]++mid++q::rest)) := by
    change HeadTailPhysical.Route markLog cap (pieces (rowWord m) mid) ↔ _
    rw [word]
    rfl
  have rankRead : accepted (fun l q => l-charge q) (fun l q => terminal q < l) (lvl:ℤ) checked
      (HeadTailDecodedSupport.joined a 1) ↔ accepted (fun l q => l-charge q)
        (fun l q => terminal q < l) (lvl:ℤ) checked ([p]++mid++q::rest) := by
    change accepted _ _ _ _ ((rowWord m).take 1 ++ mid ++ (rowWord m).drop 1) ↔ _
    rw [word]
    rfl
  have checks : Checks n s terminal b a ↔
      mark n c ∈ allMarks (reference n) ∧ HeadTailPhysical.Route markLog cap (HeadTailKeyFibre.decodedPieces a 1) ∧
        accepted (fun l q => l-charge q) (fun l q => terminal q < l) (lvl:ℤ)
          checked (HeadTailDecodedSupport.joined a 1) :=
    ⟨fun h => ⟨h.mark,h.route,h.passes⟩,fun ⟨mark,route,passes⟩ => ⟨mark,ordinary,route,passes⟩⟩
  rw [routeRead,rankRead] at checks
  rw [empty_middle_physical_coefficient_at (le_trans (by norm_num) height) bhi large choices rowValid colValid low midEmpty]
  apply if_congr _ rfl rfl
  constructor
  · intro h
    obtain ⟨marked,route,passes⟩ := checks.mp h
    obtain ⟨front,back,fitsMid,rank⟩ := cmp.mp ⟨wholeOrdered,route,passes⟩
    exact ⟨⟨marked,fitsMid⟩,front,back,rank⟩
  · rintro ⟨⟨marked,fitsMid⟩,front,back,rank⟩
    obtain ⟨_,route,passes⟩ := cmp.mpr ⟨front,back,fitsMid,rank⟩
    exact checks.mpr ⟨marked,route,passes⟩

theorem tail_checks {n s c : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 968 ≤ logReference n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (markPositive : 1 ≤ mark n c) (midNonempty : columnWord n c ≠ []) :
    let key := actualKey terminal
    let mid := columnWord n c
    let lvl := columnLevel n s c
    let markLog := log (mark n c:ℝ)
    let cap := 0.4459*logReference n
    let D := addressLimit n
    ∃ upper < D, ∃ lower < D,
      ∀ (m head pivot : ℕ) (rest : List ℕ), rowOK n m → rowWord m = head :: pivot :: rest →
        ((Checks n s terminal 0.4459 (decoded n m c) ∧ WeakOrder n terminal m c) ↔
          mark n c ∈ allMarks (reference n) ∧ fits markLog cap mid ∧
            (top key mid ≤ key head ∧ key head < upper) ∧
            (lower ≤ key pivot ∧ key pivot < bot key mid + 1) ∧
            residualLeft n terminal (suffixMode n c) head (pivot :: rest) < residualRight n lvl mid) :=
  tail_checks_at (b:=0.4459) theta (by linarith only [height]) choices markPositive midNonempty

theorem tail_weight_with_order {n s m c : ℕ} {terminal : ℕ → ℤ}
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (rowValid : rowOK n m) (colValid : columnOK c)
    (low : log (mark n c:ℝ) ≤ 0.4459*logReference n)
    (head : (rowWord m).take 1 ≠ []) (mid : columnWord n c ≠ []) (tail : (rowWord m).drop 1 ≠ []) :
    physicalCoefficient n s 0.4459 terminal m c =
      if m.Coprime c ∧ (Checks n s terminal 0.4459 (decoded n m c) ∧ WeakOrder n terminal m c) then
        signedAxes n m c * (tailOrderWeight n terminal m c).re else 0 :=
  tail_weight_with_order_at (b:=0.4459) (by linarith only [height]) (by norm_num) large choices
    rowValid colValid low head mid tail

theorem tail_column {n s c : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (colValid : columnOK c) (markPositive : 1 ≤ mark n c)
    (low : log (mark n c:ℝ) ≤ 0.4459*logReference n) (midNonempty : columnWord n c ≠ []) :
    let key := actualKey terminal
    let mid := columnWord n c
    let lvl := columnLevel n s c
    let markLog := log (mark n c:ℝ)
    let cap := 0.4459*logReference n
    let D := addressLimit n
    ∃ upper < D, ∃ lower < D,
      ∀ (m head pivot : ℕ) (rest : List ℕ), rowOK n m → rowWord m = head :: pivot :: rest →
        physicalCoefficient n s 0.4459 terminal m c =
          if m.Coprime c ∧ (mark n c ∈ allMarks (reference n) ∧ fits markLog cap mid ∧
            (top key mid ≤ key head ∧ key head < upper) ∧
            (lower ≤ key pivot ∧ key pivot < bot key mid + 1) ∧
            residualLeft n terminal (suffixMode n c) head (pivot :: rest) < residualRight n lvl mid) then
            signedAxes n m c * (tailOrderWeight n terminal m c).re else 0 :=
  tail_column_at (b:=0.4459) theta (by linarith only [height]) (by norm_num) large choices
    colValid markPositive low midNonempty

theorem empty_column {n s c : ℕ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 968 ≤ logReference n) (large : 3 ≤ cutoff n)
    (choices : ∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ law p)
    (colValid : columnOK c) (markPositive : 1 ≤ mark n c)
    (low : log (mark n c:ℝ) ≤ 0.4459*logReference n) (midEmpty : columnWord n c = []) :
    ∃ upper < addressLimit n, ∃ lower < addressLimit n,
      ∀ (m head pivot : ℕ) (rest : List ℕ), rowOK n m → rowWord m = head :: pivot :: rest →
        physicalCoefficient n s 0.4459 terminal m c =
          if (mark n c ∈ allMarks (reference n) ∧
              fits (log (mark n c:ℝ)) (0.4459*logReference n) (columnWord n c)) ∧
            (0 ≤ actualKey terminal head ∧ actualKey terminal head < upper) ∧
            (lower ≤ actualKey terminal pivot ∧ actualKey terminal pivot < keyLimit n+1) ∧
            residualLeft n terminal (suffixMode n c) head (pivot::rest) <
              residualRight n (columnLevel n s c) (columnWord n c)
          then signedAxes n m c else 0 :=
  empty_column_at (b:=0.4459) theta (by linarith only [height]) (by norm_num) large choices
    colValid markPositive low midEmpty

#print axioms tail_checks_at
#print axioms tail_column_at
#print axioms empty_column_at

end
end OppermannP2.ShiftedPhysicalCuts
