import ShiftedSingletonTensor1230
import ShiftedAddressesFromVolume
import Batteries.Tactic.OpenPrivate

/-! The singleton comparison cuts require the sieve-volume inequality and
positive address room. Both hold from the lower logarithmic threshold. -/
namespace OppermannP2.PrimeSingletonSplitCuts

open Real Finset TentTailCount HeadTailPhysicalCuts HeadTailCoefficient HeadTailLowCuts
open HeadTailAddresses hiding addressLimit_eq ordinary_keys
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSieveShiftedAssembly ScoreSieveWordMasks
open EulerScoreLaw (law charge)
open ShiftedAddresses (addressLimit_eq ordinary_keys_of_volume volume_lower)
open HeadTailFoldWheel (headOrderWeight)
open LegendreP2.NestedWeights (accepted)
open LegendreP2.FullScore (Cell)
open ScoreSieveScoreGeometry (Pieces)
open ShiftedActualProjection
open ShiftedLowSplit1230 (headShortCoordinates head_short_word)
open ShiftedSingletonTensor1230 (HeadCuts)
open private point_read_at from ShiftedTailTransport
open private head_order_zero from OppermannP2.Analytic.HeadTail.HeadTailCoefficientAudit
open scoped Classical

noncomputable section

theorem head_row_valid {n m : ℕ} {split : ℝ} {terminal : ℕ → ℤ} {k : Cell} (large : 3 ≤ cutoff n)
    (hm : m∈headShortCoordinates n split terminal k) : rowOK n m ∧ m∈Ico (2^k.2) (2*(2^k.2)) ∧ Odd m := by
  obtain ⟨short,prime⟩ := mem_filter.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp short
  have read := point_read_at large hx
  have idx := congrArg Prod.snd (mem_filter.mp hx).2
  have box := (Nat.log2_eq_iff prime.ne_zero).mp idx
  exact ⟨read.1,mem_Ico.mpr ⟨box.1,by simpa only [pow_succ,Nat.mul_comm] using box.2⟩,read.2.2.2.1⟩

theorem head_col_valid {n c : ℕ} {split : ℝ} {terminal : ℕ → ℤ} {k : Cell} (large : 3 ≤ cutoff n)
    (hc : c∈longCoordinatesAt n split terminal k) :
    columnOK c ∧ mark n c ∈ allMarks (reference n) ∧ c∈Ico (2^k.1) (2*(2^k.1)) ∧ Odd c := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  have read := point_read_at large hx
  have odd := read.2.2.2.2
  have idx := congrArg Prod.fst (mem_filter.mp hx).2
  have box := (Nat.log2_eq_iff odd.pos.ne').mp idx
  exact ⟨read.2.1,read.2.2.1,mem_Ico.mpr ⟨box.1,by simpa only [pow_succ,Nat.mul_comm] using box.2⟩,odd⟩

def headGuard (n : ℕ) (split : ℝ) (c : ℕ) : Prop :=
  mark n c ∈ allMarks (reference n) ∧
    HeadTailLowCuts.fits (log (mark n c:ℝ)) (split*logReference n) (columnWord n c)

def headTest (n : ℕ) (split : ℝ) (terminal : ℕ → ℤ) (U L m c : ℕ) : Prop :=
  headGuard n split c ∧ L ≤ actualKey terminal m ∧ actualKey terminal m < U

abbrev headTests (n : ℕ) (split : ℝ) (terminal : ℕ → ℤ) (C : HeadCuts n) (m c : ℕ) : Prop :=
  headTest n split terminal (C.upper c) (C.lower c) m c

def headPayoff (n A B : ℕ) (split : ℝ) (terminal : ℕ → ℤ) (C : HeadCuts n) (m c : ℕ) : ℝ :=
  if headTests n split terminal C m c then
    HeadTailCoefficient.signedAxes n m c * (headOrderWeight n terminal m c).re*
      ScoreSieveOddTent.discrepancy (B-A) A (m*c)
  else 0

set_option maxHeartbeats 800000 in
/-- The interval endpoints can be chosen from the column and shift. This readback
also covers a column with no ordinary factors. -/
theorem head_checks {n s c : ℕ} {split : ℝ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
    (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p) :
    let key := actualKey terminal
    let mid := columnWord n c
    let _lvl := columnLevel n s c
    let markLog := log (mark n c:ℝ)
    let cap := split*logReference n
    let D := addressLimit n
    ∃ upper < D, ∃ lower < D, ∀ m head : ℕ, rowOK n m → rowWord m = [head] →
      ((Checks n s terminal split (decoded n m c) ∧ WeakOrder n terminal m c) ↔
        mark n c ∈ allMarks (reference n) ∧ fits markLog cap mid ∧
          top key mid ≤ key head ∧ (lower ≤ key head ∧ key head < upper)) := by
  intro key mid lvl markLog cap D
  have ordinaryMid (p : ℕ) (hp : p∈mid) : p∈ordinarySet (reference n) := (mem_col_word.mp hp).2
  have orderMid : mid.Pairwise (fun p q => key q≤key p) :=
    key_order_of_prime_order choices ordinaryMid (Finset.pairwise_sort ..)
  obtain ⟨upper,upperBound,lower,lowerBound,read⟩ := head_with_interval (ordinarySet (reference n))
    (ordinarySet_primes _) (ordinary_keys_of_volume (volume_lower theta height).le choices) choices (columnMode n c) lvl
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
  have checkRead : Checks n s terminal split a ∧ WeakOrder n terminal m c ↔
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
theorem head_column {n s c : ℕ} {split : ℝ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
    (bhi : split ≤ 0.467) (large : 3 ≤ cutoff n) (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (colValid : columnOK c) (low : log (mark n c:ℝ) ≤ split*logReference n) :
    let key := actualKey terminal
    let mid := columnWord n c
    let markLog := log (mark n c:ℝ)
    let cap := split*logReference n
    let D := addressLimit n
    ∃ upper < D, ∃ lower < D, ∀ m head : ℕ, rowOK n m → rowWord m = [head] →
      physicalCoefficient n s split terminal m c =
        if m.Coprime c ∧ (mark n c ∈ allMarks (reference n) ∧ fits markLog cap mid ∧
          top key mid ≤ key head ∧ (lower ≤ key head ∧ key head < upper)) then
            signedAxes n m c*(headOrderWeight n terminal m c).re else 0 := by
  intro key mid markLog cap D
  obtain ⟨upper,upperBound,lower,lowerBound,read⟩ := head_checks (s:=s) (c:=c) (split:=split) theta height choices
  refine ⟨upper,upperBound,lower,lowerBound,?_⟩
  intro m head valid word
  have front : (rowWord m).take 1 ≠ [] := by simp [word]
  have noTail : (rowWord m).drop 1=[] := by simp [word]
  have coefficient := ShiftedCoefficient.head_physical_coefficient_at (s:=s) (b:=split) (le_trans (by norm_num) height) bhi large choices valid colValid low front noTail
  have guarded : physicalCoefficient n s split terminal m c =
      if m.Coprime c ∧ (Checks n s terminal split (decoded n m c) ∧ WeakOrder n terminal m c) then
        signedAxes n m c*(headOrderWeight n terminal m c).re else 0 := by
    rw [coefficient]
    by_cases ordered : WeakOrder n terminal m c
    · simp only [ordered,and_true]
    · simp only [head_order_zero valid choices front noTail ordered,Complex.zero_re,mul_zero,ite_self]
  rw [guarded]
  exact if_congr (and_congr Iff.rfl (read m head valid word)) rfl rfl

/-- The column order test and the shortest-prefix stop share the same lower
endpoint in the actual Fourier interval. -/
theorem head_column_interval {n s c : ℕ} {split : ℝ} {terminal : ℕ → ℤ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
    (bhi : split ≤ 0.467) (large : 3 ≤ cutoff n) (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p)
    (colValid : columnOK c) (low : log (mark n c:ℝ) ≤ split*logReference n) :
    let key := actualKey terminal
    let mid := columnWord n c
    let markLog := log (mark n c:ℝ)
    let cap := split*logReference n
    let D := addressLimit n
    ∃ upper < D, ∃ lower < D, ∀ m head : ℕ, rowOK n m → rowWord m = [head] →
      physicalCoefficient n s split terminal m c =
        if m.Coprime c ∧ (mark n c ∈ allMarks (reference n) ∧ fits markLog cap mid ∧
          (lower ≤ key head ∧ key head < upper)) then
            signedAxes n m c*(headOrderWeight n terminal m c).re else 0 := by
  intro key mid markLog cap D
  obtain ⟨upper,upperBound,lower,lowerBound,read⟩ := head_column (s:=s) theta height bhi large choices colValid low
  have room : keyLimit n < D := by
    dsimp only [D]
    rw [addressLimit_eq (le_trans (by norm_num) height)]
    omega
  have topBound : top key mid < D := by
    cases word : mid with
    | nil => simpa [top] using (Nat.zero_le (keyLimit n)).trans_lt room
    | cons q qs =>
      have ordinary : q∈ordinarySet (reference n) := (mem_col_word.mp (show q∈mid by simp [word])).2
      exact (ordinary_keys_of_volume (volume_lower theta height).le choices q ordinary).trans room
  refine ⟨upper,upperBound,max lower (top key mid),max_lt lowerBound topBound,?_⟩
  intro m head valid word
  rw [read m head valid word]
  refine if_congr ?_ rfl rfl
  simp only [max_le_iff]
  tauto

/-- Extend the actual column cut to total functions with bounded addresses. -/
theorem head_uniform_cuts {n s : ℕ} {split : ℝ} {terminal : ℕ → ℤ} {k : Cell}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (height : 124 ≤ logReference n)
    (bhi : split ≤ 0.467) (large : 3 ≤ cutoff n) (choices : ∀ p∈ordinarySet (reference n),∃ w>0,(terminal p,w)∈law p) :
    ∃ C : HeadCuts n, ∀ m∈headShortCoordinates n split terminal k, ∀ c∈longCoordinatesAt n split terminal k,
      coefficientAt n s split terminal (m,c) = if m.Coprime c ∧ headTests n split terminal C m c then
        HeadTailCoefficient.signedAxes n m c*(headOrderWeight n terminal m c).re else 0 := by
  have pos : 0<addressLimit n := Nat.ceil_pos.mpr (by unfold addressSize; linarith only [height])
  have pick (c : ℕ) : ∃ U < addressLimit n,∃ L < addressLimit n,
      ∀ m∈headShortCoordinates n split terminal k, c∈longCoordinatesAt n split terminal k →
        coefficientAt n s split terminal (m,c) = if m.Coprime c ∧ headTest n split terminal U L m c then
          HeadTailCoefficient.signedAxes n m c*(headOrderWeight n terminal m c).re else 0 := by
    by_cases hc : c∈longCoordinatesAt n split terminal k
    · have cv := (head_col_valid large hc).1
      have low := long_is_low_at large hc
      obtain ⟨U,UF,L,LF,read⟩ := head_column_interval (s:=s) theta height bhi large choices cv low
      refine ⟨U,UF,L,LF,fun m hm _ => ?_⟩
      rw [coefficient_of_low_column_at large low]
      simpa only [headTest,headGuard,and_assoc] using
        read m m (head_row_valid large hm).1 (head_short_word hm)
    · exact ⟨0,pos,0,pos,fun _ _ h => (hc h).elim⟩
  choose U UF L LF facts using pick
  exact ⟨⟨U,L,UF,LF⟩,fun m hm c hc => facts c m hm hc⟩

#print axioms head_column_interval
#print axioms head_uniform_cuts

end
end OppermannP2.PrimeSingletonSplitCuts
