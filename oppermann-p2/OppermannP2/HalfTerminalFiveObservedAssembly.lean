import OppermannP2.HalfTerminalFiveReceiptSeam

/-! Compose the replay theorems, and use an inclusive observation at the last stage. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2.FiniteSieve.Packed (Pair)

set_option exponentiation.threshold 100000

def ObservedSegment (limits : ℕ → Limits) (first past : ℕ) (start finish : PackedState) : Prop :=
  ∀ {n A lo : ℕ}, InitialHardSound n A lo →
    (physicalPrefix first start).Sound n A lo →
      (physicalPrefix past finish).Sound n A lo ∧ ObservedBlock n A lo limits first past

theorem ObservedSegment.of_replay {first length : ℕ} {start finish : PackedState}
    {origin : Pair} {observe : Observe} {limits : ℕ → Limits}
    (origin_eq : origin = initialHard)
    (replay : runPackedFrom origin observe first length start = some finish)
    (cap_eq : ∀ i, first ≤ i → i < first+length → observe i = (limits i).check) :
    ObservedSegment limits first (first+length) start finish := by
  intro n A lo hard valid
  exact checkedBlock_sound_of_hard hard origin_eq valid replay cap_eq

theorem ObservedSegment.append {limits : ℕ → Limits} {first mid past : ℕ}
    {start middle finish : PackedState}
    (early : ObservedSegment limits first mid start middle)
    (late : ObservedSegment limits mid past middle finish) :
    ObservedSegment limits first past start finish := by
  intro n A lo hard valid
  obtain ⟨boundary, earlier⟩ := early hard valid
  obtain ⟨last, later⟩ := late hard boundary
  exact ⟨last, earlier.append later⟩

def splitLimits (mid : ℕ) (early late : ℕ → Limits) (i : ℕ) : Limits :=
  if i < mid then early i else late i

theorem ObservedSegment.change_limits {old limits : ℕ → Limits} {first past : ℕ}
    {start finish : PackedState} (segment : ObservedSegment old first past start finish)
    (same : ∀ i, first ≤ i → i < past → old i = limits i) :
    ObservedSegment limits first past start finish := by
  intro n A lo hard valid
  obtain ⟨last, interior⟩ := segment hard valid
  refine ⟨last, ?_⟩
  intro i lower upper
  rw [← same i lower upper]
  exact interior i lower upper

theorem ObservedSegment.join {earlyLimits lateLimits : ℕ → Limits} {first mid past : ℕ}
    {start middle finish : PackedState}
    (early : ObservedSegment earlyLimits first mid start middle)
    (late : ObservedSegment lateLimits mid past middle finish) :
    ObservedSegment (splitLimits mid earlyLimits lateLimits) first past start finish := by
  apply ObservedSegment.append (mid := mid)
  · exact early.change_limits (fun _ _ upper => by simp [splitLimits, upper])
  · exact late.change_limits (fun _ lower _ => by simp [splitLimits, Nat.not_lt.mpr lower])

theorem ObservedSegment.from_seed {limits : ℕ → Limits} {past n A lo hi : ℕ}
    {start finish : PackedState} (segment : ObservedSegment limits 0 past start finish)
    (seed : startPacked = some start) (large : 2^60 ≤ n) (fit : lo ≤ 33536)
    (band : InFiniteScore lo hi n) :
    (physicalPrefix past finish).Sound n A lo ∧ ObservedBlock n A lo limits 0 past :=
  segment (half_window_hard large fit band) (startPacked_sound large fit band seed)

theorem ObservedSegment.from_shifted_seed {limits : ℕ → Limits} {past n A lo hi : ℕ}
    {start finish : PackedState} (segment : ObservedSegment limits 0 past start finish)
    (seed : startPacked = some start) (large : 511 ≤ n) (positive : 1 ≤ lo)
    (fit : lo-1 ≤ 33536) (band : InFiniteScore lo hi n) :
    (physicalPrefix past finish).Sound n A (lo-1) ∧ ObservedBlock n A (lo-1) limits 0 past := by
  have hard : InitialHardSound n A (lo-1) :=
    initialHard_sound_shifted large positive fit band
  exact segment hard (startPacked_sound_of_hard hard seed)

theorem ObservedSegment.through_last {limits : ℕ → Limits} {past n A lo hi : ℕ}
    {start finish : PackedState} (segment : ObservedSegment limits 0 past start finish)
    (seed : startPacked = some start) (large : 2^60 ≤ n) (fit : lo ≤ 33536)
    (band : InFiniteScore lo hi n) (final : (limits past).check finish = true) :
    ObservedBlock n A lo limits 0 (past+1) := by
  obtain ⟨last, early⟩ := segment.from_seed seed large fit band
  exact fun i left right => early.includeLast last final i left (Nat.le_of_lt_succ right)

theorem ObservedSegment.through_last_with_caps {limits : ℕ → Limits} {past n A lo hi : ℕ}
    {start finish : PackedState} {lastCaps : Limits} (segment : ObservedSegment limits 0 past start finish)
    (seed : startPacked = some start) (large : 2^60 ≤ n) (fit : lo ≤ 33536)
    (band : InFiniteScore lo hi n) (final : lastCaps.check finish = true) :
    ObservedBlock n A lo (splitLimits past limits (fun _ => lastCaps)) 0 (past+1) := by
  have adjusted : ObservedSegment (splitLimits past limits (fun _ => lastCaps)) 0 past start finish :=
    segment.change_limits (fun _ _ upper => by simp [splitLimits, upper])
  exact ObservedSegment.through_last adjusted seed large fit band
    (by simpa only [splitLimits, lt_irrefl, ite_false] using final)

def Receipt38.checkLimits (limits : ℕ → Limits) (first count : ℕ) : Bool :=
  (List.range' first count).all fun k =>
    decide ((limits (stages k)).read 16 (referenceAddress (rowLeft 38) k) ≤
      ((fees.fee k * (rowRight 38 - 416) : ℕ) : ℤ))

def Receipt38.checkStageBefore (first count past : ℕ) : Bool :=
  (List.range' first count).all fun k => decide (stages k < past)

/-- A checked receipt block can be reused when every stage it reads keeps its limits. -/
theorem Receipt38.checkLimits_congr_stage {earlier later : ℕ → Limits} {first count past : ℕ}
    (bounded : checkStageBefore first count past = true)
    (same : ∀ i, i < past → earlier i = later i)
    (checked : checkLimits earlier first count = true) : checkLimits later first count = true := by
  unfold checkLimits at checked ⊢
  apply List.all_eq_true.mpr
  intro k member
  have inside : stages k < past := of_decide_eq_true (List.all_eq_true.mp bounded k member)
  simpa only [← same _ inside] using List.all_eq_true.mp checked k member

theorem Receipt38.checkLimits_append {limits : ℕ → Limits} {first left right count : ℕ}
    (length : left + right = count) (early : checkLimits limits first left = true)
    (late : checkLimits limits (first + left) right = true) : checkLimits limits first count = true := by
  unfold checkLimits at *
  rw [← length, ← List.range'_append_1, List.all_append, early, late]
  rfl

theorem Receipt38.checked_of_checkLimits {limits : ℕ → Limits}
    (checked : checkLimits limits 1664 24528 = true) :
    checkRowThrough (rowLeft 38) (rowRight 38) 2246 fees.fee stages limits = true := by
  apply checked_of_limits
  intro k lower upper
  apply of_decide_eq_true (List.all_eq_true.mp checked k ?_)
  exact List.mem_range'_1.mpr ⟨lower, upper⟩

theorem row38_of_observed {n : ℕ} {limits : ℕ → Limits}
    (band : InFiniteScore 26592 26608 n)
    (checked : checkRowThrough (rowLeft 38) (rowRight 38) 2246 Receipt38.fees.fee Receipt38.stages limits = true)
    (observed : ∀ A, A=n^2 ∨ A=n*(n+1) → ObservedBlock n A 26592 limits 0 2247) :
    HoldsAt n :=
  holdsAt_of_checked_row_through (i:=38) (last:=2246) (by decide) band
    Receipt38.fees.fee Receipt38.stages limits checked observed Receipt38.debit.le

theorem row38_large {n : ℕ} (band : InFiniteScore 26592 26608 n) : 2^60 ≤ n := by
  by_contra! small
  have bound := Nat.pow_le_pow_left (Nat.succ_le_of_lt small) 128
  rw [←pow_mul] at bound
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) (by decide : 60*128<26592)))
    (band.1.trans bound)

#print axioms ObservedSegment.of_replay
#print axioms ObservedSegment.append
#print axioms ObservedSegment.join
#print axioms ObservedSegment.through_last
#print axioms Receipt38.checkLimits_congr_stage
#print axioms Receipt38.checked_of_checkLimits
#print axioms row38_of_observed

end OppermannP2.HalfTerminalFive
