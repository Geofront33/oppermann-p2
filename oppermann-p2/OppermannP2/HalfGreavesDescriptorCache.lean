import OppermannP2.HalfGreavesMaster

/-! Every group descriptor except its damping factor is independent of the
master lane. An array of checked descriptors supplies those values once. -/

namespace OppermannP2.HalfGreaves.DescriptorCache

open LegendreP2
open LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Greaves (soften)
open LegendreP2.Greaves.First (Descriptor cell stages)

noncomputable section

/-- An exact initial segment of the prime-group descriptors. -/
def Verified (bits width : ℕ) (entries : Array Descriptor) : Prop :=
  ∀ i : Fin entries.size, entries[i.val] =
    cell (Master.edgeAt bits width i.val) (Master.edgeAt bits width (i.val+1))

def descriptorAt (entries : Array Descriptor) (bits width i : ℕ) : Descriptor :=
  if h : i < entries.size then entries[i]
  else cell (Master.edgeAt bits width i) (Master.edgeAt bits width (i+1))

theorem descriptorAt_eq {bits width : ℕ} {entries : Array Descriptor}
    (verified : Verified bits width entries) (i : ℕ) :
    descriptorAt entries bits width i = cell (Master.edgeAt bits width i) (Master.edgeAt bits width (i+1)) := by
  unfold descriptorAt
  split
  · exact verified ⟨i, ‹i < entries.size›⟩
  · rfl

def groupAt (entries : Array Descriptor) (bits width den i : ℕ) : Group :=
  soften Grid.Q (den+256-Master.edgeAt bits width (i+1)) den
    (descriptorAt entries bits width i).group

theorem groupAt_eq {bits width : ℕ} {entries : Array Descriptor}
    (verified : Verified bits width entries) (den i : ℕ) :
    groupAt entries bits width den i = Master.groupAt bits width den i := by
  unfold groupAt Master.groupAt
  rw [descriptorAt_eq verified]

def advance (entries : Array Descriptor) (bits width span packetWidth offset count len : ℕ)
    (w : Pair) : Option Pair :=
  stages (4095-offset)
    ((List.range len).map (fun i => groupAt entries bits width (Master.denominator span packetWidth offset) (count+i))) w

theorem advance_eq {bits width : ℕ} {entries : Array Descriptor} (verified : Verified bits width entries)
    (span packetWidth offset count len : ℕ) (w : Pair) :
    advance entries bits width span packetWidth offset count len w =
      Master.advance bits width span packetWidth offset count len w := by
  simp only [advance, Master.advance, groupAt_eq verified]

def replayPrefix (entries : Array Descriptor) (bits width span packetWidth offset count : ℕ) : Option Pair :=
  advance entries bits width span packetWidth offset 0 count (Master.source bits offset)

/-- Checked cache lookup preserves the original packed result, including a
possible failure in a packed arithmetic step. -/
theorem replayPrefix_eq {bits width : ℕ} {entries : Array Descriptor}
    (verified : Verified bits width entries) (span packetWidth offset count : ℕ) :
    replayPrefix entries bits width span packetWidth offset count =
      Master.replayPrefix bits width span packetWidth offset count := by
  simp only [replayPrefix, advance_eq verified, Master.advance, Master.replayPrefix, Nat.zero_add]

end

end OppermannP2.HalfGreaves.DescriptorCache
