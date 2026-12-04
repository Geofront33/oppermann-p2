import OppermannP2.HalfGreavesReducedWords

/-! Aligned rows with the same bit cutoff and width use prefixes of the same
packed recurrence. The master coordinate identifies the initial words,
available lanes and damping denominator before any numeric replay. -/

namespace OppermannP2.HalfGreaves.Master

open LegendreP2
open LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Greaves (soften)
open LegendreP2.Greaves.First (cell stages)
open Pilot (stored)

noncomputable section

def lane (lo start : ℕ) : ℕ := Recurrence.hardOffset lo + stored start

def source (bits offset : ℕ) : Pair :=
  ⟨SimdWords.drop (Recurrence.archivedHard bits).a offset,
    SimdWords.drop (Recurrence.archivedHard bits).b offset⟩

theorem source_alignment (lo bits start : ℕ) :
    ⟨SimdWords.drop (Recurrence.archivedSlice lo bits).a (stored start),
      SimdWords.drop (Recurrence.archivedSlice lo bits).b (stored start)⟩ =
        source bits (lane lo start) := by
  simp only [source, lane, Recurrence.archivedSlice, SimdWords.drop, Nat.mul_add, Nat.shiftRight_add]

theorem depth_alignment {lo : ℕ} (hlo : lo ≤ 15872) (start : ℕ) :
    (lo+511)/4-stored start = 4095-lane lo start := by
  unfold lane Recurrence.hardOffset
  omega

theorem lane_score {lo start : ℕ} (ha : 4 ∣ lo) (hs : 4 ∣ start) :
    4*lane lo start = 15872-lo+start := by
  have dl : 4 ∣ 15872-lo := Nat.dvd_sub (by decide) ha
  have hl := Nat.mul_div_cancel' dl
  have hstart := Nat.mul_div_cancel' hs
  unfold lane Recurrence.hardOffset stored
  omega

def denominator (span packetWidth offset : ℕ) : ℕ :=
  (15872+span-128)-(4*offset+packetWidth)

theorem denominator_alignment {lo hi start : ℕ} (hlo : 128 ≤ lo) (hup : lo ≤ 15872)
    (hhi : lo ≤ hi) (ha : 4 ∣ lo) (hs : 4 ∣ start) (packetWidth : ℕ) :
    (hi-128)-(start+packetWidth) = denominator (hi-lo) packetWidth (lane lo start) := by
  unfold denominator
  rw [lane_score ha hs]
  omega

def edgeAt (bits groupWidth i : ℕ) : ℕ := 128*bits+groupWidth*i

def groupAt (bits groupWidth den i : ℕ) : Group :=
  let a := edgeAt bits groupWidth i
  let b := edgeAt bits groupWidth (i+1)
  soften Grid.Q (den+256-b) den (cell a b).group

def advance (bits groupWidth span packetWidth offset count len : ℕ) (w : Pair) : Option Pair :=
  stages (4095-offset)
    ((List.range len).map (fun i => groupAt bits groupWidth (denominator span packetWidth offset) (count+i))) w

def replayPrefix (bits groupWidth span packetWidth offset count : ℕ) : Option Pair :=
  stages (4095-offset)
    ((List.range count).map (groupAt bits groupWidth (denominator span packetWidth offset))) (source bits offset)

/-- A previously certified prefix can be extended from its saved state. -/
theorem extend_prefix {bits groupWidth span packetWidth offset count len : ℕ} {w out : Pair}
    (saved : replayPrefix bits groupWidth span packetWidth offset count = some w)
    (ran : advance bits groupWidth span packetWidth offset count len w = some out) :
    replayPrefix bits groupWidth span packetWidth offset (count+len) = some out := by
  unfold replayPrefix stages at saved ⊢
  simp only [List.range_add, List.map_append, List.map_map, Function.comp_def, List.foldlM_append]
  rw [saved]
  exact ran

/-- The same master prefix verifies either translated packet when the geometry
has the same master lane. Group and packet widths are parameters. -/
theorem packed_alignment {lo hi bits start : ℕ} (hlo : 128 ≤ lo) (hup : lo ≤ 15872)
    (hhi : lo ≤ hi) (ha : 4 ∣ lo) (hs : 4 ∣ start) (groupWidth packetWidth count : ℕ) :
    stages ((lo+511)/4-stored start)
      ((List.range count).map (groupAt bits groupWidth ((hi-128)-(start+packetWidth))))
      ⟨SimdWords.drop (Recurrence.archivedSlice lo bits).a (stored start),
        SimdWords.drop (Recurrence.archivedSlice lo bits).b (stored start)⟩ =
        replayPrefix bits groupWidth (hi-lo) packetWidth (lane lo start) count := by
  rw [source_alignment, depth_alignment hup, denominator_alignment hlo hup hhi ha hs]
  rfl

theorem reduced_packet_low {r : Reduced.Row} (v : Reduced.ValidLow r) (j : ℕ) :
    Reduced.packedRun r j = replayPrefix r.bits 128 (r.hi-r.lo) 256
      (lane r.lo (Reduced.start r j)) (Reduced.used r j) := by
  have lo := v.loMin
  have hs : 4 ∣ Reduced.start r j := by unfold Reduced.start Reduced.Z; omega
  exact packed_alignment (by omega) v.loMax v.hiMin v.aligned hs 128 256 (Reduced.used r j)

theorem reduced_packet {r : Reduced.Row} (v : Reduced.Valid r) (j : ℕ) :
    Reduced.packedRun r j = replayPrefix r.bits 128 (r.hi-r.lo) 256
      (lane r.lo (Reduced.start r j)) (Reduced.used r j) :=
  reduced_packet_low v.toLow j

end

end OppermannP2.HalfGreaves.Master
