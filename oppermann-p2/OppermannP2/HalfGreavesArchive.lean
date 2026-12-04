import OppermannP2.HalfGreavesRow
import LegendreP2.GreavesFirstAgreement
import LegendreP2.GreavesFirstHard4

/-! The four hard cutoffs in the half-window replay are earlier states of
the sibling's already checked packed master table. A pure score slice
adjusts its geometry to radius `n/2` for every 4-aligned half row. -/

namespace OppermannP2.HalfGreaves
open Finset LegendreP2
open LegendreP2.FiniteSieve
open LegendreP2.Greaves (strideTable fold_slice)
open LegendreP2.Greaves.First (Descriptor hardAdvance hardAdvance_join hardSegment shortTop
  stages stages_agree startWords startWords_agrees projection head_agrees)
open Simd (Agrees words)
open Packed (Pair)

namespace Recurrence

noncomputable section

noncomputable def archivedHard (bits : ℕ) : Pair :=
  if bits = 9 then Greaves.First.Hard3.state8
  else if bits = 10 then Greaves.First.Hard3.state40
  else if bits = 11 then Greaves.First.Hard3.output
  else Greaves.First.Hard4.state32

theorem archived_trace {bits : ℕ} (bmin : 9 ≤ bits) (bmax : bits ≤ 12) :
    hardAdvance 0 (32*bits-64) startWords = some (archivedHard bits) := by
  have h1 := @hardAdvance_join 0 72 72 startWords
    Greaves.First.Hard0.output Greaves.First.Hard1.output
    Greaves.First.Hard0.transition Greaves.First.Hard1.transition
  have h2 := @hardAdvance_join 0 144 72 startWords
    Greaves.First.Hard1.output Greaves.First.Hard2.output h1 Greaves.First.Hard2.transition
  have h3 := @hardAdvance_join 0 216 72 startWords
    Greaves.First.Hard2.output Greaves.First.Hard3.output h2 Greaves.First.Hard3.transition
  interval_cases bits
  · exact @hardAdvance_join 0 216 8 startWords
      Greaves.First.Hard2.output Greaves.First.Hard3.state8 h2 Greaves.First.Hard3.joined8
  · exact @hardAdvance_join 0 216 40 startWords
      Greaves.First.Hard2.output Greaves.First.Hard3.state40 h2 Greaves.First.Hard3.joined40
  · exact h3
  · exact @hardAdvance_join 0 288 32 startWords
      Greaves.First.Hard3.output Greaves.First.Hard4.state32 h3 Greaves.First.Hard4.joined32

def master (i : ℕ) : Table :=
  (hardGroups i).foldl (fun t b => step Grid.Q Greaves.First.top b t) Greaves.First.baseTable

theorem master_agrees {bits : ℕ} (bmin : 9 ≤ bits) (bmax : bits ≤ 12) :
    Agrees words shortTop (strideTable 4 (master (32*bits-64))) (archivedHard bits) := by
  let i := 32*bits-64
  have trace := archived_trace bmin bmax
  change stages shortTop ((hardSegment 0 i).map Descriptor.group) startWords = _ at trace
  have lists : ((hardSegment 0 i).map Descriptor.group) = hardGroups i := by
    simp only [hardSegment, hardGroups, List.map_map, Nat.zero_add, Function.comp_def]
  rw [lists] at trace
  have blocks (g : Group) (hg : g ∈ hardGroups i) : 0 < g.score ∧ 4 ∣ g.score := by
    unfold hardGroups at hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    change 0 < 260+4*j ∧ 4 ∣ 260+4*j
    omega
  have init : Agrees words (shortTop-0) (projection 0 Greaves.First.baseTable) startWords := by
    simpa [projection, Greaves.slice, strideTable] using startWords_agrees
  have t := stages_agree (l:=0) (Nat.zero_le _) _ blocks init trace
  simpa [master, projection, Greaves.slice, strideTable] using t

theorem hard_Greaves.slice {lo : ℕ} (hlo : 1 ≤ lo) (hhi : lo ≤ 15872) (i : ℕ) :
    hardTable lo i = Greaves.slice (master i) (15872-lo) := by
  let off := 15872-lo
  have cut : Greaves.First.top - off = lo+511 := by
    change 16383-(15872-lo) = lo+511
    omega
  have addr (s : ℕ) : (s:ℤ) - ((lo-1:ℕ):ℤ) =
      ((off+s:ℕ):ℤ) - ((Greaves.First.start+127:ℕ):ℤ) := by
    change (s:ℤ) - ((lo-1:ℕ):ℤ) = ((15872-lo+s:ℕ):ℤ) - (15871:ℕ)
    omega
  have seed : initial lo = Greaves.slice Greaves.First.baseTable off := by
    simp only [initial, Greaves.slice, Greaves.First.baseTable, Greaves.Wheel.Six.seed, addr]
  unfold hardTable master
  rw [← cut, seed]
  exact fold_slice Grid.Q Greaves.First.top (hardGroups i) Greaves.First.baseTable
    (l:=off) (by change 15872-lo ≤ 16383; omega)

def hardOffset (lo : ℕ) : ℕ := (15872-lo)/4

noncomputable def archivedSlice (lo bits : ℕ) : Pair :=
  ⟨SimdWords.drop (archivedHard bits).a (hardOffset lo),
    SimdWords.drop (archivedHard bits).b (hardOffset lo)⟩

/-- Full positive and negative archived hard tables for any aligned row. -/
theorem hard_packed_agrees {lo bits : ℕ} (hlo : 1 ≤ lo) (hhi : lo ≤ 15872)
    (align : 4 ∣ lo) (bmin : 9 ≤ bits) (bmax : bits ≤ 12) :
    Agrees words ((lo+511)/4) (compressedHard lo (32*bits-64)) (archivedSlice lo bits) := by
  have h0 : 4 ∣ 15872-lo := Nat.dvd_sub (by decide) align
  have offEq : 4*hardOffset lo = 15872-lo := Nat.mul_div_cancel' h0
  have topEq : shortTop - hardOffset lo = (lo+511)/4 := by
    change 4095-(15872-lo)/4 = (lo+511)/4
    omega
  have bd : hardOffset lo ≤ shortTop := by change (15872-lo)/4 ≤ 4095; omega
  have packed := head_agrees (master_agrees bmin bmax) bd
  rw [topEq] at packed
  have eq : projection (hardOffset lo) (master (32*bits-64)) =
      compressedHard lo (32*bits-64) := by
    rw [compressedHard_eq, hard_Greaves.slice hlo hhi]
    unfold projection Greaves.slice strideTable
    rw [← offEq]
    simp only [Nat.mul_add, Nat.add_comm]
  rw [eq] at packed
  exact packed

theorem baseWord_readout {lo bits : ℕ} (hlo : 1 ≤ lo) (hhi : lo ≤ 15872)
    (align : 4 ∣ lo) (bmin : 9 ≤ bits) (bmax : bits ≤ 12) :
    baseWord lo bits = SimdWords.digit (archivedHard bits).b (hardOffset lo) := by
  have hh := (hard_packed_agrees hlo hhi align bmin bmax 0 (Nat.zero_le _)).2
  unfold baseWord
  rw [hh]
  simp [archivedSlice, Simd.wordTable, words, SimdWords.digit_drop]

/-- Actual first-row base numerator taken from the checked, cropped master
state, without replaying the 224 hard stages. -/
theorem first_base_word : baseWord 7040 9 = 785090807729 := by
  rw [baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

end

end Recurrence

end OppermannP2.HalfGreaves
