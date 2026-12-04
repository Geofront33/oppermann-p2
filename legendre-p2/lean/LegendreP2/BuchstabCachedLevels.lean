module

public import LegendreP2.BuchstabCachedData
public import LegendreP2.BuchstabFineMaster

@[expose] public section

namespace LegendreP2.Greaves.BuchstabCache
open First FiniteSieve Simd
open Packed (Pair)
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem first_take (n : ℕ) (le : n≤576) : hard.take n=hardSegment 0 n := by
  simp only [hard,hardSegment,←List.map_take,List.take_range,min_eq_left le,Nat.zero_add]

private theorem groups_split (i : ℕ) :
    BuchstabTwoCut.Fine.groups i=
      ((hardSegment 0 (min (544+16*i) 576)).map Descriptor.group)++extra i := by
  simp only [BuchstabTwoCut.Fine.groups,extra,first_take _ (min_le_right ..),List.append_assoc]

private theorem run_groups (i : ℕ) (bound : i < 23) :
    stages shortTop (BuchstabTwoCut.Fine.groups i) startWords=some (snapshot i) := by
  rw [groups_split]
  by_cases low : i<2
  · interval_cases i
    · rw [show extra 0=[] from rfl,List.append_nil]
      exact hard544
    · rw [show extra 1=[] from rfl,List.append_nil]
      exact hard560
  · have full : min (544+16*i) 576=576 := by omega
    rw [full]
    have run := hard576
    have rest := trace_extra (i:=i) (by omega) bound
    unfold hardAdvance stages at run
    unfold stages
    rw [List.foldlM_append,run]
    exact rest

private theorem aligned (i : ℕ) {g : Group} (hg : g∈BuchstabTwoCut.Fine.groups i) :
    0<g.score ∧ 4∣g.score := by
  unfold BuchstabTwoCut.Fine.groups at hg
  obtain h|h := List.mem_append.mp hg
  · obtain hard|narrow := List.mem_append.mp h
    · obtain ⟨desc,hd,rfl⟩ := List.mem_map.mp hard
      have source := List.mem_of_mem_take hd
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp source
      change 0<260+4*j ∧ 4∣260+4*j
      omega
    · obtain ⟨desc,hd,rfl⟩ := List.mem_map.mp narrow
      have source := List.mem_of_mem_take hd
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp source
      change 0<2592+32*j ∧ 4∣2592+32*j
      omega
  · have source := List.mem_of_mem_take h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp source
    change 0<2880+64*j ∧ 4∣2880+64*j
    omega

/-- Every one of the 23 half-bit cutoffs of the shared 15744 sieve.
The first three reuse the exact initial 544, 560 and 576 groups. -/
theorem agree (i : ℕ) (bound : i < 23) :
    Agrees words shortTop (strideTable 4 (BuchstabTwoCut.Fine.master i)) (snapshot i) := by
  have proj (t : Table) : projection 0 t=strideTable 4 t := by simp [projection,slice,strideTable]
  have known := Eq.mpr (congrArg (fun s=>Agrees words shortTop s startWords) (proj baseTable)) startWords_agrees
  have checked := stages_agree (l:=0) (by decide) (BuchstabTwoCut.Fine.groups i)
    (fun g hg => aligned i hg) known (run_groups i bound)
  rw [proj] at checked
  exact checked

end LegendreP2.Greaves.BuchstabCache
