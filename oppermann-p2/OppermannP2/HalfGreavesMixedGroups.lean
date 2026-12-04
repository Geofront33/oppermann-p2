import OppermannP2.HalfGreavesGroupRestrict
import OppermannP2.HalfGreavesDescriptor4096
import OppermannP2.HalfGreavesSubpacketBound

/-! The 4096 cutoff uses forty exact groups, then starts the analytic bank
at score 2816. All rows use the same artificial analytic group size. -/

namespace OppermannP2.HalfGreaves.MixedGroups

open LegendreP2
open LegendreP2.FiniteSieve (Group)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.Greaves (GroupCertificate soften)
open LegendreP2.Greaves.First (cell cell_certificate stages)
open LegendreP2.MarkBuckets (bucket)
open ExplicitPrimeEstimates (ThetaRoot)
open DescriptorCache (descriptors4096 descriptors4096_verified)
open FullExact (Row start stop)
open Pilot (stored)
open Reduced (Y Z top)

noncomputable section

def edgeAt (i : ℕ) : ℕ := if i ≤ 40 then 1536+32*i else 2816+64*(i-40)

theorem edgeAt_mono : Monotone edgeAt := by
  intro i j order
  unfold edgeAt
  split_ifs <;> omega

def groupAt (i : ℕ) : Group :=
  if i < 40 then (DescriptorCache.descriptorAt descriptors4096 12 32 i).group
  else Greaves.Analytic.group Grid.Q 16383 (edgeAt i) (edgeAt (i+1))

theorem group_score (i : ℕ) : (groupAt i).score = edgeAt (i+1) := by
  unfold groupAt
  split
  next h =>
    rw [DescriptorCache.descriptorAt_eq descriptors4096_verified]
    change 1536+32*(i+1) = edgeAt (i+1)
    simp [edgeAt, show i+1 ≤ 40 by omega]
  next => rfl

theorem group_alignment (i : ℕ) : 0 < (groupAt i).score ∧ 4 ∣ (groupAt i).score := by
  rw [group_score]
  unfold edgeAt
  split_ifs <;> omega

theorem group_certified (root : ThetaRoot) {height i : ℕ} (top_le : height ≤ 16383)
    (hi : edgeAt (i+1) ≤ 6656) :
    GroupCertificate Grid.Q height (bucket (edgeAt i) (edgeAt (i+1))) (groupAt i) 1 := by
  unfold groupAt
  split
  next exactGroup =>
    rw [DescriptorCache.descriptorAt_eq descriptors4096_verified]
    simp only [edgeAt, ite_eq_left (show i ≤ 40 by omega), ite_eq_left (show i+1 ≤ 40 by omega)]
    exact cell_certificate (by omega) (by omega)
  next analyticGroup =>
    have lo : 2816 ≤ edgeAt i := by unfold edgeAt; split_ifs <;> omega
    have width : edgeAt (i+1) ≤ edgeAt i+64 := by unfold edgeAt; split_ifs <;> omega
    exact analytic_certificate_master root (by decide) top_le lo (edgeAt_mono (by omega)) width hi

def usedAt (extra cutoff : ℕ) : ℕ :=
  min 40 ((cutoff-1536)/32) + min extra ((cutoff-2816)/64)

theorem usedAt_le (extra cutoff : ℕ) : usedAt extra cutoff ≤ 40+extra :=
  Nat.add_le_add (min_le_left _ _) (min_le_left _ _)

theorem edgeAt_le_cutoff {i extra cutoff : ℕ} (lo : 1536 ≤ cutoff)
    (selected : i ≤ usedAt extra cutoff) : edgeAt i ≤ cutoff := by
  by_cases cutoffLow : cutoff < 2816
  · have zero : cutoff-2816 = 0 := by omega
    have safe : i ≤ min 40 ((cutoff-1536)/32) := by simpa [usedAt, zero] using selected
    have exactOrder := safe.trans (min_le_left _ _)
    have endpoint := safe.trans (min_le_right _ _)
    simp only [edgeAt, ite_eq_left exactOrder]
    omega
  · by_cases exactOrder : i ≤ 40
    · simp only [edgeAt, ite_eq_left exactOrder]
      omega
    · have tailOrder : i-40 ≤ (cutoff-2816)/64 := by
        have selected' := selected.trans
          (Nat.add_le_add (min_le_left 40 ((cutoff-1536)/32)) (min_le_right extra ((cutoff-2816)/64)))
        omega
      simp only [edgeAt, ite_eq_right exactOrder]
      omega

def used (r : Row) (j extra : ℕ) : ℕ :=
  if stop r j < Y r then usedAt extra (min (start r j) (Y r-stop r j+256)) else 0

def softenedAt (den i : ℕ) : Group :=
  soften Grid.Q (den+256-edgeAt (i+1)) den (groupAt i)

def packedRun (r : Row) (j extra : ℕ) : Option Pair :=
  stages (top r/4-stored (start r j))
    ((List.range (used r j extra)).map (softenedAt (Y r-stop r j))) (FullExact.source r j)

def masterPrefix (span lane count : ℕ) : Option Pair :=
  stages (4095-lane) ((List.range count).map (softenedAt (Master.denominator span 32 lane)))
    (Master.source 12 lane)

def masterAdvance (span lane count len : ℕ) (state : Pair) : Option Pair :=
  stages (4095-lane)
    ((List.range len).map (fun i => softenedAt (Master.denominator span 32 lane) (count+i))) state

theorem extend_masterPrefix {span lane count len : ℕ} {before after : Pair}
    (saved : masterPrefix span lane count = some before)
    (ran : masterAdvance span lane count len before = some after) :
    masterPrefix span lane (count+len) = some after := by
  unfold masterPrefix stages at saved ⊢
  simp only [List.range_add, List.map_append, List.map_map, Function.comp_def, List.foldlM_append]
  rw [saved]
  exact ran

attribute [local irreducible] used softenedAt stages Master.source

set_option maxRecDepth 10000 in
/-- Rows with the same score span and master lane use the same mixed prefix. -/
theorem packedRun_master {r : Row} (v : FullExact.Valid r) (bits : r.bits = 12) (j extra : ℕ) :
    packedRun r j extra = masterPrefix (r.hi-r.lo) (Master.lane r.lo (start r j)) (used r j extra) := by
  let lane := Master.lane r.lo (start r j)
  let blocks (den : ℕ) := (List.range (used r j extra)).map (softenedAt den)
  have first := v.loMin
  have aligned : 4 ∣ start r j := by unfold start Z; omega
  have depth : top r/4-stored (start r j) = 4095-lane :=
    Master.depth_alignment v.loMax (start r j)
  have denominator : Y r-stop r j = Master.denominator (r.hi-r.lo) 32 lane :=
    Master.denominator_alignment (by omega : 128 ≤ r.lo) v.loMax v.hiMin v.aligned aligned 32
  have seed : FullExact.source r j = Master.source 12 lane :=
    (Master.source_alignment r.lo r.bits (start r j)).trans (congrArg (fun b => Master.source b lane) bits)
  unfold packedRun masterPrefix
  exact (congrArg (fun d => stages d (blocks (Y r-stop r j)) (FullExact.source r j)) depth).trans
    (congrArg₂ (stages (4095-lane)) (congrArg blocks denominator) seed)

end

end OppermannP2.HalfGreaves.MixedGroups
