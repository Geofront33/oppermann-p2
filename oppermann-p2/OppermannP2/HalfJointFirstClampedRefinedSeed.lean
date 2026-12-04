import OppermannP2.HalfJointClampedReplay
import LegendreP2.JointRefinedGroups
import LegendreP2.JointWheelHardSound

/-! The refined Legendre master starts 128 score units later when used on a
half window. Its verified hard-wheeled seed represents the half seed on the
overlapping addresses. -/

namespace OppermannP2.HalfJoint.FirstClamped.Refined

open LegendreP2 FiniteSieve HalfGreaves.Recurrence
open LegendreP2.Greaves (slice fold_slice strideTable)
open LegendreP2.Greaves.First (prior cell cell_certificate)
open LegendreP2.Greaves.Wheel.Full.PackedSeed (rowSeed)
open LegendreP2.FiniteSieve.Simd (Agrees words)
open LegendreP2.FiniteSieve.SimdWords (digit)
open private initial_prior from OppermannP2.HalfJointHard

set_option maxRecDepth 20000

abbrev low : ℕ := 13000
abbrev shift : ℕ := 12728
abbrev top : ℕ := 13511
abbrev masterY : ℕ := 12600

def seed : Table := slice (Greaves.JointWheel.baseTable 25600 400) shift

private theorem seed_groups (i : ℕ) : Greaves.JointWheel.hardGroups i = HalfJoint.hardGroups i := by
  unfold Greaves.JointWheel.hardGroups HalfJoint.hardGroups Greaves.First.hardSegment
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  change (cell (256+4*(48+j)) (260+4*(48+j))).group = (cell (448+4*j) (452+4*j)).group
  rw [show 256+4*(48+j)=448+4*j by omega, show 260+4*(48+j)=452+4*j by omega]

private theorem projected_wheel : slice (rowSeed 25600) shift = initial low := by
  have coord (s : ℕ) : ((shift+s:ℕ):ℤ)-(25600+127:ℕ) = (s:ℤ)-(low-1:ℕ) := by
    norm_num [shift, low, Nat.cast_add]
    ring
  apply congrArg₂ Table.mk <;> funext s <;>
    simp only [rowSeed, Greaves.Wheel.Full.seed, coord]

def shortHard (i : ℕ) : Table :=
  (HalfJoint.hardGroups i).foldl (fun t g => step Grid.Q top g t) (initial low)

theorem seed_eq : seed = shortHard 400 := by
  unfold seed Greaves.JointWheel.baseTable shortHard
  rw [← fold_slice Grid.Q (25600+639) _ (rowSeed 25600) (l:=shift) (by decide),
    projected_wheel, seed_groups]
  rfl

theorem short_hard_sound {n hi : ℕ} (large : 511 ≤ n) (row : InFiniteScore low hi n)
    (left i : ℕ) (cap : 448+4*i ≤ 2816) :
    HardBounds Grid.Q n left top (prior (448+4*i)) (shortHard i) := by
  induction i with
  | zero =>
    have init : HardBounds Grid.Q n left 13639 (prior 448) (initial low) := by
      simpa only [initial_prior] using row_seed_sound (a:=left) large (by decide) row
    intro d s hd live pow cop up
    exact init d s hd (live.trans (by decide)) pow cop up
  | succ i ih =>
    have cert := cell_certificate (a:=448+4*i) (upper:=top) (by omega : 0 < 452+4*i)
      (by omega : 452+4*i ≤ 2816)
    have next := hard_step (by omega : 448+4*i ≤ 452+4*i) cert (ih (by omega))
    simpa only [shortHard, HalfJoint.hardGroups, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil,
      show 448+4*(i+1)=452+4*i by omega] using next

theorem seed_sound {n hi : ℕ} (large : 511 ≤ n) (row : InFiniteScore low hi n) (left : ℕ) :
    HardBounds Grid.Q n left top (prior 2048) seed := by
  rw [seed_eq]
  exact short_hard_sound large row left 400 (by decide)

theorem shifted_read {baseTable : Table} {pair : Packed.Pair} {lane : ℕ}
    (agreement : Agrees words 6559 (strideTable 4 baseTable) pair) (live : 4*lane ≤ top) :
    (slice baseTable shift).pos (4*lane) = digit pair.a (3182+lane) ∧
    (slice baseTable shift).neg (4*lane) = -(digit pair.b (3182+lane) : ℤ) := by
  have span : 3182+lane ≤ 6559 := by unfold top at live; omega
  have data := agreement (3182+lane) span
  have address : 4*(3182+lane) = shift+4*lane := by unfold shift; omega
  change baseTable.pos (4*(3182+lane)) = digit pair.a (3182+lane) ∧
    baseTable.neg (4*(3182+lane)) = -(digit pair.b (3182+lane) : ℤ) at data
  change baseTable.pos (shift+4*lane) = digit pair.a (3182+lane) ∧
    baseTable.neg (shift+4*lane) = -(digit pair.b (3182+lane) : ℤ)
  exact ⟨(congrArg baseTable.pos address.symm).trans data.1,
    (congrArg baseTable.neg address.symm).trans data.2⟩

/-- The same shifted start has a readout from the already-checked packed
Legendre seed. -/
theorem seed_read {lane : ℕ} (live : 4*lane ≤ top) :
    seed.pos (4*lane) = digit Greaves.JointWheel.Hard6.output.a (3182+lane) ∧
    seed.neg (4*lane) = -(digit Greaves.JointWheel.Hard6.output.b (3182+lane) : ℤ) :=
  shifted_read Greaves.JointWheel.hard_agree live

end OppermannP2.HalfJoint.FirstClamped.Refined
