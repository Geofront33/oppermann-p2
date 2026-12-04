import OppermannP2.HalfJointFirstClampedRefinedTables

namespace OppermannP2.HalfJoint.RefinedFamily

open LegendreP2 FiniteSieve
open LegendreP2.Greaves (slice strideTable fold_slice GroupCertificate)
open LegendreP2.Greaves.First (prior cell_certificate)
open LegendreP2.Greaves.Wheel.Full.PackedSeed (rowSeed)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.Simd (Agrees words)
open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint.Packed (State start update)
open LegendreP2.MarkBuckets (bucket)
open ExplicitPrimeEstimates (ThetaRoot)
open OppermannP2.HalfJoint.FirstClamped.Refined (masterSeed baseWord seedAt level group level_mono packed_agrees)
open private seed_groups from OppermannP2.HalfJointFirstClampedRefinedSeed
open private absolute_seed from OppermannP2.HalfJointFirstClampedRefinedTables
open private initial_prior from OppermannP2.HalfJointHard
open private fromBase_slice from LegendreP2.JointStreamFlow

noncomputable section

set_option Elab.async false
set_option maxRecDepth 20000

local instance : Joint.Packed.Stream.Layout := Joint.Packed.Refined.layout

/-- Absolute master lane at the zero score of the half-window row. -/
structure Geometry where
  offset : ℕ
  inside : 4*offset ≤ 25328

def Geometry.shift (G : Geometry) : ℕ := 4*G.offset
def Geometry.low (G : Geometry) : ℕ := 25728-G.shift
def Geometry.top (G : Geometry) : ℕ := 26239-G.shift
def Geometry.masterY (G : Geometry) : ℕ := 25328-G.shift
def Geometry.masterLow (G : Geometry) : ℕ := 25600-G.shift

theorem Geometry.top_identity (G : Geometry) : G.shift+G.top=26239 := by
  unfold top shift
  have := G.inside
  omega

theorem Geometry.low_positive (G : Geometry) : 1 ≤ G.low := by
  unfold low shift
  have := G.inside
  omega

def seed (G : Geometry) : Table := slice masterSeed G.shift

private theorem projected_wheel (G : Geometry) : slice (rowSeed 25600) G.shift = initial G.low := by
  have shift_eq : G.shift+G.low = 25728 := by
    unfold Geometry.low Geometry.shift
    have := G.inside
    omega
  have coord (s : ℕ) : ((G.shift+s:ℕ):ℤ)-(25600+127:ℕ) = (s:ℤ)-(G.low-1:ℕ) := by
    push_cast [Nat.cast_sub G.low_positive]
    have e : (G.shift:ℤ)+(G.low:ℤ)=25728 := by exact_mod_cast shift_eq
    omega
  apply congrArg₂ Table.mk <;> funext s <;>
    simp only [rowSeed,Greaves.Wheel.Full.seed,coord]

def shortHard (G : Geometry) (i : ℕ) : Table :=
  (HalfJoint.hardGroups i).foldl (fun t g => step Grid.Q G.top g t) (initial G.low)

theorem seed_eq (G : Geometry) : seed G=shortHard G 400 := by
  have inside : G.shift ≤ 25600+639 := by have := G.top_identity; omega
  unfold seed masterSeed Greaves.JointWheel.baseTable shortHard
  rw [← fold_slice Grid.Q (25600+639) _ (rowSeed 25600) (l:=G.shift) inside,
    projected_wheel,seed_groups]
  rfl

theorem short_hard_sound (G : Geometry) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore G.low hi n) (left i : ℕ) (cap : 448+4*i ≤ 2816) :
    HardBounds Grid.Q n left G.top (prior (448+4*i)) (shortHard G i) := by
  induction i with
  | zero =>
    have init : HardBounds Grid.Q n left (G.low+639) (prior 448) (initial G.low) := by
      simpa only [initial_prior] using row_seed_sound (a:=left) large G.low_positive row
    have top_le : G.top ≤ G.low+639 := by unfold Geometry.low Geometry.top; omega
    intro d s hd live pow cop up
    exact init d s hd (live.trans top_le) pow cop up
  | succ i ih =>
    have cert := cell_certificate (a:=448+4*i) (upper:=G.top) (by omega : 0 < 452+4*i)
      (by omega : 452+4*i ≤ 2816)
    have next := hard_step (by omega : 448+4*i ≤ 452+4*i) cert (ih (by omega))
    simpa only [shortHard, HalfJoint.hardGroups, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil,
      show 448+4*(i+1)=452+4*i by omega] using next

theorem seed_sound (G : Geometry) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore G.low hi n) (left : ℕ) : HardBounds Grid.Q n left G.top (prior 2048) (seed G) := by
  rw [seed_eq]
  exact short_hard_sound G large row left 400 (by decide)

theorem shifted_read (G : Geometry) {baseTable : Table} {pair : Pair} {lane : ℕ}
    (agreement : Agrees words 6559 (strideTable 4 baseTable) pair) (live : 4*lane ≤ G.top) :
    (slice baseTable G.shift).pos (4*lane) = digit pair.a (G.offset+lane) ∧
    (slice baseTable G.shift).neg (4*lane) = -(digit pair.b (G.offset+lane) : ℤ) := by
  have span : G.offset+lane ≤ 6559 := by
    have e := G.top_identity
    unfold Geometry.shift at e
    omega
  have data := agreement (G.offset+lane) span
  have cell_eq : 4*(G.offset+lane)=G.shift+4*lane := Nat.mul_add 4 _ _
  change baseTable.pos (4*(G.offset+lane)) = digit pair.a (G.offset+lane) ∧
    baseTable.neg (4*(G.offset+lane)) = -(digit pair.b (G.offset+lane) : ℤ) at data
  change baseTable.pos (G.shift+4*lane) = digit pair.a (G.offset+lane) ∧
    baseTable.neg (G.shift+4*lane) = -(digit pair.b (G.offset+lane) : ℤ)
  exact ⟨(congrArg baseTable.pos cell_eq.symm).trans data.1,
    (congrArg baseTable.neg cell_eq.symm).trans data.2⟩

theorem seed_read (G : Geometry) {lane : ℕ} (live : 4*lane ≤ G.top) :
    (seed G).pos (4*lane) = digit baseWord.a (G.offset+lane) ∧
    (seed G).neg (4*lane) = -(digit baseWord.b (G.offset+lane) : ℤ) :=
  shifted_read G Greaves.JointWheel.hard_agree live

theorem group_certificate (G : Geometry) (root : ThetaRoot) {i : ℕ} (bound : i < 372) :
    GroupCertificate Grid.Q G.top (bucket (level i) (level (i+1))) (group i) 1 := by
  unfold group Joint.Packed.Refined.group
  split_ifs with early bank
  · apply cell_certificate <;> unfold level Joint.Packed.Refined.level <;> split_ifs <;> omega
  · have eq1 : Joint.PrimeSegments.scoreAt (i-192) = level i := by
      unfold Joint.PrimeSegments.scoreAt level Joint.Packed.Refined.level
      split_ifs <;> omega
    have eq2 : Joint.PrimeSegments.scoreAt (i-192+1) = level (i+1) := by
      unfold Joint.PrimeSegments.scoreAt level Joint.Packed.Refined.level
      split_ifs <;> omega
    simpa only [eq1,eq2] using Joint.PrimeSegments.group_certificate (i-192) (by omega) G.top
  · have cert := HalfGreaves.analytic_certificate root (Q:=Grid.Q)
      (top:=Joint.Packed.stop) (a:=level i) (b:=level (i+1)) (by decide)
      (by unfold level Joint.Packed.Refined.level; split_ifs <;> omega)
      (level_mono (Nat.le_succ i))
      (by unfold level Joint.Packed.Refined.level; split_ifs <;> omega)
      (by unfold level Joint.Packed.Refined.level; split_ifs <;> omega)
    have fit : G.top ≤ Joint.Packed.stop := by unfold Geometry.top Joint.Packed.stop; omega
    exact ⟨cert.score_pos,fun t => cert.full (t.trans fit),cert.primes,
      cert.scored,fun j hj => cert.enclosure j (hj.trans fit)⟩

def hardAt (G : Geometry) (i : ℕ) : Table := Joint.Packed.Stream.fromBase seedAt G.masterLow i

private theorem master_relation (G : Geometry) : 25600-G.masterLow=G.shift := by
  unfold Geometry.masterLow Geometry.shift
  have := G.inside
  omega

theorem hardAt_zero (G : Geometry) : hardAt G 0 = seed G := by
  have e := master_relation G
  change slice masterSeed (25600-G.masterLow) = slice masterSeed G.shift
  exact congrArg (slice masterSeed) e

private theorem hardAt_slice (G : Geometry) (i : ℕ) : hardAt G i =
    slice (Joint.Packed.Stream.fromBase seedAt 25600 i) G.shift := by
  have e := master_relation G
  conv_rhs => rw [←e]
  apply fromBase_slice (seed:=seedAt) (low:=G.masterLow) (by change G.masterLow ≤ 25600; unfold Geometry.masterLow; omega)
  change slice masterSeed (25600-G.masterLow) = slice (seedAt 25600) (25600-G.masterLow)
  exact congrArg (fun t => slice t _) absolute_seed.symm

theorem hard_sound (G : Geometry) (root : ThetaRoot) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore G.low hi n) (left : ℕ) {i : ℕ} (bound : i ≤ 372) :
    HardBounds Grid.Q n left G.top (prior (level i)) (hardAt G i) := by
  induction i with
  | zero => rw [hardAt_zero]; exact seed_sound G large row left
  | succ i ih =>
    have extent : G.masterLow+639=G.top := by
      unfold Geometry.masterLow Geometry.top Geometry.shift
      have := G.inside
      omega
    have transition : hardAt G (i+1) = step Grid.Q G.top (group i) (hardAt G i) := by
      unfold hardAt
      rw [Joint.Packed.Stream.fromBase,extent]
      rfl
    rw [transition]
    exact hard_step (level_mono (Nat.le_succ i)) (group_certificate G root (by omega)) (ih (by omega))

theorem hard_read (G : Geometry) {states : ℕ → State} (init : start baseWord = some (states 0))
    {i lane : ℕ} (steps : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1)))
    (live : 4*lane ≤ G.top) :
    (hardAt G i).pos (4*lane) = digit (states i).hard.a (G.offset+lane) ∧
    (hardAt G i).neg (4*lane) = -(digit (states i).hard.b (G.offset+lane) : ℤ) :=
  Eq.mpr (congrArg (fun t => t.pos (4*lane) = (digit (states i).hard.a (G.offset+lane):ℤ) ∧
    t.neg (4*lane) = -(digit (states i).hard.b (G.offset+lane) : ℤ)) (hardAt_slice G i))
    (shifted_read G (packed_agrees init steps) live)

end
end OppermannP2.HalfJoint.RefinedFamily
