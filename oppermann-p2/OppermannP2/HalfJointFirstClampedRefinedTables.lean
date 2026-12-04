import OppermannP2.HalfJointFirstClampedRefinedSeed
import OppermannP2.HalfGreavesGroups
import LegendreP2.JointStreamFlow

namespace OppermannP2.HalfJoint.FirstClamped.Refined

open LegendreP2 FiniteSieve
open LegendreP2.Greaves (slice strideTable GroupCertificate)
open LegendreP2.Greaves.First (prior cell cell_certificate compressed)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.Simd (Agrees words)
open LegendreP2.FiniteSieve.SimdWords (digit checkedMulDiv)
open LegendreP2.Joint.Packed (State start update count view rule coords regs)
open LegendreP2.MarkBuckets (bucket)
open ExplicitPrimeEstimates (ThetaRoot)
open private fromBase_slice fromBase_next transition_data from LegendreP2.JointStreamFlow

set_option maxRecDepth 20000
set_option Elab.async false

noncomputable section

local instance : Joint.Packed.Stream.Layout := Joint.Packed.Refined.layout

abbrev level := Joint.Packed.Refined.level
abbrev group := Joint.Packed.Refined.group

theorem level_mono : Monotone level :=
  monotone_nat_of_le_succ Joint.Packed.Refined.growing

theorem group_certificate (root : ThetaRoot) {i : ℕ} (bound : i < 351) :
    GroupCertificate Grid.Q top (bucket (level i) (level (i+1))) (group i) 1 := by
  unfold group Joint.Packed.Refined.group
  split_ifs with early bank
  · apply cell_certificate <;> unfold level Joint.Packed.Refined.level <;> split_ifs <;> omega
  · have eq1 : Joint.PrimeSegments.scoreAt (i-192) = level i := by
      unfold Joint.PrimeSegments.scoreAt level Joint.Packed.Refined.level
      split_ifs <;> omega
    have eq2 : Joint.PrimeSegments.scoreAt (i-192+1) = level (i+1) := by
      unfold Joint.PrimeSegments.scoreAt level Joint.Packed.Refined.level
      split_ifs <;> omega
    simpa only [eq1,eq2] using Joint.PrimeSegments.group_certificate (i-192) (by omega) top
  · have cert := HalfGreaves.analytic_certificate root (Q:=Grid.Q)
      (top:=Joint.Packed.stop) (a:=level i) (b:=level (i+1)) (by decide)
      (by unfold level Joint.Packed.Refined.level; split_ifs <;> omega)
      (level_mono (Nat.le_succ i))
      (by unfold level Joint.Packed.Refined.level; split_ifs <;> omega)
      (by unfold level Joint.Packed.Refined.level; split_ifs <;> omega)
    exact ⟨cert.score_pos, fun t => cert.full (t.trans (by decide)), cert.primes,
      cert.scored, fun j hj => cert.enclosure j (hj.trans (by decide))⟩

abbrev masterSeed : Table := Greaves.JointWheel.baseTable 25600 400
abbrev baseWord : Pair := Greaves.JointWheel.Hard6.output

def seedAt (l : ℕ) : Table := slice masterSeed (25600-l)

private theorem slice_zero (t : Table) : slice t 0 = t := by
  cases t
  simp [slice]

private theorem absolute_seed : seedAt 25600 = masterSeed := slice_zero masterSeed

def hardAt (i : ℕ) : Table := Joint.Packed.Stream.fromBase seedAt 12872 i

private theorem hardAt_slice (i : ℕ) : hardAt i =
    slice (Joint.Packed.Stream.fromBase seedAt 25600 i) shift := by
  apply fromBase_slice (seed:=seedAt) (low:=12872) (by decide)
  change slice masterSeed shift = slice (seedAt 25600) shift
  exact congrArg (fun t => slice t shift) absolute_seed.symm

theorem hard_sound (root : ThetaRoot) {n hi : ℕ} (large : 511 ≤ n)
    (row : InFiniteScore low hi n) (left : ℕ) {i : ℕ} (bound : i ≤ 351) :
    HardBounds Grid.Q n left top (prior (level i)) (hardAt i) := by
  induction i with
  | zero => exact seed_sound large row left
  | succ i ih =>
    exact hard_step (level_mono (Nat.le_succ i)) (group_certificate root (by omega)) (ih (by omega))

theorem start_hard {base : Pair} {s : State} (h : start base = some s) : s.hard = base := by
  simp only [start, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨p, _, n, _, u, _, v, _, rfl⟩ := h
  rfl

theorem packed_agrees {states : ℕ → State} (init : start baseWord = some (states 0))
    {i : ℕ} (steps : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1))) :
    Agrees words 6559 (strideTable 4 (Joint.Packed.Stream.fromBase seedAt 25600 i)) (states i).hard := by
  induction i with
  | zero =>
    change Agrees words 6559 (strideTable 4 (seedAt 25600)) (states 0).hard
    exact Eq.mpr (congrArg₂ (fun t p => Agrees words 6559 (strideTable 4 t) p)
      absolute_seed (start_hard init)) Greaves.JointWheel.hard_agree
  | succ i ih =>
    obtain ⟨_, _, hard, _, _, _⟩ := transition_data (i:=i) (steps i (by omega))
    exact fromBase_next (seed:=seedAt) i (ih (fun j hj => steps j (by omega))) hard

theorem hard_read {states : ℕ → State} (init : start baseWord = some (states 0))
    {i lane : ℕ} (steps : ∀ j < i, update baseWord (states j) (group j) = some (states (j+1)))
    (live : 4*lane ≤ top) :
    (hardAt i).pos (4*lane) = digit (states i).hard.a (3182+lane) ∧
    (hardAt i).neg (4*lane) = -(digit (states i).hard.b (3182+lane) : ℤ) :=
  Eq.mpr (congrArg (fun t => t.pos (4*lane) = (digit (states i).hard.a (3182+lane):ℤ) ∧
    t.neg (4*lane) = -(digit (states i).hard.b (3182+lane) : ℤ)) (hardAt_slice i))
    (shifted_read (packed_agrees init steps) live)

end
end OppermannP2.HalfJoint.FirstClamped.Refined
