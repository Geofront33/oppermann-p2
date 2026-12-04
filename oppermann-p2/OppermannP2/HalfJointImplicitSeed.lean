import OppermannP2.HalfJointChannels
import LegendreP2.GreavesFullSeedWords
import Batteries.Tactic.OpenPrivate

/-! The period-2310 seed for either physical half-window, with the rough
cutoff and the absolute coordinates of the implicit joint rows. -/

namespace OppermannP2.HalfJoint.ImplicitSeed

open LegendreP2 FiniteSieve
open Greaves (fold_slice slice)
open Greaves.First (cell_certificate prior)
open Greaves.Wheel.Full.PackedSeed (rowSeed)
open private initial_prior from OppermannP2.HalfJointHard

def shortHard (lo top i : ℕ) : Table :=
  (HalfJoint.hardGroups i).foldl (fun t g => step Grid.Q top g t) (HalfJoint.initial lo)

theorem short_hard_sound {n lo hi top : ℕ} (large : 511 ≤ n) (bot : 1 ≤ lo)
    (row : InFiniteScore lo hi n) (room : top ≤ lo+639) (left i : ℕ)
    (cap : 448+4*i ≤ 2816) :
    HardBounds Grid.Q n left top (prior (448+4*i)) (shortHard lo top i) := by
  induction i with
  | zero =>
    have init : HardBounds Grid.Q n left (lo+639) (prior 448) (HalfJoint.initial lo) := by
      simpa only [initial_prior] using row_seed_sound (a:=left) large bot row
    intro d s hd live pow cop up
    exact init d s hd (live.trans room) pow cop up
  | succ i ih =>
    have cert := cell_certificate (a:=448+4*i) (upper:=top) (by omega : 0 < 452+4*i)
      (by omega : 452+4*i ≤ 2816)
    have next := hard_step (by omega : 448+4*i ≤ 452+4*i) cert (ih (by omega))
    simpa only [shortHard, HalfJoint.hardGroups, List.range_succ, List.map_append, List.map_cons,
      List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil,
      show 448+4*(i+1)=452+4*i by omega] using next

def masterSeed (master bits : ℕ) : Table :=
  (HalfJoint.hardGroups (32*bits-112)).foldl (fun t g => step Grid.Q (master+639) g t)
    (rowSeed master)

private theorem wheel_projection {master lo : ℕ} (bot : 1 ≤ lo) (room : lo ≤ master+128) :
    slice (rowSeed master) (master+128-lo) = HalfJoint.initial lo := by
  have coord (s : ℕ) : (((master+128-lo)+s:ℕ):ℤ)-(master+127:ℕ) = (s:ℤ)-(lo-1:ℕ) := by
    push_cast [Nat.cast_sub room, Nat.cast_sub bot]
    ring
  apply congrArg₂ Table.mk <;> funext s <;>
    simp only [rowSeed,Greaves.Wheel.Full.seed,coord]

/-- Translate the common wheel before applying the exact hard cutoff, at
the same upper address used by the archived packed updates. -/
theorem seed_projection {master lo bits : ℕ} (bot : 1 ≤ lo) (room : lo ≤ master+128) :
    slice (masterSeed master bits) (master+128-lo) = shortHard lo (lo+511) (32*bits-112) := by
  unfold masterSeed shortHard
  rw [←fold_slice Grid.Q (master+639) _ (rowSeed master) (l:=master+128-lo) (by omega),
    wheel_projection bot room, show master+639-(master+128-lo)=lo+511 by omega]

theorem seed_sound {n lo hi master bits : ℕ} (large : 511 ≤ n) (bot : 1 ≤ lo)
    (room : lo ≤ master+128) (row : InFiniteScore lo hi n) (lowBits : 4 ≤ bits)
    (highBits : bits ≤ 22) (left : ℕ) :
    HardBounds Grid.Q n left (lo+511) ((2^bits:ℕ).primesBelow)
      (slice (masterSeed master bits) (master+128-lo)) := by
  rw [seed_projection bot room]
  have sound := short_hard_sound large bot row (top:=lo+511) (by omega) left (32*bits-112) (by omega)
  rw [show 448+4*(32*bits-112)=128*bits by omega] at sound
  have eq : Cutpoints.edge (128*bits:ℕ) = ((2^bits:ℕ):ℝ) := by
    unfold Cutpoints.edge
    push_cast
    rw [show (128*(bits:ℝ))/128=(bits:ℝ) by ring, Real.rpow_natCast]
  simpa only [prior,eq,Nat.ceil_natCast] using sound

#print axioms seed_sound

end OppermannP2.HalfJoint.ImplicitSeed
