import OppermannP2.HalfJointRefinedFamilyTables
import OppermannP2.HalfJointFirstClampedRefinedRule

namespace OppermannP2.HalfJoint.RefinedFamily

open Finset LegendreP2 FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (State amount view count bias intercept env regs previous jointIndex Expr)
open LegendreP2.Joint.Direct25 (Channels)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit)
open OppermannP2.HalfJoint.FirstClamped.Refined (shifted_lane)

set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option Elab.async false

def channels (G : Geometry) (state : State) : Channels :=
  fun m s up => view (state.word m up) (G.offset+s/4)

theorem affine_amount (G : Geometry) (m lane : ℕ) :
    clampedAmount G.masterY (-672) m (4*lane) = amount m (G.offset+lane) := by
  unfold clampedAmount amount intercept Geometry.masterY Geometry.shift Joint.Packed.Y Joint.Packed.rebate
  rw [Nat.cast_sub G.inside]
  push_cast
  ring

theorem count_live (G : Geometry) {lane : ℕ} (live : 4*lane ≤ G.top) : G.offset+lane < count := by
  have e := G.top_identity
  unfold Geometry.shift at e
  unfold count
  omega

theorem abs_room (G : Geometry) (lane extra : ℕ) :
    4*(G.offset+lane)+extra ≤ Joint.Packed.stop ↔ 4*lane+extra ≤ G.top := by
  have e := G.top_identity
  unfold Geometry.shift at e
  unfold Joint.Packed.stop
  omega

private theorem view_at {w : ℕ} {x : ℕ} : (digit w x:ℤ)-bias = view w x := rfl

theorem previous_eq (G : Geometry) {base after : Pair} {before : Table} {state : State}
    {c₁ c₂ lane v m j : ℕ} (up : Bool) (hm : m ≤ 1) (hj : j ≤ 2) (aligned : 4 ∣ v)
    (room : 4*lane+j*v ≤ G.top)
    (p : before.pos (4*lane+j*v) = digit state.hard.a (G.offset+lane+j*(v/4)))
    (n : before.neg (4*lane+j*v) = -(digit state.hard.b (G.offset+lane+j*(v/4)) : ℤ)) :
    (previous m up j v).scalar (env base state after c₁ c₂) count (G.offset+lane) =
      clampedRead (-672) before (channels G state) (m+j) (4*lane+j*v) up := by
  have read : (4*lane+j*v)/4 = lane+j*(v/4) := shifted_lane aligned
  have start : G.offset+lane+j*(v/4) < count := by
    have round : 4*((4*lane+j*v)/4) ≤ 4*lane+j*v := Nat.mul_div_le _ _
    have saved := count_live G (round.trans room)
    rw [read,←Nat.add_assoc] at saved
    exact saved
  unfold previous clampedRead channels
  rw [read, p, n]
  rw [Nat.add_assoc] at start ⊢
  interval_cases m <;> interval_cases j <;> cases up <;>
    simp [Expr.scalar, env, regs, jointIndex, State.word, clampedLast, linear, ← Nat.add_assoc,
      view_at] at start ⊢ <;> omega

end OppermannP2.HalfJoint.RefinedFamily
