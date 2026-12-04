import OppermannP2.HalfJointFirstClampedRefinedTables

namespace OppermannP2.HalfJoint.FirstClamped.Refined

open Finset LegendreP2 FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (State amount view count bias intercept env regs
  previous jointIndex residual constant Expr oldPrice scalarTerm)
open LegendreP2.Joint.Direct25 (Channels term fallback)
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit checkedMulDiv)

set_option maxRecDepth 10000
set_option maxHeartbeats 900000
set_option Elab.async false

def channels (state : State) : Channels :=
  fun m s up => view (state.word m up) (3182+s/4)

theorem affine_amount (m lane : ℕ) :
    clampedAmount masterY (-672) m (4*lane) = amount m (3182+lane) := by
  unfold clampedAmount amount intercept masterY Joint.Packed.Y Joint.Packed.rebate
  push_cast
  ring

theorem shifted_lane {lane v j : ℕ} (aligned : 4 ∣ v) :
    (4*lane+j*v)/4 = lane+j*(v/4) := by
  obtain ⟨v,rfl⟩ := aligned
  rw [Nat.mul_div_cancel_left _ (by decide), ← Nat.mul_assoc, Nat.mul_comm j 4,
    Nat.mul_assoc, ← Nat.mul_add, Nat.mul_div_cancel_left _ (by decide)]

theorem scalar_term_eq (g : Group) (i : ℕ) (z : ℤ) :
    scalarTerm (g.low i) (g.high i) z = addterm Grid.Q g z i := by
  unfold scalarTerm addterm
  split <;> rfl

private theorem view_at {w : ℕ} {x : ℕ} : (digit w x:ℤ)-bias = view w x := rfl

theorem previous_eq {base after : Pair} {before : Table} {state : State} {c₁ c₂ lane v m j : ℕ}
    (up : Bool) (hm : m ≤ 1) (hj : j ≤ 2) (aligned : 4 ∣ v)
    (room : 4*lane+j*v ≤ top)
    (p : before.pos (4*lane+j*v) = digit state.hard.a (3182+lane+j*(v/4)))
    (n : before.neg (4*lane+j*v) = -(digit state.hard.b (3182+lane+j*(v/4)) : ℤ)) :
    (previous m up j v).scalar (env base state after c₁ c₂) count (3182+lane) =
      clampedRead (-672) before (channels state) (m+j) (4*lane+j*v) up := by
  have read : (4*lane+j*v)/4 = lane+j*(v/4) := shifted_lane aligned
  have start : 3182+lane+j*(v/4) < count := by
    have maxLane : (4*lane+j*v)/4 ≤ 3377 := by unfold top at room; omega
    unfold count
    omega
  unfold previous clampedRead channels
  rw [read, p, n]
  rw [Nat.add_assoc] at start ⊢
  interval_cases m <;> interval_cases j <;> cases up <;>
    simp [Expr.scalar, env, regs, jointIndex, State.word, clampedLast, linear, ← Nat.add_assoc,
      view_at] at start ⊢ <;> omega

end OppermannP2.HalfJoint.FirstClamped.Refined
