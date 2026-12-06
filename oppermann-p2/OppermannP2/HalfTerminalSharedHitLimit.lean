import OppermannP2.HalfTerminalQuadraticFee

namespace OppermannP2.HalfTerminalQuadratic.Shared

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint

/-- A fixed cutoff of 8192 gives at most 37 hits from every new group
through the last finite score, regardless of the row or the group width. -/
theorem hits_le {n A lo hi m : ℕ} {B : Finset ℕ}
    (band : InFiniteScore lo hi n) (scope : hi ≤ 31296)
    (side : A = n^2 ∨ A = n*(n+1)) (member : m ∈ SieveMass.halfInterval n A)
    (primes : ∀ p ∈ B, p.Prime) (cut : ∀ p ∈ B, 8192 ≤ p) : (Joint.hits B m).card ≤ 37 := by
  have scores (p : ℕ) (hp : p ∈ B) : 2^1664 ≤ p^128 := by
    have h := Nat.pow_le_pow_left (cut p hp) 128
    rw [show 8192 = 2^13 by decide, ← pow_mul, show 13*128=1664 by decide] at h
    exact h
  have bound := hit_limit (cap:=31296) band scope side member (by decide : 0 < 1664) primes scores
  exact bound

end OppermannP2.HalfTerminalQuadratic.Shared
