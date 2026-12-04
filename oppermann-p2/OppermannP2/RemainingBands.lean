import OppermannP2
import OppermannP2.Analytic.TailVerified

namespace OppermannP2

set_option maxRecDepth 8192 in
/-- Reduce the full target to the intervening integer and score bands.
The initial range and the unbounded tail are supplied by checked theorems. -/
theorem target_of_remaining_bands
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (root : ExplicitPrimeEstimates.ThetaRoot)
    (finite : ∀ n : ℕ, 2^39 < n → (n + 1) ^ 32 ≤ (2 : ℕ) ^ 7703 → HoldsAt n)
    (quadratic : ∀ n, InFiniteScore 30812 31552 n → HoldsAt n)
    (dyadic : ∀ n : ℕ, 2 ^ 1972 ≤ ((n + 1) ^ 2 - 1) ^ 4 →
      n < 4952 * 10^537 → HoldsAt n) : Target := by
  have first (n : ℕ) (hn : 2 ≤ n) (hi : (n+1)^32 ≤ (2:ℕ)^7703) : HoldsAt n := by
    by_cases small : n ≤ 2^39
    · exact InitialCertificate.through549755813888 hn (by norm_num at small ⊢; exact small)
    · exact finite n (Nat.lt_of_not_ge small) hi
  have rest (n : ℕ) (lo : 2^1972 ≤ ((n+1)^2-1)^4) : HoldsAt n := by
    by_cases large : 4952*10^537 ≤ n
    · exact TailVerified.holdsAt_of_theta theta root large
    · exact dyadic n lo (Nat.lt_of_not_ge large)
  apply target_of_completed_bands first quadratic (fun n lo _ => rest n lo)
  intro n lo
  exact rest n ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 1972 ≤ 1982)).trans lo)

/-- A contiguous Greaves certificate removes its covered rows from the
remaining finite band. Its endpoint is supplied by the certificate. -/
theorem target_of_remaining_bands_after_greaves {last : ℕ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (root : ExplicitPrimeEstimates.ThetaRoot)
    (before : ∀ n : ℕ, 2^39 < n → n < 2^55-1 → HoldsAt n)
    (greaves : ∀ n : ℕ, 2^55-1 ≤ n → n ≤ last → HoldsAt n)
    (after : ∀ n : ℕ, last < n → (n+1)^32 ≤ (2:ℕ)^7703 → HoldsAt n)
    (quadratic : ∀ n, InFiniteScore 30812 31552 n → HoldsAt n)
    (dyadic : ∀ n : ℕ, 2^1972 ≤ ((n+1)^2-1)^4 → n < 4952*10^537 → HoldsAt n) : Target := by
  apply target_of_remaining_bands theta root _ quadratic dyadic
  intro n hn height
  by_cases below : n < 2^55-1
  · exact before n hn below
  by_cases covered : n ≤ last
  · exact greaves n (le_of_not_gt below) covered
  · exact after n (lt_of_not_ge covered) height

end OppermannP2
