import OppermannP2.Analytic.HighD9NoPsiLower
import OppermannP2.Analytic.HighD9RefundVerified
import OppermannP2.Analytic.TailA10NoPsiPrefix3225
import OppermannP2.Analytic.TailA10NoPsiPrefix4512
import OppermannP2.Analytic.TailA10NoPsiPrefix5498

/-! The checked overlap of the adjacent pilot heights and the integrated A8 rows. -/

namespace OppermannP2

set_option exponentiation.threshold 24000

theorem high_pilot_through_10_pow_978 {n : ℕ} (lower : Nat.sqrt (2^3591) ≤ n)
    (upper : n ≤ 10^978) : HoldsAt n := by
  by_cases large : 4952*10^537 ≤ n
  · exact TailA8Repriced.NoFinitePsi.holdsAt_through_10_pow_978 large upper
  have overlap : 4952*10^537 ≤ Nat.sqrt (2^3593) := by decide +kernel
  by_cases later : Nat.sqrt (2^3592) ≤ n
  · exact HighD9NoPsi.verified_integer later ((lt_of_not_ge large).trans_le overlap)
  exact HighD9NoPsi.lower_verified ((binary_height_start_iff n 3591).mpr lower)
    (lt_of_not_ge (fun start => later ((binary_height_start_iff n 3592).mp start)))

theorem high_pilot_through_10_pow_697 {n : ℕ} (lower : Nat.sqrt (2^3591) ≤ n)
    (upper : n ≤ 10^697) : HoldsAt n :=
  high_pilot_through_10_pow_978 lower (upper.trans (by decide +kernel))

theorem high_pilot_through_10_pow_599 {n : ℕ} (lower : Nat.sqrt (2^3591) ≤ n)
    (upper : n ≤ 10^599) : HoldsAt n :=
  high_pilot_through_10_pow_697 lower (upper.trans (by decide +kernel))

theorem high_3589_through_10_pow_978 {n : ℕ} (lower : Nat.sqrt (2^3589) ≤ n)
    (upper : n ≤ 10^978) : HoldsAt n := by
  by_cases higher : Nat.sqrt (2^3591) ≤ n
  · exact high_pilot_through_10_pow_978 higher upper
  obtain ⟨first, last⟩ := (binary_height_iff n 3589 3591).mpr ⟨lower, lt_of_not_ge higher⟩
  by_cases middle : 2^3590 ≤ (n+1)^2-1
  · exact HighD9NoPsi.refund_verified3590 middle last
  exact HighD9NoPsi.refund_verified3589 first (lt_of_not_ge middle)

theorem high_3589_through_10_pow_697 {n : ℕ} (lower : Nat.sqrt (2^3589) ≤ n)
    (upper : n ≤ 10^697) : HoldsAt n :=
  high_3589_through_10_pow_978 lower (upper.trans (by decide +kernel))

theorem high_3589_through_10_pow_1369 {n : ℕ} (lower : Nat.sqrt (2^3589) ≤ n)
    (upper : n ≤ 10^1369) : HoldsAt n := by
  by_cases a8 : 4952*10^537 ≤ n
  · exact TailA8Repriced.NoFinitePsi.holdsAt_through_10_pow_1369 a8 upper
  exact high_3589_through_10_pow_978 lower ((lt_of_not_ge a8).le.trans (by decide +kernel))

theorem high_3589_through_10_pow_1668 {n : ℕ} (lower : Nat.sqrt (2^3589) ≤ n)
    (upper : n ≤ 10^1668) : HoldsAt n := by
  by_cases a8 : 4952*10^537 ≤ n
  · exact TailA8Repriced.NoFinitePsi.holdsAt_through_10_pow_1668 a8 upper
  exact high_3589_through_10_pow_978 lower ((lt_of_not_ge a8).le.trans (by decide +kernel))

#print axioms high_3589_through_10_pow_978
#print axioms high_3589_through_10_pow_1369
#print axioms high_3589_through_10_pow_1668

end OppermannP2
