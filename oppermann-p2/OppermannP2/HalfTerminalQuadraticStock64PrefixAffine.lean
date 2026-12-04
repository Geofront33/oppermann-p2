import OppermannP2.HalfTerminalQuadraticStock64Prefix

/-! For a fixed archived endpoint, the exact raw price is affine in row height. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open LegendreP2.Elementary (up)
open Rebate800RightEndpoints (Endpoint)
open Rebate800WideRows (checkHeadQuote endpointOffer endpointOffer_affine headColumn)

set_option Elab.async false

def prefixPoint (i : Fin 99) (k : ℕ) : Endpoint :=
  ((headColumn k).band (prefixIndex i k)).point

def prefixNumerator (point : Endpoint) (k Y : ℕ) : ℤ :=
  (Y:ℤ)*point.hard + point.mark + ((point.address:ℤ)-33137-k)*point.hard

theorem prefix_endpoint_numerator (i : Fin 99) {k : ℕ} (first : 1600 ≤ k) (last : k < 5633) :
    endpointOffer (rowAt i).lo (rowAt i).hi k (prefixPoint i k) =
      prefixNumerator (prefixPoint i k) k ((rowAt i).hi-400) := by
  have priced := of_decide_eq_true (prefix_quote_checked i first last)
  have readable : feeAddress (rowAt i).lo k 0 ≤ (prefixPoint i k).address := priced.2.1
  obtain ⟨_, order, upper, _, _⟩ := rowAt_bounds i
  rw [endpointOffer_affine order.le (by omega) readable]
  unfold prefixNumerator
  have pos : 33537+k ≤ (rowAt i).hi+(prefixPoint i k).address := by
    unfold feeAddress at readable
    omega
  push_cast [Nat.cast_sub pos, Nat.cast_sub (by omega : 400 ≤ (rowAt i).hi)]
  ring

theorem prefixFee_le_of_affine_order (i : Fin 99) {k l : ℕ}
    (firstK : 1600 ≤ k) (lastK : k < 5633) (firstL : 1600 ≤ l) (lastL : l < 5633)
    (order : prefixNumerator (prefixPoint i k) k ((rowAt i).hi-400) ≤
      prefixNumerator (prefixPoint i l) l ((rowAt i).hi-400)) : prefixFee i k ≤ prefixFee i l := by
  have numerator := Int.toNat_le_toNat order
  rw [←prefix_endpoint_numerator i firstK lastK, ←prefix_endpoint_numerator i firstL lastL] at numerator
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right numerator _) _)

/-- A pair of archived endpoints serves all requesting rows between two heights.
Checking the difference at both endpoints gives the sign throughout. -/
theorem prefixNumerator_order_between {a b : Endpoint} {k l first Y last : ℕ}
    (lower : first ≤ Y) (upper : Y ≤ last)
    (left : prefixNumerator a k first ≤ prefixNumerator b l first)
    (right : prefixNumerator a k last ≤ prefixNumerator b l last) :
    prefixNumerator a k Y ≤ prefixNumerator b l Y := by
  have lo : (first:ℤ) ≤ Y := by exact_mod_cast lower
  have hi : (Y:ℤ) ≤ last := by exact_mod_cast upper
  by_cases increasing : a.hard ≤ b.hard
  · have rise := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr increasing)
    unfold prefixNumerator at *
    nlinarith only [left, rise]
  · have fall := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (le_of_not_ge increasing))
    unfold prefixNumerator at *
    nlinarith only [right, fall]

#print axioms prefixFee_le_of_affine_order
#print axioms prefixNumerator_order_between

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
