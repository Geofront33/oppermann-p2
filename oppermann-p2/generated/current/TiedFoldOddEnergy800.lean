import ShiftedWitnessedFoldPaid
import SmoothReciprocalEnergy
import Batteries.Tactic.OpenPrivate

/-! Odd quotients in a large folded long axis give the same
square-reciprocal factor as the odd identity axis. -/

namespace OppermannP2.TiedFoldOddEnergy800

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open ScoreSieveCoprime (dividedAxis dividedAxis_box mem_dividedAxis quotientBase)
open ShiftedFoldPaid (reciprocalEnergy)
open ShiftedWitnessedFoldMoments (boundary divisors divisor_limits)
open ShiftedTailTransport (witnessedTailColsAt)
open private witnessed_long_read from ShiftedWitnessedFoldMoments
open scoped Classical

noncomputable section

/-- The long quotient norm is at most .501 times the full-integer norm
once the quotient base exceeds 1000. -/
theorem odd_quotient_norm {T : Finset ℕ} {M e : ℕ} (ep : 0 < e)
    (large : 1000 ≤ quotientBase M e)
    (box : T ⊆ Ico M (2*M)) (odd : ∀ c ∈ T, Odd c) :
    sqrt (reciprocalEnergy (dividedAxis T e)) ≤ 0.501*sqrt (1/quotientBase M e) := by
  let Q : ℝ := quotientBase M e
  have hQ : 1000 ≤ Q := by dsimp [Q]; exact_mod_cast large
  have qp : 0 < Q := (by norm_num : (0:ℝ)<1000).trans_le hQ
  have support (c : ℕ) (hc : c∈dividedAxis T e) :
      Q ≤ (c:ℝ) ∧ (c:ℝ) < 2*Q ∧ Odd c := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp (dividedAxis_box ep box hc)
    exact ⟨by dsimp [Q]; exact_mod_cast lo,by dsimp [Q]; exact_mod_cast hi,
      (Nat.odd_mul.mp (odd _ ((mem_dividedAxis ep).mp hc))).2⟩
  have sumBound := SmoothReciprocalEnergy.energy_le_one_add qp support
  change 4*Q*reciprocalEnergy (dividedAxis T e) ≤ 1+4/Q at sumBound
  have four : 4/Q ≤ 0.004 := (div_le_iff₀ qp).mpr (by linarith only [hQ])
  have ent : reciprocalEnergy (dividedAxis T e) ≤ 0.501^2*(1/Q) := by
    rw [mul_one_div]
    apply (le_div_iff₀ qp).mpr
    nlinarith only [sumBound,four]
  calc
    sqrt (reciprocalEnergy (dividedAxis T e)) ≤ sqrt (0.501^2*(1/Q)) := sqrt_le_sqrt ent
    _ = 0.501*sqrt (1/Q) := by rw [sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : 0≤(0.501:ℝ))]

/-- Since a live fold has (e\le 2N), a gap of eleven dyadic bins
provides the large long quotient base. -/
theorem large_quotient_base {i j e : ℕ} (ep : 0 < e) (eBound : e ≤ 2*2^j)
    (gap : j+11 ≤ i) : 1000 ≤ quotientBase (2^i) e := by
  have power : (2:ℕ)^(j+11) ≤ 2^i :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) gap
  rw [pow_add] at power
  norm_num at power
  have ratio : (1000:ℝ) ≤ ((2^i:ℕ):ℝ)/e := by
    have eR : (e:ℝ) ≤ 2*((2^j:ℕ):ℝ) := by exact_mod_cast eBound
    have pR : ((2^j:ℕ):ℝ)*2048 ≤ ((2^i:ℕ):ℝ) := by exact_mod_cast power
    have p0 : (0:ℝ) ≤ ((2^j:ℕ):ℝ) := Nat.cast_nonneg _
    apply (le_div_iff₀ (Nat.cast_pos.mpr ep)).mpr
    linarith only [eR,pR,p0]
  have upper : (1000:ℝ) ≤ (quotientBase (2^i) e:ℝ) := ratio.trans (Nat.le_ceil _)
  exact_mod_cast upper

/-- Oddness and the live short quotient are inherited by any actual
filtered subfamily of witnessed long columns. -/
theorem witnessed_norm {n e : ℕ} {terminal : ℕ → ℤ} {k : Cell} {includeEmpty : Bool}
    {T : Finset ℕ} (large : 3 ≤ cutoff n) (he : e∈divisors n terminal k includeEmpty)
    (gap : k.2+11 ≤ k.1)
    (witnessed : T ⊆ witnessedTailColsAt n boundary terminal k includeEmpty) :
    sqrt (reciprocalEnergy (dividedAxis T e)) ≤ 0.501*sqrt (1/quotientBase (2^k.1) e) := by
  have ep := (by decide : 0<4001).trans_le (ShiftedWitnessedFoldMoments.divisor_wheel he).1
  exact odd_quotient_norm ep (large_quotient_base ep (divisor_limits large he).2 gap)
    (fun _ hc => (witnessed_long_read large (witnessed hc)).1)
    (fun _ hc => (witnessed_long_read large (witnessed hc)).2)

#print axioms odd_quotient_norm
#print axioms large_quotient_base
#print axioms witnessed_norm

end
end OppermannP2.TiedFoldOddEnergy800
