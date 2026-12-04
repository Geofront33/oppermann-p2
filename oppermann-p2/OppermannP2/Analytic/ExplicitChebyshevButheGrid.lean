import LegendreP2.ProofNumeral
import Mathlib.Tactic

namespace OppermannP2.ExplicitChebyshevButhe

/-- Precision of the certified fractional binary logarithm grid. -/
abbrev gridPrecision : ℕ := 4096

private abbrev mantissaBits : ℕ := 24
private abbrev recordBits : ℕ := 26

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000

open Lean Elab Term in
elab "butheGridBits%" : term => do
  let mut packed := 0
  for j in [0:gridPrecision + 1] do
    let exponent := (j.toUInt64.toFloat / gridPrecision.toUInt64.toFloat)
    let value := ((2 : Float) ^ exponent * (2 ^ mantissaBits : ℕ).toUInt64.toFloat).ceil
    packed := packed ||| (value.toUInt64.toNat <<< (recordBits * j))
  return LegendreP2.ProofNumeral.encode packed 4096

private def gridPacked : ℕ := butheGridBits%

/-- The proposed integer ceiling of (2^{24+j/4096}). -/
def gridAt (j : ℕ) : ℕ := (gridPacked >>> (recordBits * j)) % 2 ^ recordBits

private abbrev Grid (j : ℕ) : Prop :=
  (gridAt j - 1) ^ gridPrecision < 2 ^ (mantissaBits * gridPrecision + j) ∧
  2 ^ (mantissaBits * gridPrecision + j) ≤ gridAt j ^ gridPrecision

private def gridReplay : ℕ → Bool
  | 0 => decide (Grid 0)
  | j + 1 => decide (Grid (j + 1)) && gridReplay j

private theorem gridOfReplay {j top : ℕ} (hj : j ≤ top) (h : gridReplay top = true) :
    Grid j := by
  induction top with
  | zero =>
    have : j = 0 := by omega
    subst j
    exact of_decide_eq_true h
  | succ top ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    by_cases reaches : j = top + 1
    · subst j
      exact of_decide_eq_true head
    · exact ih (by omega) tail

/-- The floating-point candidate is checked by exact natural exponent comparisons. -/
private theorem gridChecked : gridReplay gridPrecision = true := by decide +kernel

/-- Normalize with a power of two so comparison against one fixed grid suffices. -/
def normalized (p e : ℕ) : ℕ := p * 2 ^ (mantissaBits - e)

/-- The cheap integer grid comparison is a certificate for the large dyadic powers. -/
theorem powers_of_grid {p e j : ℕ} (he : e ≤ mantissaBits) (hj : j < gridPrecision)
    (hl : gridAt j ≤ normalized p e) (hu : normalized p e < gridAt (j + 1)) :
    2 ^ (e * gridPrecision + j) ≤ p ^ gridPrecision ∧
    p ^ gridPrecision < 2 ^ (e * gridPrecision + j + 1) := by
  have lo := (gridOfReplay hj.le gridChecked).2.trans (Nat.pow_le_pow_left hl _)
  have hi := (Nat.pow_le_pow_left (show normalized p e ≤ gridAt (j + 1) - 1 by omega)
    gridPrecision).trans_lt (gridOfReplay (Nat.succ_le_of_lt hj) gridChecked).1
  have pad (i : ℕ) :
      mantissaBits * gridPrecision + i = (e * gridPrecision + i) +
        (mantissaBits - e) * gridPrecision := by
    calc
      _ = (e + (mantissaBits - e)) * gridPrecision + i :=
        congrArg (fun t => t * gridPrecision + i) (Nat.add_sub_of_le he).symm
      _ = _ := by rw [Nat.add_mul]; omega
  have expand : normalized p e ^ gridPrecision =
      p ^ gridPrecision * 2 ^ ((mantissaBits - e) * gridPrecision) := by
    rw [normalized, Nat.mul_pow, ← Nat.pow_mul]
  rw [pad j, Nat.pow_add, expand] at lo
  rw [pad (j + 1), Nat.pow_add, expand, ← Nat.add_assoc] at hi
  exact ⟨Nat.le_of_mul_le_mul_right lo (by positivity), Nat.lt_of_mul_lt_mul_right hi⟩

/-- Binary search for a proposed bin, checked by `powers_of_grid` before use. -/
def proposeGridBin (u : ℕ) : ℕ := Id.run do
  let mut lo := 0
  let mut hi := gridPrecision
  for _ in [0:13] do
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if gridAt mid ≤ u then lo := mid else hi := mid
  return lo

end OppermannP2.ExplicitChebyshevButhe
