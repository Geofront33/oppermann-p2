module

public import LegendreP2.DyadicBlockBase

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve DoubleMark

/-- Single marks on a quarter-bit range, in units of the normalized weight.
A marked prime stays in the cofactor when it divides the integer twice. -/
noncomputable def markRange (n z Y lo hi : ℕ) : ℝ :=
  ∑p∈prefixPrimes hi \ prefixPrimes lo,
    (max 0 ((Y:ℝ)-score p)/(Y:ℝ))*raw n p (prefixPrimes z)

theorem markRange_min {n z Y lo hi u v : ℕ} {scale : ℝ} (pos : 0≤scale)
    (a : (S:ℝ)*markRange n z Y lo hi ≤ (u:ℝ)*scale)
    (b : (S:ℝ)*markRange n z Y lo hi ≤ (v:ℝ)*scale) :
    (S:ℝ)*markRange n z Y lo hi ≤ (min u v:ℕ)*scale := by
  rw [Nat.cast_min,min_mul_of_nonneg _ _ pos]
  exact le_min a b

end LegendreP2.DyadicBlockMachine
