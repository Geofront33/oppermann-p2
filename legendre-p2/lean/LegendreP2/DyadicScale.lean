module

public import LegendreP2.DyadicBlockSource
public import LegendreP2.DyadicPrimeMass
public import LegendreP2.JournalVolume

@[expose] public section

namespace LegendreP2.DyadicScale
open Finset BlockSieve DyadicBlockMachine

/-- Absolute Euler-product normalization for the physical dyadic cutoffs. -/
theorem density {C : ℝ} (d : Cutpoints.Dusart56 C) {z : ℕ} (hz : 100≤z) :
    (1.002:ℝ) ≤ 124*z/400*V (prefixPrimes z) :=
  JournalVolume.dyadic_normalization d hz

theorem square_root {C : ℝ} (d : Cutpoints.Dusart56 C) {n z : ℕ} (hn : 1000≤n) (hz : 100≤z) :
    Real.sqrt (n^2+2*n : ℕ) ≤ (124*(z:ℝ)/400)*((n:ℝ)*V (prefixPrimes z)) := by
  have h := density d hz
  have n0 : (1000:ℝ)≤n := by exact_mod_cast hn
  have sq : Real.sqrt (n^2+2*n : ℕ)≤(n:ℝ)+1 := by
    apply Real.sqrt_le_iff.mpr
    push_cast
    constructor <;> nlinarith only [n0]
  apply sq.trans
  linarith only [n0,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)]

/-- The scale input of the row reduction, with the original cutoff unchanged. -/
theorem row {C : ℝ} (d : Cutpoints.Dusart56 C) {n a : ℕ} (hn : 0<n) (ha : 2096≤a)
    (start : (a:ℝ)≤DoubleMark.score (n^2+2*n)) :
    Real.sqrt (n^2+2*n : ℕ) ≤ (124*(Dyadic.Z a:ℝ)/400)*
      ((n:ℝ)*V (DyadicMass.primesBelow (Dyadic.cutoff a))) := by
  have big : 1000≤n := by
    by_contra! nh
    have small : n^2+2*n≤2^20 := by nlinarith only [nh,sq_nonneg (n:ℤ),Nat.mul_le_mul nh.le nh.le]
    have pos : 0<((n^2+2*n:ℕ):ℝ) := by positivity
    have ub : Real.logb 2 ((n^2+2*n:ℕ):ℝ)≤20 := (Real.logb_le_iff_le_rpow (by norm_num) pos).mpr (by
      rw [show (20:ℝ)=(20:ℕ) by norm_num,Real.rpow_natCast];exact_mod_cast small)
    change (a:ℝ)≤4*Real.logb 2 ((n^2+2*n:ℕ):ℝ) at start
    have a0 : (2096:ℝ)≤a := by exact_mod_cast ha
    linarith
  rw [Dyadic.cutoff,←cutoff_prefix]
  apply square_root d big
  unfold Dyadic.Z;omega

end LegendreP2.DyadicScale
