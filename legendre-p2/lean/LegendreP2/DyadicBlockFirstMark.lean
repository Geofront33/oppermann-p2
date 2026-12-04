module

public import LegendreP2.DyadicBlockMarkRange

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve DoubleMark
open FiniteSieve.SimdWords (digit)

def sharpFee (Y lo hi : ℕ) (w : Pair) :=
  ∑v∈Ioc lo hi,markFee Y v (digit (lane w true) v)

theorem sharp_range (theta : DyadicPrimeMass.Theta4) {n z Y lo hi K : ℕ} {w : Pair}
    (hn : 0<n) (cut : 26≤69*lo/400) (ord : lo≤hi) (upper : hi≤Y) (live : hi<K)
    (state : TrueWord n (prefixPrimes z) K w) :
    (S:ℝ)*markRange n z Y lo hi ≤ (sharpFee Y lo hi w:ℝ)*(n*V (prefixPrimes z)) := by
  rw [markRange_quarters _ _ _ _ ord,sharpFee,Nat.cast_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro v hv
  obtain ⟨a,b⟩:=mem_Ioc.mp hv
  exact quarter_mark theta hn (by omega) (b.trans upper) (b.trans_lt live) state

noncomputable def firstMarkNum : ℕ := sharpFee 1027 212 1027 FirstD.output

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem first_mark_numeric : firstMarkNum=9610196460413 := by decide +kernel

theorem first_mark (theta : DyadicPrimeMass.Theta4) {C : ℝ} (dusart : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 0<n) (lo : 2096≤score (n^2+2*n)) (hi : score (n^2+2*n)<2097) :
    (S:ℝ)*(∑m∈Dyadic.survivors n 2096, WindowMass.weight n m*WeightedCertificate.debit 1027 m) ≤
      (firstMarkNum:ℝ)*1027*firstScale n := by
  have raw := actual_markRange n 2096 1027 (by decide)
  rw [show Dyadic.Z 2096=212 by decide] at raw
  have state := first_state dusart hn lo hi
  have full := sharp_range (lo:=212) (hi:=1027) (Y:=1027) theta hn (by decide) (by decide)
    le_rfl (by decide) state
  have q:=mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg S)
  have u:=mul_le_mul_of_nonneg_right full (by norm_num : (0:ℝ)≤1027)
  dsimp only [firstMarkNum,firstScale]
  push_cast at q
  linarith only [q,u]

/-- Any alternative candidate is used on precisely its own full-bit range.
Clipping at both the true cutoff and the last marked score is built in. -/
theorem whole_candidate (theta : DyadicPrimeMass.Theta4) {n z Y i K fee : ℕ} {w : Pair}
    (hn : 0<n) (cut : 26≤69*z/400) (lo : max z (4*i)≤min Y (4*i+4)) (live : Y<K)
    (state : TrueWord n (prefixPrimes z) K w)
    (alternative : (S:ℝ)*markRange n z Y (max z (4*i)) (min Y (4*i+4)) ≤ (fee:ℝ)*(n*V (prefixPrimes z))) :
    (S:ℝ)*markRange n z Y (max z (4*i)) (min Y (4*i+4)) ≤
      (min fee (sharpFee Y (max z (4*i)) (min Y (4*i+4)) w):ℕ)*(n*V (prefixPrimes z)) := by
  apply markRange_min (mul_nonneg (Nat.cast_nonneg _) (V_pos (fun p hp=>(mem_prefix.mp hp).1)).le) alternative
  exact sharp_range theta hn (by have := le_max_left z (4*i); omega) lo (min_le_left ..)
    ((min_le_left ..).trans_lt live) state

end LegendreP2.DyadicBlockMachine
