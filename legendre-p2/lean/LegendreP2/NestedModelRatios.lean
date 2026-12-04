module

public import LegendreP2.NestedModelTable

@[expose] public section

namespace LegendreP2.NestedModelRatios
open CompletePrimes NestedSupportCount NestedElementary NestedModelTransfer NestedBucketCounts

/-- The two directed bounds on the signed masses, before division by the product V. -/
theorem signed_bounds :
    46270609000917731081612705 ≤ (Q:ℝ)*(weighted 87 false false 0-weighted 87 false true 0) ∧
    (Q:ℝ)*(weighted 87 true false 0-weighted 87 true true 0) ≤ 46399539772532306438588157 := by
  have aa : (10075705715818097069106844449:ℝ) ≤ Q*weighted 87 false false 0 :=
    (finalNestedModel% false false 0 (by decide)).1
  have ab : (Q:ℝ)*weighted 87 false true 0 ≤ 10029435106817179338025231744 :=
    (finalNestedModel% false true 0 (by decide)).2
  have ba : (Q:ℝ)*weighted 87 true false 0 ≤ 10075765669784581678416643662 :=
    (finalNestedModel% true false 0 (by decide)).2
  have bb : (10029366130012049371978055505:ℝ) ≤ Q*weighted 87 true true 0 :=
    (finalNestedModel% true true 0 (by decide)).1
  rw [mul_sub,mul_sub]
  constructor <;> linarith only [aa,ab,ba,bb]

private theorem normalized {Q V a b c d : ℝ} (hp : 0<Q)
    (h : 46334460386902240876890637 ≤ Q*V ∧ Q*V ≤ 46334460386902240877108459)
    (bds : 46270609000917731081612705 ≤ Q*(a-b) ∧ Q*(c-d) ≤ 46399539772532306438588157) :
    (1-0.001379)*V < a-b ∧ c-d < (1+0.001405)*V := by
  constructor
  · apply lt_of_mul_lt_mul_left (a:=Q) _ hp.le
    rw [mul_left_comm Q (1-0.001379)]
    linarith only [bds.1,h.2]
  · apply lt_of_mul_lt_mul_left (a:=Q) _ hp.le
    rw [mul_left_comm Q (1+0.001405)]
    linarith only [bds.2,h.1]

/-- The two numerical small-sieve inequalities in `verify_nested.py`, against the true Euler product. -/
theorem ratios :
    (1-0.001379)*BlockSieve.V (primeSet smallLimit) < weighted 87 false false 0-weighted 87 false true 0 ∧
    weighted 87 true false 0-weighted 87 true true 0 < (1+0.001405)*BlockSieve.V (primeSet smallLimit) := by
  exact normalized (by norm_num [NestedSmallProduct.scale] : (0:ℝ)<Q)
    NestedSmallProduct.enclosure signed_bounds

end LegendreP2.NestedModelRatios
