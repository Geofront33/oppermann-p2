module

public import LegendreP2.SimdMin
public import LegendreP2.SimdStage

@[expose] public section

namespace LegendreP2.FiniteSieve.Simd

open SimdWords

/-- Guarded operations on all 160-bit fields of a single natural number. -/
def words : Ops where
  get := digit
  biasWord K := splat K bias
  drop := SimdWords.drop
  mix := SimdWords.mix
  add := checkedAdd
  sub := checkedSub
  min := guardedMin
  mulDiv := checkedMulDiv

theorem words_correct : Correct words where
  bias_get hi := by
    change digit (splat _ bias) _=bias
    rw [digit_splat _ _ _ (by decide),if_pos hi]
  drop_get x k i := by
    change digit (SimdWords.drop x k) i=digit x (i+k)
    rw [digit_drop,Nat.add_comm]
  mix_get := SimdWords.mix_get
  add_get h _ _ := checkedAdd_get h _
  sub_get h _ _ := checkedSub_get h _
  min_get := guardedMin_get
  mulDiv_get := checkedMulDiv_get

end LegendreP2.FiniteSieve.Simd
