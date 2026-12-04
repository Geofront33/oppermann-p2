module

public import LegendreP2.Grid

@[expose] public section

namespace LegendreP2.FiniteSieve.Simd

/-- Positive offset for signed partial sums. Carry and underflow checks belong
to the operation implementations, so aborted operations certify no table. -/
def bias : ℕ := 2^56

structure Ops where
  get : ℕ → ℕ → ℕ
  biasWord : ℕ → ℕ
  drop : ℕ → ℕ → ℕ
  mix : ℕ → ℕ → ℕ → ℕ
  add : ℕ → ℕ → ℕ → Option ℕ
  sub : ℕ → ℕ → ℕ → Option ℕ
  min : ℕ → ℕ → ℕ → Option ℕ
  mulDiv : ℕ → ℕ → ℕ → Bool → Option ℕ

/-- The operations act on nonnegative integers. The first argument of a
guarded operation is its lane count. `drop x k` drops k low lanes.
`mix k a b` takes the first k lanes from a and the rest from b. -/
structure Correct (o : Ops) : Prop where
  bias_get : ∀ {K i}, i<K → o.get (o.biasWord K) i = bias
  drop_get : ∀ x k i, o.get (o.drop x k) i = o.get x (i+k)
  mix_get : ∀ k a b i, o.get (o.mix k a b) i = if i<k then o.get a i else o.get b i
  add_get : ∀ {K a b w}, o.add K a b = some w → ∀ {i}, i<K →
    o.get w i = o.get a i + o.get b i
  sub_get : ∀ {K a b w}, o.sub K a b = some w → ∀ {i}, i<K →
    o.get b i ≤ o.get a i ∧ o.get w i = o.get a i - o.get b i
  min_get : ∀ {K a b w}, o.min K a b = some w → ∀ {i}, i<K →
    o.get w i = min (o.get a i) (o.get b i)
  mulDiv_get : ∀ {K a c up w}, o.mulDiv K a c up = some w → ∀ {i}, i<K →
    o.get w i = (o.get a i * c + if up then Grid.Q-1 else 0)/Grid.Q

end LegendreP2.FiniteSieve.Simd
