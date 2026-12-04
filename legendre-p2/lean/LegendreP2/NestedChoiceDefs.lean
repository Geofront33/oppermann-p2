module

public import LegendreP2.CompletePrimes

@[expose] public section

namespace LegendreP2.NestedSupportCount
open Finset CompletePrimes

def next (b : Bool) (j : ℕ) := if j%2=0 then b else !b

/-- If at least one prime is selected, the last selected prime is tested
exactly when the next position is untested. -/
def room (b : Bool) (s q j : ℕ) :=
  s+j*q+(if j=0 ∨ next b j=true then 0 else q) < 433

instance (b : Bool) (s q j : ℕ) : Decidable (room b s q j) := by unfold room; infer_instance

/-- Count choices of actual subsets, one for each score block, from high
score to low score, retaining the admissible block boundary at each step. -/
def choices : ℕ → Bool → ℕ → ℕ
  | 0,_,_ => 1
  | q+1,b,s => ∑ T ∈ (bucket (q+1)).powerset,
      if room b s (q+1) T.card then choices q (next b T.card) (s+T.card*(q+1)) else 0

end LegendreP2.NestedSupportCount
