import OppermannP2.Analytic.WeightedMarkedCell
import OppermannP2.Analytic.WeightedBrunSquarefreeRectangle

/-! D7 alternatives reuse the rectangle geometry and change the two lag words. -/

namespace OppermannP2.AdaptiveD9VariableMarkGeometry

open WeightedMarkedCell WeightedMarkedRectangle

private def wordWithTighterLag (tightNorm separate : Bool) (i r rho : ℕ) : Method → ℕ
  | .truncateModulus j powers =>
    WeightedBrunBudget.modeWord separate powers (squarefreePositiveWord j) (squarefreeNegativeWord j)
      (modulusWord r rho) (d7PrimeWord (tightNorm || separate) i)
  | .truncatePrime j _ powers =>
    WeightedBrunBudget.modeWord separate powers (selbergPositiveWord j) (selbergNegativeWord j)
      (d7PrimeWord (tightNorm || separate) i) (modulusWord r rho)
  | method => method.word i r rho

def wordWithLagModes (tighten tightNorm separate : Bool) (i r rho : ℕ) (method : Method) : ℕ :=
  if tighten then wordWithTighterLag tightNorm separate i r rho method else method.word i r rho

def wordWithLagNorm (tighten tightNorm : Bool) (i r rho : ℕ) (method : Method) : ℕ :=
  wordWithLagModes tighten tightNorm false i r rho method

def wordWithLag (tighten : Bool) (i r rho : ℕ) (method : Method) : ℕ :=
  wordWithLagNorm tighten false i r rho method

theorem wordWithLag_original (i r rho : ℕ) (method : Method) :
    wordWithLag false i r rho method=method.word i r rho := rfl

end OppermannP2.AdaptiveD9VariableMarkGeometry
