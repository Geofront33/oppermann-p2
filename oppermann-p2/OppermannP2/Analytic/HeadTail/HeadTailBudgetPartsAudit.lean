import OppermannP2.Analytic.HeadTail.HeadTailIdentityMomentAudit

/-! The scalar certificate is additive in the physical support lanes. -/

namespace OppermannP2.HeadTailBudgetParts

open Real HeadTailIdentityMoment
open HeadTailLowScalar (scalarPrice diagonalMultiplier positiveMultiplier
  inverseMultiplier diagonalRoot diagonalWidth foldedWidth positiveFoldTail inverseFoldTail)
open PrefixCrossedMomentsAudit (dyad)
open HeadTailWindowMoment (windowMoment)
open private tailFee foldFee headFee lambda diagonalCoeff positiveCoeff inverseCoeff headPositiveCoeff
  headInverseCoeff diagonalRate tailPositiveRate tailInverseRate headPositiveRate headInverseRate
  longPositiveRate longInverseRate tinyRate from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

def identityTail (h J : ℝ) : ℝ :=
  tailFee J*(diagonalBudget h+positiveBudget h+inverseBudget h)

def foldedTail (h J : ℝ) : ℝ :=
  foldFee J*((3.464102*0.032)*(3.41422*(diagonalMultiplier h*diagonalRoot h)*foldedWidth h)*dyad (-0.02705*h) +
    (3.41422*10.392306)*(positiveMultiplier h*((3*0.032)*windowMoment (1/2) 0.1041 0.0132 h 0.0005 +
      3*3.41422*positiveFoldTail h))*dyad (-0.021925*h) +
    (1.72548*41.03246)*(inverseMultiplier h*((3*0.000026)*windowMoment (1/4) 0.1041 0.016 h 0.0005 +
      2*6.2853*inverseFoldTail h))*dyad (-0.0234625*h))

def singleton (h J : ℝ) : ℝ :=
  headFee J*(diagonalBudget h + 3.41422^2*positiveMultiplier h*dyad (-0.038*h) +
    1.72548*6.2853*inverseMultiplier h*dyad (-0.0315*h)) +
  (1.162075*(3.464102*0.032))*(3.41422*(diagonalMultiplier h*diagonalRoot h)*foldedWidth h)*dyad (-0.02705*h) +
  (1.162075*10.392306*0.032*3.41422^2)*positiveMultiplier h*dyad (-0.038*h) +
  (1.162075*41.03246*0.000026*1.72548*6.2853)*inverseMultiplier h*dyad (-0.0315*h)

def whole (h : ℝ) : ℝ :=
  (2*0.896*2.829*3.41422)*diagonalMultiplier h*dyad (-0.02705*h) +
    (2*0.896*3.41422)*positiveMultiplier h*dyad (-0.15205*h) +
    (2*0.896*1.72548)*inverseMultiplier h*dyad (-0.192625*h)

def tiny (h : ℝ) : ℝ :=
  (16*((h+1)^2*(h*log 2))/lambda^2)*dyad (-0.4877*h)

theorem scalar_eq_parts (h J : ℝ) : scalarPrice h J =
    identityTail h J+foldedTail h J+singleton h J+whole h+tiny h := by
  unfold scalarPrice HeadTailLowScalar.lowScalar identityTail foldedTail singleton whole tiny
    diagonalBudget positiveBudget inverseBudget
    diagonalCoeff positiveCoeff inverseCoeff headPositiveCoeff headInverseCoeff
  simp only [diagonalRate,tailPositiveRate,tailInverseRate,headPositiveRate,headInverseRate,
    longPositiveRate,longInverseRate,tinyRate,HeadTailLowScalar.dyad,dyad]
  ring

end
end OppermannP2.HeadTailBudgetParts
