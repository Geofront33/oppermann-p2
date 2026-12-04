import OppermannP2.Analytic.BrunLagPrime

/-! Rational certificates for replacing the original dyadic prime-axis factors. -/

namespace OppermannP2.BrunLag

open Finset
open scoped BigOperators

private def smallPositive : Vector ℕ 42 :=
  #v[0,0,0,0,0,0,0,0,2,2,3,3,3,4,4,4,5,5,6,6,7,7,7,8,8,9,9,10,10,10,10,10,10,10,13,13,14,14,15,15,16,16]

private def smallNegative : Vector ℕ 42 :=
  #v[0,0,0,0,0,0,0,0,0,0,0,0,3,3,3,3,4,4,4,4,5,5,6,6,6,6,7,7,8,8,9,9,9,9,10,10,10,10,10,10,10,10]

private def supportPower (small : Vector ℕ 42) (b : ℕ) : ℕ :=
  if h : b < 42 then small[b] else b/2 - b.log2 - 1

def positiveSupportPower : ℕ → ℕ := supportPower smallPositive

def negativeSupportPower : ℕ → ℕ := supportPower smallNegative

def alpha (d : ℕ) : ℚ :=
  if h : d < 11 then min (100/(69*(d:ℚ))) (1000/(denominatorMilli[d]:ℕ))
    else 100/(69*(d:ℚ))

def positiveFactor (b : ℕ) : ℚ :=
  let d := positiveSupportPower b
  if d = 0 then 2/15 else (4/15)*alpha d + (385/1000)/(2^(b-2*d))

def negativeFactor (b : ℕ) : ℚ :=
  let d := negativeSupportPower b
  if d = 0 then 2/3 else (4/3)*alpha d + 2/(2^(b/2-d))

def originalPositive (b : ℕ) : ℚ := min (4/15) ((385/1000) * min 1 (200/(69*(b:ℚ))))

def originalNegativeLower (b : ℕ) : ℚ :=
  min (4/3) (1/(2^((b+7)/8)) + 1600/(207*(b:ℚ)))

private def comparisonAt (b : ℕ) : Prop :=
  2 * positiveSupportPower b ≤ b ∧
  2 * negativeSupportPower b ≤ b ∧
  positiveFactor b ≤ originalPositive b ∧
  negativeFactor b ≤ originalNegativeLower b

private instance (b : ℕ) : Decidable (comparisonAt b) := by
  unfold comparisonAt
  infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem finite_comparison : ∀ j : Fin 4096, comparisonAt (j.val+1) := by
  decide +kernel


theorem comparison_at {b : ℕ} (hb : 1 ≤ b) (hmax : b ≤ 4096) :
    2 * positiveSupportPower b ≤ b ∧ 2 * negativeSupportPower b ≤ b ∧
      positiveFactor b ≤ originalPositive b ∧ negativeFactor b ≤ originalNegativeLower b := by
  have h := finite_comparison ⟨b-1, by omega⟩
  simpa only [comparisonAt, Nat.sub_add_cancel hb] using h

end OppermannP2.BrunLag
