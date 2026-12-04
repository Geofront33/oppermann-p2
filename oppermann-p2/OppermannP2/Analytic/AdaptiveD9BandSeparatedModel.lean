import OppermannP2.Analytic.AdaptiveD9BandMarkerWideRange
import OppermannP2.Analytic.D9MarkedLagWords

/-! The separate D7 modes use the same convex norm with the tighter lag
and prime-axis words, followed by one directed scaling. -/

namespace OppermannP2.BrunBudget

open Real
open WeightedMarkedCell (Method)
open WeightedMarkedRectangle (modulusWord d7PrimeWord squarefreePositiveWord squarefreeNegativeWord
  selbergPositiveWord selbergNegativeWord)
open AdaptiveD9RepricedCells (withPower methodPowers)
open AdaptiveD9VariableMarkGeometry (wordWithLagModes)
open private wordWithTighterLag from OppermannP2.Analytic.D9MarkedLagWords
open private modelD7At modelD7_convex from OppermannP2.Analytic.AdaptiveD9BandAnalyticModel

set_option Elab.async false
set_option maxHeartbeats 200000

noncomputable section

def separatedCellModel (power : ℤ→ℕ) (anchor i r density : ℕ) (h : ℝ) : Method→ℝ
  | .truncateModulus j _ => modelD7At r i j anchor (power (((j:ℤ)-r)*32))
      (squarefreePositiveWord j) (squarefreeNegativeWord j) (modulusWord r density) (d7PrimeWord true i) h * (973/1000)
  | .truncatePrime j _ _ => modelD7At i r j anchor (power (((j:ℤ)-i)*32))
      (selbergPositiveWord j) (selbergNegativeWord j) (d7PrimeWord true i) (modulusWord r density) h * (973/1000)
  | shape => markedCellModel power anchor i r density h shape

def separatedCellSlack (power : ℤ→ℕ) (i r density : ℕ) : Method→ℝ
  | .truncateModulus j _ => weightedD7Slack (power (((j:ℤ)-r)*32))
      (squarefreePositiveWord j) (squarefreeNegativeWord j) (modulusWord r density) (d7PrimeWord true i) 1 1 1 * (973/1000)+1
  | .truncatePrime j _ _ => weightedD7Slack (power (((j:ℤ)-i)*32))
      (selbergPositiveWord j) (selbergNegativeWord j) (d7PrimeWord true i) (modulusWord r density) 1 1 1 * (973/1000)+1
  | shape => markedCellSlack power i r density shape

theorem separatedCell_between (power : ℤ→ℕ)
    (tight : ∀ m, WordEnvelope (power m) ((unit:ℝ)*binaryPower ((m:ℝ)/32)) 1)
    (anchor h i r density : ℕ) (shape : Method)
    (direct : ∀ l q, shape=.direct l q → density=0 ∨
      WeightedMarkedD5.exponentNumerator (anchor+h) i r ≤ -8) :
    let model := separatedCellModel power anchor i r density h shape
    let word := wordWithLagModes true true true i r density (withPower power (anchor+h) i r shape)
    model ≤ (word:ℝ) ∧ (word:ℝ) ≤ model+separatedCellSlack power i r density shape := by
  have usual (shape : Method) (direct : ∀ l q, shape=.direct l q → density=0 ∨
      WeightedMarkedD5.exponentNumerator (anchor+h) i r ≤ -8) :=
    And.intro (markedCell_lower_wide power tight anchor h i r density shape direct)
      (markedCell_upper power tight anchor h i r density shape)
  cases shape with
  | early => simpa only [wordWithLagModes,ite_true,withPower,wordWithTighterLag,separatedCellModel,separatedCellSlack] using usual .early direct
  | direct l q => simpa only [wordWithLagModes,ite_true,withPower,wordWithTighterLag,separatedCellModel,separatedCellSlack] using usual (.direct l q) direct
  | completeModulus w => simpa only [wordWithLagModes,ite_true,withPower,wordWithTighterLag,separatedCellModel,separatedCellSlack] using usual (.completeModulus w) direct
  | completePrime w => simpa only [wordWithLagModes,ite_true,withPower,wordWithTighterLag,separatedCellModel,separatedCellSlack] using usual (.completePrime w) direct
  | truncateModulus j w =>
    obtain ⟨d,p,n⟩ := rectanglePowers_envelope power tight r i j anchor h
    have length : (methodPowers power r i j (anchor+h)).lengthRatio = power (((j:ℤ)-r)*32) := rfl
    have priced := (weightedD7_envelope d p n (squarefreePositiveWord j) (squarefreeNegativeWord j)
      (modulusWord r density) (d7PrimeWord true i)).scaled 973 1000 (by decide)
    simpa only [wordWithLagModes,ite_true,withPower,wordWithTighterLag,WeightedBrunBudget.modeWord,
      WeightedBrunBudget.word_shifted,Bool.true_or,separatedCellModel,separatedCellSlack,modelD7At,
      length,Nat.cast_ofNat] using
      And.intro priced.below priced.above
  | truncatePrime j lag w =>
    obtain ⟨d,p,n⟩ := rectanglePowers_envelope power tight i r j anchor h
    have length : (methodPowers power i r j (anchor+h)).lengthRatio = power (((j:ℤ)-i)*32) := rfl
    have priced := (weightedD7_envelope d p n (selbergPositiveWord j) (selbergNegativeWord j)
      (d7PrimeWord true i) (modulusWord r density)).scaled 973 1000 (by decide)
    simpa only [wordWithLagModes,ite_true,withPower,wordWithTighterLag,WeightedBrunBudget.modeWord,
      WeightedBrunBudget.word_shifted,Bool.true_or,separatedCellModel,separatedCellSlack,modelD7At,
      length,Nat.cast_ofNat] using
      And.intro priced.below priced.above

theorem separatedCell_weighted_convex (power : ℤ→ℕ) (anchor i r density : ℕ) (shape : Method) {A B : ℝ}
    (ap : 0 ≤ A) (bp : 0 ≤ B) (room : 2*B ≤ (3*log 2/32)*A) :
    ConvexOn ℝ (Set.Ici 0) (fun h => (A+B*h)*separatedCellModel power anchor i r density h shape) := by
  cases shape with
  | early => exact markedCell_weighted_convex power anchor i r density .early ap bp room
  | direct l q => exact markedCell_weighted_convex power anchor i r density (.direct l q) ap bp room
  | completeModulus w => exact markedCell_weighted_convex power anchor i r density (.completeModulus w) ap bp room
  | completePrime w => exact markedCell_weighted_convex power anchor i r density (.completePrime w) ap bp room
  | truncateModulus j w =>
    have shape := modelD7_convex r i j anchor (power (((j:ℤ)-r)*32)) (squarefreePositiveWord j)
      (squarefreeNegativeWord j) (modulusWord r density) (d7PrimeWord true i) ap bp room
    apply (shape.smul (c:=973/1000) (by norm_num)).congr
    intro h _
    simp only [smul_eq_mul,separatedCellModel]
    ring
  | truncatePrime j lag w =>
    have shape := modelD7_convex i r j anchor (power (((j:ℤ)-i)*32)) (selbergPositiveWord j)
      (selbergNegativeWord j) (d7PrimeWord true i) (modulusWord r density) ap bp room
    apply (shape.smul (c:=973/1000) (by norm_num)).congr
    intro h _
    simp only [smul_eq_mul,separatedCellModel]
    ring

#print axioms separatedCell_between
#print axioms separatedCell_weighted_convex

end
end OppermannP2.BrunBudget
