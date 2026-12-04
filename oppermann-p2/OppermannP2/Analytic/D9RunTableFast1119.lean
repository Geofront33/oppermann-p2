import OppermannP2.Analytic.D9RunTableBase1119
import OppermannP2.Analytic.D9RunBoolean
import OppermannP2.Analytic.D9PackedPowerBank1119Through1156

namespace OppermannP2.D9Terminal.H1119

open BrunBudget D9CoarseProfile

noncomputable def fastRuns (start count : ℕ) : Bool := (List.range' start count).all fun i =>
  decide (9 ≤ level i) && RunReceipt.checkPriceRow Registry1119Through1156.packedPrice
    physicalProfile i 4476 (level i) (runReceipts i) 0

theorem checkRuns_of_fast {start count : ℕ} (checked : fastRuns start count=true) :
    checkRuns start count=true := by
  apply List.all_eq_true.mpr
  intro i member
  have valid := List.all_eq_true.mp checked i member
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  exact decide_eq_true ⟨valid.1,(RunReceipt.checkPriceRow_sound Registry1119Through1156.packedPrice_eq
    _ _ _ _ _ 0).mp valid.2⟩

end OppermannP2.D9Terminal.H1119
