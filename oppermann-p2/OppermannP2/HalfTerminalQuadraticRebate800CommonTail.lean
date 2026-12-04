import OppermannP2.HalfTerminalQuadraticRebate800BufferedReads

/-! After the route is shared, the width-four comparison is a width-one
comparison with three additional copies of the same hard word. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800FeeData

open Rebate800Schedule (recordedStage)

set_option Elab.async false

def commonTailCap (guard j : ℕ) (hard : ℤ) : ℤ :=
  let narrow : ℤ := (Unit.raw j+29108*guard : ℕ)
  let wide : ℤ := ((Wide.raw (j-131)+29108*guard : ℕ) : ℤ)-3*hard
  if 131≤j ∧ j<22706 then
    if j<22703 then min narrow wide else wide
  else narrow

theorem commonTailCap_le_unit (guard j : ℕ) (hard : ℤ) (used : j<22703) :
    commonTailCap guard j hard ≤ (Unit.raw j+29108*guard : ℕ) := by
  unfold commonTailCap
  by_cases wide : 131≤j ∧ j<22706
  · simp only [ite_eq_left wide, ite_eq_left used]
    exact min_le_left _ _
  · simp only [ite_eq_right wide]
    exact le_rfl

theorem commonTailCap_le_wide (guard j : ℕ) (hard : ℤ) (used : 131≤j ∧ j<22706) :
    commonTailCap guard j hard + 3*hard ≤ (Wide.raw (j-131)+29108*guard : ℕ) := by
  have baseline : commonTailCap guard j hard ≤ ((Wide.raw (j-131)+29108*guard : ℕ) : ℤ)-3*hard := by
    unfold commonTailCap
    by_cases narrow : j<22703
    · simp only [ite_eq_left used, ite_eq_left narrow]
      exact min_le_right _ _
    · simp only [ite_eq_left used, ite_eq_right narrow]
      exact le_rfl
  exact le_sub_iff_add_le.mp baseline

def OrdinaryTwoCommonTailCaps (guard : ℕ) (saved : ℕ → TerminalWords) : Prop :=
  ∀ run ∈ Rebate800OrdinaryTwoRoutes.runs, ∀ j, run.bounds.lower≤j → j<run.bounds.upper →
    let words := saved (recordedStage run.bounds.stage)
    let address := 10435+j+run.offset
    rawOffer words address (1+run.offset) ≤ commonTailCap guard j (words.hard.pos address)

theorem ordinaryTwoTailCaps_of_common {guard : ℕ} {saved : ℕ → TerminalWords}
    (check : OrdinaryTwoCommonTailCaps guard saved) : OrdinaryTwoTailCaps guard saved := by
  intro run used j low high
  let words := saved (recordedStage run.bounds.stage)
  let address := 10435+j+run.offset
  have bound := check run used j low high
  constructor
  · intro minimum maximum
    rw [Rebate800Routes.widen_offer]
    exact (add_le_add bound (le_refl (3*words.hard.pos address))).trans
      (commonTailCap_le_wide guard j (words.hard.pos address) ⟨minimum,maximum⟩)
  · intro inside
    exact bound.trans (commonTailCap_le_unit guard j (words.hard.pos address) inside)

def checkCommonTailRange (guard first length offset : ℕ) (words : TerminalWords) : Bool :=
  (List.range' first length).all fun j =>
    let address := 10435+j+offset
    decide (rawOffer words address (1+offset) ≤ commonTailCap guard j (words.hard.pos address))

theorem commonTailAt_of_checked_range {guard first length offset j : ℕ} {words : TerminalWords}
    (checked : checkCommonTailRange guard first length offset words = true)
    (low : first ≤ j) (high : j < first+length) :
    rawOffer words (10435+j+offset) (1+offset) ≤
      commonTailCap guard j (words.hard.pos (10435+j+offset)) := by
  unfold checkCommonTailRange at checked
  have fits : j ∈ List.range' first length := List.mem_range'_1.mpr ⟨low, high⟩
  exact of_decide_eq_true (List.all_eq_true.mp checked j fits)

#print axioms ordinaryTwoTailCaps_of_common

end OppermannP2.HalfTerminalQuadratic.Rebate800FeeData
