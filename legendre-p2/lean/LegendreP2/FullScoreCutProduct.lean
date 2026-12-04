module

public import LegendreP2.FullScoreComparison

@[expose] public section

namespace LegendreP2.FullScore
open Comparison
noncomputable section
variable {α β : Type*}

def maskFormula : List (IntCut α β)→Formula α β
  | []=>.atom (fun _=>1) (fun _=>1) (fun _=>by simp) (fun _=>by simp)
  | c::cs=>.mul c.formula (maskFormula cs)

theorem maskFormula_value (cs : List (IntCut α β)) (i : α) (j : β) :
    (maskFormula cs).value i j=tests cs i j := by
  induction cs with
  | nil=>simp [maskFormula,Formula.value,tests]
  | cons c cs ih=>simp [maskFormula,Formula.value,IntCut.formula_value,ih,tests]

private theorem nonnegative (f : Formula α β) : 0≤f.cost := by
  induction f with
  | atom=>exact zero_le_one
  | scale _ _ h=>exact mul_nonneg (abs_nonneg _) h
  | add _ _ a b=>exact add_nonneg a b
  | mul _ _ a b=>exact mul_nonneg a b

theorem maskFormula_cost {cs : List (IntCut α β)} {O J : ℝ} (hO : 0≤O) (hJ : 0≤J)
    (bounds : ∀c∈cs,c.formula.cost ≤ (if c.order then O else J)) :
    (maskFormula cs).cost≤O^(cs.countP fun c=>c.order)*J^(cs.countP fun c=>!c.order) := by
  induction cs with
  | nil=>simp [maskFormula,Formula.cost]
  | cons c cs ih=>
    have here:=bounds c List.mem_cons_self
    have rest:=ih (fun d mem=>bounds d (List.mem_cons_of_mem _ mem))
    have both:=mul_le_mul here rest (nonnegative (maskFormula cs)) (show 0 ≤ (if c.order then O else J) by split <;> assumption)
    cases b : c.order <;> simp [maskFormula,Formula.cost,List.countP_cons,b,pow_succ] at both ⊢ <;>
      linarith only [both]

theorem transport_masks (cs : List (IntCut α β)) (A : Finset α) (B : Finset β)
    {K : α→β→ℂ} {S O J : ℝ} (hS : 0≤S) (hO : 0≤O) (hJ : 0≤J)
    (h : Bounded A B K S) (bounds : ∀c∈cs,c.formula.cost ≤ (if c.order then O else J)) :
    Bounded A B (fun i j=>tests cs i j*K i j)
      ((O^(cs.countP fun c=>c.order)*J^(cs.countP fun c=>!c.order))*S) := by
  intro a b ha hb
  have result:=(maskFormula cs).transport A B h a b ha hb
  simp_rw [maskFormula_value] at result
  exact result.trans (mul_le_mul_of_nonneg_right (maskFormula_cost hO hJ bounds) hS)

end
end LegendreP2.FullScore
