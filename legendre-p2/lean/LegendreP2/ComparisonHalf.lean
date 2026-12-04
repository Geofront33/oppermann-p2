module

public import LegendreP2.ComparisonHalfCost
public import LegendreP2.ComparisonHalfInversion

@[expose] public section

namespace LegendreP2.Comparison.Half
open Finset Complex
noncomputable section
variable {α β : Type*}

private def addModes (f : ℕ→Formula α β) : ℕ→Formula α β
  | 0=>.scale 0 (.atom (fun _=>1) (fun _=>1) (fun _=>by simp) (fun _=>by simp))
  | n+1=>.add (addModes f n) (f n)

private theorem addModes_value (f : ℕ→Formula α β) (n : ℕ) (i : α) (j : β) :
    (addModes f n).value i j=∑k∈range n,(f k).value i j := by
  induction n with
  | zero=>simp [addModes,Formula.value]
  | succ n ih=>simp [addModes,Formula.value,sum_range_succ,ih]

private theorem addModes_cost (f : ℕ→Formula α β) (n : ℕ) :
    (addModes f n).cost=∑k∈range n,(f k).cost := by
  induction n with
  | zero=>simp [addModes,Formula.cost]
  | succ n ih=>simp [addModes,Formula.cost,sum_range_succ,ih]

private theorem unit_bound (c : ℂ) : ‖c/(‖c‖:ℂ)‖≤1 := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  by_cases z : ‖c‖=0 <;> simp [z]

private def single (D : ℕ) [NeZero D] (f : α→ℕ) (g : β→ℕ) (k : ℕ) : Formula α β :=
  let c:=coeff D (k:ZMod (2*D))
  .scale ‖c‖ (.atom
    (fun i=>c/(‖c‖:ℂ)*ZMod.stdAddChar (((f i+1:ℕ):ZMod (2*D))*(k:ZMod (2*D))))
    (fun j=>ZMod.stdAddChar (-((g j:ZMod (2*D))*(k:ZMod (2*D)))))
    (fun _=>by rw [norm_mul,character_unit,mul_one];exact unit_bound c)
    (fun _=>(character_unit _).le))

private theorem single_value (D : ℕ) [NeZero D] (f : α→ℕ) (g : β→ℕ) (k : ℕ) (i : α) (j : β) :
    (single D f g k).value i j=coeff D (k:ZMod (2*D))*
      ZMod.stdAddChar (((f i+1:ℕ):ZMod (2*D))*(k:ZMod (2*D)))*
      ZMod.stdAddChar (-((g j:ZMod (2*D))*(k:ZMod (2*D)))) := by
  let c:=coeff D (k:ZMod (2*D))
  have cancel : (‖c‖:ℂ)*(c/(‖c‖:ℂ))=c := by
    by_cases z : c=0
    · simp [z]
    · have nz : (‖c‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr z
      field_simp
  simp only [single,Formula.value,←mul_assoc]
  simpa only [←mul_assoc] using congrArg (fun v:ℂ=>v*
    ZMod.stdAddChar (((f i+1:ℕ):ZMod (2*D))*(k:ZMod (2*D)))*
    ZMod.stdAddChar (-((g j:ZMod (2*D))*(k:ZMod (2*D))))) cancel

/-- Exact strict comparison of natural coordinates in [0,A]. -/
@[no_expose] def less (A : ℕ) (f : α→ℕ) (g : β→ℕ) : Formula α β :=
  addModes (single (A+1) f g) (2*(A+1))

theorem less_cost (A : ℕ) (f : α→ℕ) (g : β→ℕ) :
    (less A f g).cost≤1.5+Real.log ((A:ℝ)+1)/2 := by
  rw [less,addModes_cost]
  simpa [single,Formula.cost] using cost_le (A+1)

theorem less_value (A : ℕ) (f : α→ℕ) (g : β→ℕ) (i : α) (j : β) (hf : f i≤A) (hg : g j≤A) :
    (less A f g).value i j=(if f i<g j then 1 else 0) := by
  simpa only [less,addModes_value,single_value] using inversion (D:=A+1) (Nat.lt_succ_of_le hf) (Nat.lt_succ_of_le hg)

end
end LegendreP2.Comparison.Half
