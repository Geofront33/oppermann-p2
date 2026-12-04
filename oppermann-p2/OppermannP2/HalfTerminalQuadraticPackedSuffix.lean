import LegendreP2.JointTerminalSharedExpr

/-! Rebase a packed expression on the suffix of its address table. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2.FiniteSieve.SimdWords (digit)
open LegendreP2.Joint.Packed (Expr view)
open LegendreP2.Joint.Terminal.Machine (unitValue fastShared fastShared_get)

def suffixExpr (offset : ℕ) : Expr → Expr
  | .num z => .num z
  | .coord => .add (.num offset) .coord
  | .get column shift => .get column shift
  | .add a b => .add (suffixExpr offset a) (suffixExpr offset b)
  | .sub a b => .sub (suffixExpr offset a) (suffixExpr offset b)
  | .least a b => .least (suffixExpr offset a) (suffixExpr offset b)
  | .term low high a => .term low high (suffixExpr offset a)
  | .hard a pos neg shift => .hard (suffixExpr offset a) pos neg shift
  | .left cut a b => .left (cut-offset) (suffixExpr offset a) (suffixExpr offset b)

theorem suffixExpr_value (offset remaining i : ℕ) (words : ℕ → ℕ → ℕ) (e : Expr) :
    unitValue (fun column j => words column (offset+j)) remaining i (suffixExpr offset e) =
      unitValue words (offset+remaining) (offset+i) e := by
  induction e with
  | num z => rfl
  | coord => simp only [suffixExpr,unitValue,Nat.cast_add]
  | get column shift =>
    have fit : offset+(i+shift)<offset+remaining ↔ i+shift<remaining := by omega
    simp only [suffixExpr,unitValue,fit,Nat.add_assoc]
  | add a b ihA ihB => simp only [suffixExpr,unitValue,ihA,ihB]
  | sub a b ihA ihB => simp only [suffixExpr,unitValue,ihA,ihB]
  | least a b ihA ihB => simp only [suffixExpr,unitValue,ihA,ihB]
  | term _ _ a ih => simp only [suffixExpr,unitValue,ih]
  | hard a pos neg shift ih => simp only [suffixExpr,unitValue,ih,Nat.add_assoc]
  | left cut a b ihA ihB =>
    have cutoff : offset+i<cut ↔ i<cut-offset := by omega
    simp only [suffixExpr,unitValue,cutoff,ihA,ihB]

theorem unitValue_congr_suffix {first second : ℕ → ℕ → ℕ} {offset i count : ℕ}
    (agreement : ∀ column j, offset ≤ j → first column j=second column j)
    (live : offset ≤ i) (e : Expr) :
    unitValue first count i e=unitValue second count i e := by
  induction e with
  | num | coord => rfl
  | get column shift =>
    simp only [unitValue,agreement column (i+shift) (by omega)]
  | add a b ihA ihB => simp only [unitValue,ihA,ihB]
  | sub a b ihA ihB => simp only [unitValue,ihA,ihB]
  | least a b ihA ihB => simp only [unitValue,ihA,ihB]
  | term _ _ a ih => simp only [unitValue,ih]
  | hard a pos neg shift ih =>
    simp only [unitValue,ih,agreement pos (i+shift) (by omega),
      agreement neg (i+shift) (by omega)]
  | left _ a b ihA ihB => simp only [unitValue,ihA,ihB]

theorem fastShared_suffix_transformed_get {offset remaining i out : ℕ} {regs : ℕ → ℕ} {e : Expr}
    {transform : Expr → Expr}
    (size : remaining≤34176) (live : i<remaining) (coordinates : view (regs 20) i=i)
    (scalar : ∀ words, unitValue words remaining i (transform (suffixExpr offset e)) =
      unitValue words remaining i (suffixExpr offset e))
    (checked : fastShared remaining regs (transform (suffixExpr offset e))=some out) :
    view out i=unitValue (fun column j => digit (regs column) (j-offset))
      (offset+remaining) (offset+i) e := by
  have shifted : (fun column j => digit (regs column) (offset+j-offset)) =
      (fun column j => digit (regs column) j) := by
    funext column j
    rw [show offset+j-offset=j by omega]
  have processed := suffixExpr_value offset remaining i
    (fun column j => digit (regs column) (j-offset)) e
  rw [shifted] at processed
  exact (fastShared_get regs _ size live coordinates checked).trans ((scalar _).trans processed)

theorem fastShared_suffix_get {offset remaining i out : ℕ} {regs : ℕ → ℕ} {e : Expr}
    (size : remaining≤34176) (live : i<remaining) (coordinates : view (regs 20) i=i)
    (checked : fastShared remaining regs (suffixExpr offset e)=some out) :
    view out i=unitValue (fun column j => digit (regs column) (j-offset))
      (offset+remaining) (offset+i) e :=
  fastShared_suffix_transformed_get (transform:=id) size live coordinates (fun _=>rfl) checked

#print axioms suffixExpr_value
#print axioms unitValue_congr_suffix
#print axioms fastShared_suffix_get
#print axioms fastShared_suffix_transformed_get

end OppermannP2.HalfTerminalQuadratic
