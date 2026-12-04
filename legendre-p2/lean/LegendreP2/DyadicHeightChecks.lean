module

public import LegendreP2.DyadicHeightTrace

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DyadicBlockMachine.Trace
open Lean Meta Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def batch (valid : ℕ→Bool) (k n : ℕ) := (List.range' k n).all valid

theorem join_batch (valid : ℕ→Bool) (k n m : ℕ) (l : batch valid k n=true)
    (r : batch valid (k+n) m=true) : batch valid k (n+m)=true := by
  unfold batch at *;rw [←List.range'_append_1,List.all_append,l,r];rfl

private partial def certifyBatch (ns : Name) (valid : Expr) (k n : Nat) : TermElabM Expr := do
  let mut proof←mkEqRefl (mkConst ``Bool.true)
  if n>4 then
    let left:=n/2
    let l←certifyBatch ns valid k left
    let r←certifyBatch ns valid (k+left) (n-left)
    proof:=mkAppN (mkConst ``join_batch) #[valid,mkNatLit k,mkNatLit left,mkNatLit (n-left),l,r]
  let name:=ns++Name.mkSimple s!"range{k}to{k+n}"
  let goal←mkEq (mkApp3 (mkConst ``batch) valid (mkNatLit k) (mkNatLit n)) (mkConst ``Bool.true)
  addDecl (.thmDecl {name,type:=goal,value:=proof,levelParams:=[]})
  return mkConst name

elab "certifyHeight% " test:term "," start:num "," count:num " as " name:ident : command => liftTermElabM do
  let valid←Term.elabTerm test (some (←mkArrow (mkConst ``Nat) (mkConst ``Bool)))
  let ns:=(←getCurrNamespace)++name.getId
  let p←certifyBatch ns valid start.getNat count.getNat
  addDecl (.thmDecl {name:=ns,type:=←inferType p,value:=p,levelParams:=[]})

theorem batch_mem {valid : ℕ→Bool} {s length i : ℕ} (h : batch valid s length=true)
    (l : s ≤ i) (u : i<s+length) : valid i=true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨l,u⟩)

end LegendreP2.DyadicBlockMachine.Trace
