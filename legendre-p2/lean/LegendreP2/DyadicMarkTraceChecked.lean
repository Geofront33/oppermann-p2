module

public import LegendreP2.DyadicMarkTraceData

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DyadicBlockMachine.Trace
open Lean Elab Term Meta Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def indexOK (k : ℕ) : Bool :=
  let a:=2096+k/183
  let i:=53+k%183
  rowOK a i (row a i)

def rangeOK (k n : ℕ) : Bool := (List.range' k n).all indexOK

theorem range_join (k n m : ℕ) (l : rangeOK k n=true) (r : rangeOK (k+n) m=true) :
    rangeOK k (n+m)=true := by
  unfold rangeOK at *
  rw [←List.range'_append_1,List.all_append,l,r]
  rfl

private partial def certify (ns : Name) (k n : ℕ) : TermElabM Expr := do
  let mut proof←mkEqRefl (mkConst ``Bool.true)
  if 5<n then
    let l:=n/2
    let left←certify ns k l
    let right←certify ns (k+l) (n-l)
    proof:=mkAppN (mkConst ``range_join) #[mkNatLit k,mkNatLit l,mkNatLit (n-l),left,right]
  let name:=ns++Name.mkSimple s!"verified{k}to{k+n}"
  let prop←mkEq (mkApp2 (mkConst ``rangeOK) (mkNatLit k) (mkNatLit n)) (mkConst ``Bool.true)
  addDecl (.thmDecl {name,type:=prop,value:=proof,levelParams:=[]})
  return mkConst name

elab "certifyMarkRange% " k:num ", " n:num " as " id:ident : command => liftTermElabM do
  let ns←getCurrNamespace
  let k:=k.getNat
  let n:=n.getNat
  let h←certify ns k n
  let prop←mkEq (mkApp2 (mkConst ``rangeOK) (mkNatLit k) (mkNatLit n)) (mkConst ``Bool.true)
  addDecl (.thmDecl {name:=ns++id.getId,type:=prop,value:=h,levelParams:=[]})

end LegendreP2.DyadicBlockMachine.Trace
