module

public import LegendreP2.DyadicQuarterRefund
public meta import LegendreP2.DyadicQuarterRefund

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter
open Lean Meta Elab Command
private def putDef (name : Name) (type value : Expr) : TermElabM Expr := do
  addDecl (forceExpose := true) (.defnDecl {name,type,value,levelParams:=[],hints:=.regular 1,safety:=.safe})
  return mkConst name
private def putThm (name : Name) (type value : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {name,type,value,levelParams:=[]})
  return mkConst name

elab "checkQuarterRefund% " low:num "," high:num "," stride:num " from " source:ident : command => liftTermElabM do
  let lo:=low.getNat
  let hi:=high.getNat
  let stride:=stride.getNat
  unless 212≤lo && lo≤hi && stride>0 do throwError "invalid refund range"
  let ns ← getCurrNamespace
  let nm := fun (s : String) => Name.str ns s
  let RT:=mkConst ``Ledger
  let PT:=mkConst ``Pair
  let nat:=mkConst ``Nat
  let mkPair := fun a b x y => mkApp4 (mkConst ``Prod.mk [.zero,.zero]) a b x y
  let recTerm := fun (r : Ledger)=>mkPair PT PT (mkPair nat nat (mkNatLit r.1.1) (mkNatLit r.1.2)) (mkPair nat nat (mkNatLit r.2.1) (mkNatLit r.2.2))
  let someT := fun t => mkApp2 (mkConst ``Option.some [.zero]) RT t
  let obs := fun a r j=>mkApp3 (mkConst ``audit) (mkNatLit a) r (mkNatLit j)
  let sourceName ← resolveGlobalConstNoOverload source
  let input:=mkConst sourceName
  let word:=Expr.proj ``Prod 0 input
  let getNum (term : Expr) : TermElabM Nat := do
    let result ← whnf term
    let some num:=result.rawNatLit? | throwError "expected a concrete word field"
    return num
  let fees:=Expr.proj ``Prod 1 input
  let start : Ledger := ((←getNum (.proj ``Prod 0 word),←getNum (.proj ``Prod 1 word)),←getNum (.proj ``Prod 0 fees),←getNum (.proj ``Prod 1 fees))
  let initial ← putDef (nm "input") RT (recTerm start)
  let mut w := start
  let mut prev := initial
  let mut eq ← mkEqRefl (someT initial)
  let mut last := lo
  while last<hi do
    let next:=min hi (last+stride)
    let count:=next-last
    let some out := audit last w count | throwError "stage overflow at {last+1}"
    let ref ← putDef (nm s!"state{next}") RT (recTerm out)
    let step ← putThm (nm s!"checked{next}") (←mkEq (obs last prev count) (someT ref)) (←mkEqRefl (someT ref))
    eq ← putThm (nm s!"joint{next}") (←mkEq (obs lo initial (next-lo)) (someT ref))
      (mkAppN (mkConst ``audit_join) #[mkNatLit lo,mkNatLit (last-lo),mkNatLit count,initial,prev,ref,eq,step])
    last:=next
    w:=out
    prev:=ref
  let endTerm ← putDef (nm "output") RT prev
  discard <| putThm (nm "checked") (←mkEq (obs lo initial (hi-lo)) (someT endTerm)) eq
  logInfo m!"Validated cumulative refund numerator {w.2.1+w.2.2} through block {hi}"

end LegendreP2.DyadicBlockMachine.Fine.Quarter
