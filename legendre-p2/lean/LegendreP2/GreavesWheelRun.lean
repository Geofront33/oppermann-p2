module

public import LegendreP2.GreavesWheelInputs
public meta import LegendreP2.GreavesWheelPacked
public meta import LegendreP2.GreavesWheelInputs

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Greaves.Wheel.Full
open Lean Elab Command Meta
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def startWave := initial pointWord 4622 4622
def run (a n : ℕ) (w : Wave) := waveRun pointWord 4622 4622 lower upper a n w

theorem append {a n m : ℕ} {u v w : Wave}
    (p : run a n u=some v) (q : run (a+n) m v=some w) : run a (n+m) u=some w :=
  join_wave p q

private def addProof (name : Name) (type value : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {name,type,value,levelParams:=[]})
  return mkConst name
private def valueWave (name : Name) (w : Wave) : TermElabM Expr := do
  let val:=mkApp2 (mkConst ``Wave.mk) (wordExpr w.value) (wordExpr w.slope)
  addDecl (forceExpose := true) (.defnDecl {name,type:=mkConst ``Wave,value:=val,levelParams:=[],hints:=.regular 1,safety:=.safe})
  return mkConst name
private def someWave (w : Expr) := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Wave) w

/-- In each chunk the full vector of all 4622 centres is checked at every radius. -/
elab "greavesWheelRun% " a:num "," n:num "," chunk:num " from " input:ident : command => liftTermElabM do
  let a:=a.getNat; let n:=n.getNat;let chunk:=chunk.getNat
  unless 0<n && 0<chunk && a+n≤4621 do throwError "invalid width range"
  let ns←getCurrNamespace
  let ini:=mkConst (←realizeGlobalConstNoOverloadWithInfo input)
  let mut st:=ini
  let mut w←if a=0 then pure startWave else do
    let repr←withTransparency .all (whnf st)
    let #[x,y]:=repr.getAppArgs | throwError "expected state pair"
    let some x←getNatValue? (←withTransparency .all (whnf x)) | throwError "expected integer height"
    let some y←getNatValue? (←withTransparency .all (whnf y)) | throwError "expected integer population"
    pure (⟨x,y⟩:Wave)
  let mut h←mkEqRefl (someWave st)
  let mut i:=0
  while i<n do
    let t:=min n (i+chunk)
    let some v:=run (a+i) (t-i) w | throwError "wheel bound failed at [{a+i+1},{a+t}]"
    let out←valueWave (ns++Name.mkSimple s!"terminal{t}") v
    let cell:=mkApp3 (mkConst ``run) (mkNatLit (a+i)) (mkNatLit (t-i)) st
    let test←addProof (ns++Name.mkSimple s!"checked{i}") (←mkEq cell (someWave out)) (←mkEqRefl (someWave out))
    h←addProof (ns++Name.mkSimple s!"seen{t}")
      (←mkEq (mkApp3 (mkConst ``run) (mkNatLit a) (mkNatLit t) ini) (someWave out))
      (mkAppN (mkConst ``append) #[mkNatLit a,mkNatLit i,mkNatLit (t-i),ini,st,out,h,test])
    w:=v;st:=out;i:=t
  let e←valueWave (ns++`output) w
  discard <|addProof (ns++`verified)
    (←mkEq (mkApp3 (mkConst ``run) (mkNatLit a) (mkNatLit n) ini) (someWave e)) h

end LegendreP2.Greaves.Wheel.Full
