module

public import LegendreP2.JointGroup26Defs
public meta import LegendreP2.JointPrimeMassChunks
public meta import LegendreP2.JointPrimeChunkFold
public meta import LegendreP2.JointGroup26Defs

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Joint.PrimeSegments
open CompletePrimes
open Lean Meta Elab Command
set_option maxRecDepth 60000
set_option maxHeartbeats 0

private def recorded (x : Total) : Expr := mkApp3 (mkConst ``Total.mk)
  (mkNatLit x.count) (mkNatLit x.lower) (mkNatLit x.upper)

private def readWord (i : ℕ) : TermElabM ℕ := do
  let scope:=((`LegendreP2.Joint.PrimeSegments)++Name.mkSimple s!"S{i}")++`bits
  let some v←withTransparency .all (getNatValue? (←whnf (mkConst scope))) | throwError "missing segment {i}"
  return v

private def compute (i : ℕ) : TermElabM Total := do
  let a:=cut i;let b:=cut (i+1)
  let mut tally:Total:=⟨0,0,0⟩
  let mut last:=64
  let mut raw:=0
  for j in [a/4096:(b-1)/4096+1] do
    let idx:=j/256
    if last != idx then
      raw←readWord idx
      last:=idx
    let l:=boundary a b j;let h:=boundary a b (j+1)
    let c:=countBits 9 ((raw >>> (l-idx*blockWidth))%2^(h-l))
    tally:=tally.add (atomic c (j*4096) ((j+1)*4096))
  return tally

elab "jointBankGroup% " index:num : command => liftTermElabM do
  let i:=index.getNat
  unless i<128 do throwError "invalid group"
  let candidate:=recorded (←compute i)
  let ns←getCurrNamespace
  let data:=ns++`data
  addDecl (forceExpose := true) (.defnDecl {name:=data,levelParams:=[],type:=mkConst ``Total,value:=candidate,hints:=.regular 1,safety:=.safe})
  let a:=mkApp (mkConst ``cut) (mkNatLit i)
  let b:=mkApp (mkConst ``cut) (mkNatLit (i+1))
  let claim←mkEq (mkApp2 (mkConst ``total) a b) (mkConst data)
  addDecl (.thmDecl {name:=ns++`checked,levelParams:=[],type:=claim,value:=←mkEqRefl candidate})

end LegendreP2.Joint.PrimeSegments
