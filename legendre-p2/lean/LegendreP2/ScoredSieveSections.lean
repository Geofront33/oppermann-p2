module

public import LegendreP2.ScoredSieveReplay
public meta import LegendreP2.ScoredSieveReplay

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.ScoredSieve.Model.Sections
open Rosser.Groups.VectorWords Rosser.Groups.ModelBank Lean Meta Elab Command

/-- State snapshots seed independent computations. Every resulting assertion
retains the entry-state hypothesis until adjoining sections are joined. -/
theorem extend {a v n : ℕ} {seed w t : Words}
    (prev : run a=some seed → run v=some w) (segment_ : segment spec 0 v w n=some t) :
    run a=some seed → run (v+n)=some t := fun h=>advance (prev h) segment_

private partial def pack (data : ByteArray) (off n : ℕ) : ℕ := Id.run do
  if n≤1 then
    if n==0 then return 0
    let mut v:=0
    for i in [:8] do v:=v ||| (data[8*off+i]!.toNat <<< (8*i))
    return v
  let h:=n/2
  return (pack data off h <<< (160*(n-h))) ||| pack data (off+h) (n-h)

elab "scoreSectionStart " a:num : command => liftTermElabM do
  let a:=a.getNat
  let some dir:=(System.FilePath.mk (←getFileName)).parent | throwError "missing source directory"
  let data←IO.FS.readBinFile (dir/".."/".."/"dyadic-data"/"scored-starts"/s!"{a}.bin")
  unless data.size==16*levels do throwError "invalid state snapshot {a}"
  let w:=scoredWordsExpr ⟨pack data 0 levels,pack data levels levels⟩
  let e←mkEq (mkApp (mkConst ``run) (mkRawNatLit a))
    (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) w)
  let val←withLocalDeclD `h e fun h=>mkLambdaFVars #[h] h
  addDecl (.thmDecl {name:=Name.str (←getCurrNamespace) s!"at{a}",type:=←mkArrow e e,value:=val,levelParams:=[]})

private def natural (e : Expr) : Term.TermElabM ℕ := do
  if let some v ← ProofNumeral.decode? e then return v
  throwError "expected a literal at a block edge"

elab "scoreSection " base:num " from " a:num " through " b:num : command => liftTermElabM do
  let a:=a.getNat
  let b:=b.getNat
  unless a<b do throwError "empty score block"
  let prev:=Name.str (←getCurrNamespace) s!"at{a}"
  let info←getConstInfo prev
  let some (_,_,end0):=info.type.bindingDomain!.eq? | throwError "missing start hypothesis"
  let some (_,_,rhs):=info.type.bindingBody!.eq? | throwError "missing preceding endpoint"
  let old:=rhs.appArg!
  let before : Words:=⟨←natural old.getAppArgs[0]!,←natural old.getAppArgs[1]!⟩
  let some after:=segment spec 0 a before (b-a) | throwError "invalid transition {a}..{b}"
  let result:=scoredWordsExpr after
  let endpoint:=mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) result
  let proof:=mkAppN (mkConst ``extend)
    #[mkRawNatLit base.getNat,mkRawNatLit a,mkRawNatLit (b-a),end0.appArg!,old,result,mkConst prev,←mkEqRefl endpoint]
  let eq←mkEq (mkApp (mkConst ``run) (mkRawNatLit b)) endpoint
  addDecl (.thmDecl {name:=Name.str (←getCurrNamespace) s!"at{b}",type:=←mkArrow info.type.bindingDomain! eq,value:=proof,levelParams:=[]})

end LegendreP2.ScoredSieve.Model.Sections
