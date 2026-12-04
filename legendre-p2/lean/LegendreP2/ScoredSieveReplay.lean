module

public import LegendreP2.ScoredSieveModel
public import LegendreP2.ProofNumeral
public meta import LegendreP2.ScoredSieveModel
public meta import LegendreP2.ProofNumeral

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.ScoredSieve.Model
open Rosser.Groups.VectorWords Rosser.Groups.ModelBank Lean Elab Command Meta

/-- Score checkpoints use large limbs with a fingerprint in each literal. -/
def scoredWordsExpr (w : Words) : Expr :=
  mkApp2 (mkConst ``Words.mk)
    (ProofNumeral.encodeWith w.lower 4096 ProofNumeral.fingerprintedLeaf)
    (ProofNumeral.encodeWith w.upper 4096 ProofNumeral.fingerprintedLeaf)

theorem at0 : run 0=some (Words.mk 0 0) := rfl

private def saved (k : ℕ) := Name.str (``at0).getPrefix s!"at{k}"

private def field (e : Expr) : Term.TermElabM ℕ := do
  if let some n ← ProofNumeral.decode? e then return n
  throwError "expected a certified packed word"

/-- The kernel reduces all the intermediate transitions. Only the two
words at the endpoint are retained in the exported proof. -/
elab "scoreStages " a:num " through " b:num : command => liftTermElabM do
  let a:=a.getNat
  let b:=b.getNat
  unless a<b do throwError "empty score segment"
  let prev:=saved a
  let info←getConstInfo prev
  let some (_,_,rhs):=info.type.eq? | throwError "expected a score checkpoint"
  let old:=rhs.appArg!
  let before : Words:=⟨←field old.getAppArgs[0]!,←field old.getAppArgs[1]!⟩
  let some after:=segment spec 0 a before (b-a) | throwError "invalid score transition at {a}..{b}"
  let result:=scoredWordsExpr after
  let endpoint:=mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) result
  let proof:=mkAppN (mkConst ``advance)
    #[mkRawNatLit a,mkRawNatLit (b-a),old,result,mkConst prev,←mkEqRefl endpoint]
  let type←mkEq (mkApp (mkConst ``run) (mkRawNatLit b)) endpoint
  addDecl (.thmDecl {name:=saved b,type,value:=proof,levelParams:=[]})

end LegendreP2.ScoredSieve.Model
