module

public import LegendreP2.FirstPacked
public meta import LegendreP2.FirstSieve

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteSieve.Packed

def gridX (e : ℕ) (s : ℕ) := Grid.upper ((s:ℤ)-(e+127:ℕ))

def rowPair (top depth : ℕ) (t : Table) : Pair :=
  ⟨pack (fun s => if s≤top then (t.pos s).toNat else 0) 0 depth,
   pack (fun s => if s≤top then (-t.neg s).toNat else 0) 0 depth⟩

open Lean in
def traceName (e i : ℕ) := Name.str (Name.str ``gridX s!"row{e}") s!"step{i}"

open Lean Meta Elab Command in
/-- Certify a whole singleton-group trace. Each stage is a separate kernel
theorem so earlier stages are shared when the final comparison is replayed. -/
elab "singletonTrace% " exponent:num : command => liftTermElabM do
  let e := exponent.getNat
  let top := e+127+512
  let depth := (top+1).log2+1
  let q := mkConst ``Grid.Q
  let d := mkNatLit depth
  let h := mkNatLit top
  let x := mkApp (mkConst ``gridX) (mkNatLit e)
  let mkTable (bs : Bins) := mkApp4 (mkConst ``run) q h x (toExpr bs)
  let packExpr (a : Pair) := mkApp2 (mkConst ``Pair.mk) (mkNatLit a.a) (mkNatLit a.b)
  let hfit ← mkDecideProof (← mkLT h (mkNatLit (2^depth)))
  let rflTrue ← mkEqRefl (mkConst ``Bool.true)
  let rflOne ← mkEqRefl (mkNatLit 1)
  let mut bs : Bins := []
  let mut t := seed Grid.Q (gridX e)
  let mut a := packExpr (rowPair top depth t)
  let mut prev := traceName e 0
  let mut i := 0
  let agree (t a : Expr) := mkApp3 (mkConst ``Agree) h t a
  let start := mkAppN (mkConst ``init_agree) #[h,d,mkTable [],a,hfit,rflTrue]
  addDecl (.thmDecl {name:=prev, type:=agree (mkTable []) a, levelParams:=[], value:=start})
  for (v,ps) in bins256.reverse do
    let old := mkTable bs
    let b := mkApp4 (mkConst ``fromPrimes) q h (mkNatLit v) (toExpr ps)
    t := step Grid.Q top (fromPrimes Grid.Q top v ps) t
    let next := packExpr (rowPair top depth t)
    let hv ← mkDecideProof (← mkLT (mkNatLit 0) (mkNatLit v))
    bs := (v,ps)::bs
    i := i+1
    let name := traceName e i
    let proof := mkAppN (mkConst ``step_agree) #[q,h,d,b,old,a,next,rflOne,hv,hfit,mkConst prev,rflTrue]
    addDecl (.thmDecl {name, type:=agree (mkTable bs) next, value:=proof, levelParams:=[]})
    prev := name
    a := next

open Lean Elab Term in
elab "certifiedTable% " exponent:num : term => do
  let h ← getConstInfo (traceName exponent.getNat bins256.length)
  pure h.type.getAppArgs.back!

end LegendreP2.FiniteSieve.Packed
