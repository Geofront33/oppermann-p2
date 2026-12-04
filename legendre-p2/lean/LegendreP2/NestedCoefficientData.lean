module

public import LegendreP2.NestedElementary
public meta import LegendreP2.NestedBucketCounts
public meta import LegendreP2.NestedElementary

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.NestedElementary
open CompletePrimes NestedBucketCounts

def degree (j : ℕ) := min (sizes.getD j 0) (432/(j+1))

private def computedRow (j : ℕ) :=
  scan ((width j).log2+1) (cut j) (word j) (start (degree j))

open Lean Meta Elab Term in
private def polyExpr (p : Poly) : TermElabM Expr := do
  let nat := Lean.mkConst ``Nat
  mkAppM ``Prod.mk #[←mkListLit nat (p.1.map mkNatLit),←mkListLit nat (p.2.map mkNatLit)]

open Lean Meta Elab Term in
elab "nestedCoefficientRows%" : term => do
  let rows ← (List.range 87).mapM fun j => polyExpr (computedRow j)
  mkListLit (mkConst ``Poly) rows

/-- The original fixed-scale lower and upper recurrences for each score bucket. -/
def data : List Poly := nestedCoefficientRows%

def row (j : ℕ) := data.getD j ([],[])

theorem combine {k a m : ℕ} {st mid fin : Poly} (h0 : m≠0)
    (hl : scan k a (m%2^(2^k)) st=mid) (hr : scan k (a+2^k) (m >>> 2^k) mid=fin) :
    scan (k+1) a m st=fin := by
  rw [scan,if_neg h0]
  dsimp only
  rw [hl,hr]

open Lean Elab Command Meta in
private partial def checkPrefix (tag : Name) (a k m : ℕ) (st : Poly) : TermElabM (Poly×Expr) := do
  let n := Name.str tag s!"a{a}k{k}"
  let (v,proof) ← if k ≤ 10 || m=0 then do
    let v := scan k a m st
    pure (v,←mkEqRefl (←polyExpr v))
  else do
    let w := 2^(k-1)
    let (mid,hl) ← checkPrefix tag a (k-1) (m%2^w) st
    let (v,hr) ← checkPrefix tag (a+w) (k-1) (m >>> w) mid
    let h0 ← mkDecideProof (←mkAppM ``Ne #[mkNatLit m,mkNatLit 0])
    pure (v,mkAppN (mkConst ``combine) #[mkNatLit (k-1),mkNatLit a,mkNatLit m,←polyExpr st,
      ←polyExpr mid,←polyExpr v,h0,hl,hr])
  let type ← mkEq (mkApp4 (mkConst ``scan) (mkNatLit k) (mkNatLit a) (mkNatLit m) (←polyExpr st))
    (←polyExpr v)
  addDecl (.thmDecl {name:=n,type,value:=proof,levelParams:=[]})
  return (v,mkConst n)

def correct (j : ℕ) := encloses (degree j) (bucket (j+1)) (row j)

theorem certified {j d k a m : ℕ} {st v : Poly} (hdeg : degree j=d) (ha : cut j=a)
    (hm : word j=m) (hs : start d=st) (hlen : width j ≤ 2^k) (hscan : scan k a m st=v) (hv : row j=v) :
    correct j := by
  have h := scan_sound j d k hlen
  rw [ha,hm,hs,hscan,←hv,←hdeg] at h
  exact h

theorem extend {n : ℕ} (h : ∀ i<n, correct i) (hn : correct n) : ∀i<n+1, correct i := by
  intro i hi
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · exact h i hlt
  · exact hn

theorem empty_range : ∀ i<0, correct i := by omega

open Lean Meta Elab Command in
elab "checkAllNestedCoefficients%" : command => liftTermElabM do
  let mut inductionProof := mkConst ``empty_range
  for j in [:87] do
    let d := degree j
    let a := cut j
    let m := word j
    let k := (width j).log2+1
    let st := start d
    let name := Name.str (Name.str ``correct "checked") s!"s{j+1}"
    let (v,pf) ← checkPrefix name a k m st
    let hlen ← mkDecideProof (←mkAppM ``LE.le #[mkNatLit (width j),mkNatLit (2^k)])
    let st' ← polyExpr st
    let v' ← polyExpr v
    let proof := mkAppN (mkConst ``certified) #[mkNatLit j,mkNatLit d,mkNatLit k,mkNatLit a,mkNatLit m,st',v',
      ←mkEqRefl (mkNatLit d),←mkEqRefl (mkNatLit a),←mkEqRefl (mkNatLit m),←mkEqRefl st',hlen,pf,←mkEqRefl v']
    addDecl (.thmDecl {name,type:=mkApp (mkConst ``correct) (mkNatLit j),value:=proof,levelParams:=[]})
    inductionProof := mkAppN (mkConst ``extend) #[mkNatLit j,inductionProof,mkConst name]
  let type ← inferType inductionProof
  addDecl (.thmDecl {name:=Name.str ``correct "all",type,value:=inductionProof,levelParams:=[]})

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
checkAllNestedCoefficients%

open Lean Elab Term in
elab "nestedCoefficientsChecked%" : term => pure (mkConst (Name.str ``correct "all"))

theorem coefficients {j : ℕ} (hj : j<87) : encloses (degree j) (bucket (j+1)) (row j) :=
  nestedCoefficientsChecked% j hj

end LegendreP2.NestedElementary
