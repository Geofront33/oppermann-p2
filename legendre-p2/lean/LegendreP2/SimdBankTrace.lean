module

public import LegendreP2.SimdReciprocal
public meta import LegendreP2.SimdReciprocal

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteSieve.SimdReciprocal

def slice (a k : ℕ) := (CompletePrimes.bits >>> a) % (2^(2^k))

theorem node {k a m n l h : ℕ} {left right out : List ReciprocalBin}
    (valid : decide (m≠0)=true) (ha : a+2^k=n)
    (hlow : m%2^(2^k)=l) (hhi : m>>>(2^k)=h)
    (lh : fromBits k a l=left) (rh : fromBits k n h=right)
    (combine : joinBanks left right=out) : fromBits (k+1) a m=out :=
  fromBits_join (of_decide_eq_true valid) ha hlow hhi lh rh combine

open Lean Meta Elab Term in
private def binExpr (b : ReciprocalBin) :=
  mkApp3 (mkConst ``ReciprocalBin.mk) (mkNatLit b.score) (mkNatLit b.count) (mkNatLit b.mass)

open Lean Meta Elab Term in
private def binsExpr (b : List ReciprocalBin) := mkListLit (mkConst ``ReciprocalBin) (b.map binExpr)

open Lean Meta Elab Term in
elab "bankWitness% " a:num "," k:num : term => do
  binsExpr (fromBits k.getNat a.getNat (slice a.getNat k.getNat))

open Lean Meta Elab Term in
private partial def emitBank (tag : Name) (a k m : ℕ) : TermElabM (List ReciprocalBin × Expr × Expr) := do
  let n := Name.str tag s!"start{a}depth{k}"
  let s := smallScore a
  let (b,e,proof) ← if m==0 || k≤1 then do
    let b := fromBits k a m
    let e ← binsExpr b
    pure (b,e,← mkEqRefl e)
  else if k≤11 && a>0 && (a+2^k-1)^128 < 2^(s+1) then do
    let v := totals k a m
    let b : List ReciprocalBin := if v.1=0 then [] else [⟨s,v.1,v.2⟩]
    let e ← binsExpr b
    let p := mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``Nat) (mkConst ``Nat) (mkNatLit v.1) (mkNatLit v.2)
    let valid ← mkEqRefl (mkConst ``Bool.true)
    let args := #[mkNatLit k,mkNatLit a,mkNatLit m,mkNatLit s,p,e,valid,valid,valid,←mkEqRefl p,←mkEqRefl e]
    pure (b,e,mkAppN (mkConst ``uniform_certificate) args)
  else do
    let j := k-1
    let shift := 2^j
    let lo := m % (2^shift)
    let hi := m >>> shift
    let (l,el,pl) ← emitBank tag a j lo
    let (r,er,pr) ← emitBank tag (a+shift) j hi
    let b := joinBanks l r
    let e ← binsExpr b
    let args := #[mkNatLit j,mkNatLit a,mkNatLit m,mkNatLit (a+shift),mkNatLit lo,mkNatLit hi,el,er,e,
      ←mkEqRefl (mkConst ``Bool.true),←mkEqRefl (mkNatLit (a+shift)),
      ←mkEqRefl (mkNatLit lo),←mkEqRefl (mkNatLit hi),pl,pr,←mkEqRefl e]
    pure (b,e,mkAppN (mkConst ``node) args)
  let lhs := mkApp3 (mkConst ``fromBits) (mkNatLit k) (mkNatLit a) (mkNatLit m)
  let ty ← mkEq lhs e
  addDecl (.thmDecl {name:=n,type:=ty,value:=proof,levelParams:=[]})
  return (b,e,mkConst n)

open Lean Meta Elab Term in
elab "bankProof% " tag:ident " [" a:num "," k:num "]" : term => do
  let (_,_,r) ← emitBank ((←getCurrNamespace) ++ tag.getId) a.getNat k.getNat (slice a.getNat k.getNat)
  return r

end LegendreP2.FiniteSieve.SimdReciprocal
