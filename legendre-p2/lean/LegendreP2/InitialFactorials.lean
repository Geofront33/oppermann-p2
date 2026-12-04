module

public import LegendreP2.Initial
public meta import LegendreP2.Initial

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Initial

theorem combine_factorial {k a mid left right : ℕ}
    (hm : a+2^k = mid) (hl : intervalProduct k a = left)
    (hr : intervalProduct k mid = right) :
    intervalProduct (k+1) a = left * right := by
  rw [intervalProduct, hm, hl, hr]

open Lean Meta Elab Command in
private partial def proveFactor (k start : ℕ) : TermElabM (Expr × Expr) := do
  let name := Name.str (Name.str ``intervalProduct "checked") s!"k{k}a{start}"
  let args := #[mkNatLit k, mkNatLit start]
  let valueName := name ++ `value
  let (value, proof) ← if k ≤ 11 then do
    let value := ProofNumeral.encode (intervalProduct k start) 4096
    pure (value, ← mkEqRefl value)
  else do
    let m := start+2^(k-1)
    let (u,pu) ← proveFactor (k-1) start
    let (v,pv) ← proveFactor (k-1) m
    let value := mkApp2 (mkConst ``Nat.mul) u v
    let proof := mkAppN (mkConst ``combine_factorial)
      #[mkNatLit (k-1), mkNatLit start, mkNatLit m, u, v, ← mkEqRefl (mkNatLit m), pu, pv]
    pure (value,proof)
  let defn : DefinitionVal := {
    name := valueName
    type := mkConst ``Nat
    value := value
    levelParams := []
    hints := .regular 1
    safety := .safe
  }
  addDecl (forceExpose := true) (.defnDecl defn)
  let ref := mkConst valueName
  let type ← mkEq (mkAppN (mkConst ``intervalProduct) args) ref
  addDecl (.thmDecl {name, type, value := proof, levelParams := []})
  return (ref,mkConst name)

open Lean Elab Command in
elab "certifyFactorials% " exponent:num : command => liftTermElabM do
  let _ ← proveFactor exponent.getNat 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
certifyFactorials% 21

open Lean Elab Term in
elab "factorValue% " exponent:num : term => do
  let name := Name.str (Name.str ``intervalProduct "checked") s!"k{exponent.getNat}a0"
  let info ← getConstInfo name
  let some (_,_,v) := info.type.eq? | throwError "expected a factorial identity"
  return v

open Lean Elab Term in
elab "factorIdentity% " exponent:num : term => do
  let name := Name.str (Name.str ``intervalProduct "checked") s!"k{exponent.getNat}a0"
  return mkConst name

theorem verify_window_factor (lo hi g k F : ℕ) (tree : GapTree) (inv : ℕ)
    (factor : intervalProduct k 0 = F)
    (hg : 2 ≤ g) (lim : (hi+g).sqrt ≤ 2^k) (valid : tree.covers g lo hi = true)
    (coprime : (F * inv) % tree.product g lo = 1) : FiniteCheck.PrimeWindow lo hi g :=
  verify_window lo hi g k tree inv hg lim valid (factor ▸ coprime)

end LegendreP2.Initial
