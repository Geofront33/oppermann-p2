module

public import LegendreP2.PackedOffsets
public meta import LegendreP2.PackedSieve
public meta import LegendreP2.PackedOffsets

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.FiniteSieve.Packed

theorem offset_join (f : ℕ→Offsets→Bool) (a k : ℕ) (w : Offsets)
    (lo : offsetCheck f a k (w.map (·%radix^(2^k))))
    (hi : offsetCheck f (a+2^k) k (w.map (·/radix^(2^k)))) : offsetCheck f a (k+1) w := by
  simp only [offsetCheck,Bool.and_eq_true]
  exact ⟨lo,hi⟩

open Lean Meta Elab Command in
private def pairExpr (p : Pair) := mkApp2 (mkConst ``Pair.mk) (mkNatLit p.a) (mkNatLit p.b)

open Lean Meta Elab Command in
private def offsetsExpr (w : Offsets) : MetaM Expr := do
  let banks ← mkListLit (mkConst ``Pair) (w.old.map pairExpr)
  return mkApp2 (mkConst ``Offsets.mk) banks (pairExpr w.next)

open Lean Meta Elab Command in
private partial def proveOffset (tag : Name) (f : Expr) (a k : ℕ) (w : Offsets) : TermElabM Expr := do
  let we ← offsetsExpr w
  let n := Name.str tag s!"a{a}k{k}"
  let ty := mkApp4 (mkConst ``offsetCheck) f (mkNatLit a) (mkNatLit k) we
  let ty ← mkEq ty (mkConst ``Bool.true)
  let value ← if k≤9 then
    mkEqRefl (mkConst ``Bool.true)
  else do
    let j:=k-1
    let m:=2^j
    let d:=radix^m
    let l ← proveOffset tag f a j (w.map (·%d))
    let r ← proveOffset tag f (a+m) j (w.map (·/d))
    pure (mkAppN (mkConst ``offset_join) #[f,mkNatLit a,mkNatLit j,we,l,r])
  addDecl (.thmDecl {name:=n,type:=ty,value,levelParams:=[]})
  return mkConst n

open Lean Meta Elab Command in
private def readPair (name : Name) : TermElabM Pair := do
  let ci ← getConstInfo name
  let some e := ci.value? | throwError "expected a concrete pair"
  let #[a,b] := e.getAppArgs | throwError "expected a pair"
  let some v ← getNatValue? a | throwError "expected literal positive lane"
  let some w ← getNatValue? b | throwError "expected literal negative lane"
  return ⟨v,w⟩

open Lean Meta Elab Command in
/-- Produce independently kernel-checked 512-cell subtrees and join them
to cover a complete stage. The score and order are checked by staged_agree. -/
elab "certifyStage% " tag:ident " (" group:ident ", " old:ident ", " new:ident
    ")" " [" top:num ", " v:num ", " m:num "]" : command => liftTermElabM do
  let g ← resolveGlobalConstNoOverload group
  let o ← resolveGlobalConstNoOverload old
  let t ← resolveGlobalConstNoOverload new
  let name := (← getCurrNamespace) ++ tag.getId
  let h:=top.getNat
  let depth:=(h+1).log2+1
  let f:=mkApp3 (mkConst ``stagedCheck) (mkConst ``Grid.Q) (mkNatLit h) (mkConst g)
  let w:=offsetInput v.getNat m.getNat (← readPair o) (← readPair t)
  let main ← proveOffset name f 0 depth w
  let arg:=mkApp4 (mkConst ``offsetInput) (mkNatLit v.getNat) (mkNatLit m.getNat) (mkConst o) (mkConst t)
  let ty ← mkEq (mkApp4 (mkConst ``offsetCheck) f (mkNatLit 0) (mkNatLit depth) arg) (mkConst ``Bool.true)
  addDecl (.thmDecl {name,type:=ty,value:=main,levelParams:=[]})

end LegendreP2.FiniteSieve.Packed
