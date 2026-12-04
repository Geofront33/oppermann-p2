module

public import LegendreP2.NestedModelTransfer
public import LegendreP2.NestedCoefficientData
public meta import LegendreP2.NestedCoefficientData
public meta import LegendreP2.NestedModelTransfer

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.NestedModelRatios
open CompletePrimes NestedSupportCount NestedElementary NestedModelTransfer NestedBucketCounts

def checkPair (f : Bool → Bool → Bool → ℕ → ℕ) (t : Table) (u e : Bool) (s : ℕ) :=
  decide (f u false e s = NestedModelTransfer.atCell t u false e s ∧
    f u true e s = NestedModelTransfer.atCell t u true e s)

def agreesAt (f : Bool → Bool → Bool → ℕ → ℕ) (t : Table) (s : ℕ) :=
  if s<433 then checkPair f t false false s && checkPair f t false true s &&
    checkPair f t true false s && checkPair f t true true s else true

private theorem each {f : ℕ → Bool} {k a i : ℕ} (hc : checkCells f k a) (hl : a ≤ i)
    (hi : i < a+2^k) : f i := by
  induction k generalizing a with
  | zero =>
    have hn : a=i := by norm_num at hi; omega
    subst i
    exact hc
  | succ k ih =>
    change (checkCells f k a && checkCells f k (a+2^k))=true at hc
    obtain ⟨le,ri⟩ := Bool.and_eq_true_iff.mp hc
    by_cases small : i<a+2^k
    · exact ih le hl small
    · exact ih ri (by omega) (by rw [pow_succ,Nat.mul_two] at hi; omega)

private theorem checked {f : Bool → Bool → Bool → ℕ → ℕ} {t : Table}
    (h : checkCells (agreesAt f t) 9 0) (u b e : Bool) (s : ℕ) (hs : s<433) :
    f u b e s=NestedModelTransfer.atCell t u b e s := by
  have hw := each h (Nat.zero_le s) (by norm_num; omega)
  simp only [agreesAt,if_pos hs,Bool.and_eq_true,checkPair,decide_eq_true_eq] at hw
  cases u <;> cases b <;> cases e <;> tauto

def initial (_ _ e : Bool) (_ : ℕ) : ℕ := if e then 0 else Q

theorem base {t : Table} (h : checkCells (agreesAt initial t) 9 0) : fits 0 t := by
  intro b e s hs
  rw [←checked h false b e s hs,←checked h true b e s hs]
  cases e <;> simp [weighted,initial]

theorem advance {q d : ℕ} {p : Poly} {t u : Table} (hq : q<87) (hd : degree q=d)
    (hp : row q=p) (hold : fits q t) (h : checkCells (agreesAt (boundCell (q+1) d p t) u) 9 0) :
    fits (q+1) u := by
  have he := coefficients hq
  rw [hd,hp] at he
  have hl : min (bucket (q+1)).card (432/(q+1))=d := by rw [verified q hq]; exact hd
  intro b e s hs
  rw [←checked h false b e s hs,←checked h true b e s hs]
  exact step_sound q d t p hl he hold b e s

private def packRow (f : Bool → ℕ → ℕ) : Row := Id.run do
  let mut lo := 0
  let mut hi := 0
  for s in [:433] do
    lo := lo + (f false s <<< (96*s))
    hi := hi + (f true s <<< (96*s))
  return ⟨lo,hi⟩

private def pack (f : Bool → Bool → Bool → ℕ → ℕ) : Table :=
  ⟨packRow (fun b => f false b false),packRow (fun b => f false b true),
    packRow (fun b => f true b false), packRow (fun b => f true b true)⟩

open Lean in
private def tableExpr (t : Table) : Expr :=
  let r (p : Row) := mkApp2 (mkConst ``Row.mk) (mkNatLit p.low) (mkNatLit p.high)
  mkApp4 (mkConst ``Table.mk) (r t.lowerEven) (r t.lowerOdd) (r t.upperEven) (r t.upperOdd)

open Lean Meta Elab Term in
private def polyExpr (p : Poly) : TermElabM Expr := do
  let nat := Lean.mkConst ``Nat
  mkAppM ``Prod.mk #[←mkListLit nat (p.1.map mkNatLit),←mkListLit nat (p.2.map mkNatLit)]

open Lean Meta Elab Command in
elab "certifyNestedModels%" : command => liftTermElabM do
  let mut t := pack initial
  let mut prev := mkApp2 (mkConst ``base) (tableExpr t) (←mkEqRefl (mkConst ``Bool.true))
  for q in [:87] do
    let d := degree q
    let p := row q
    let u := pack (boundCell (q+1) d p t)
    let pe ← polyExpr p
    let name := Name.str (Name.str ``fits "checked") s!"s{q+1}"
    let ht ← mkDecideProof (←mkAppM ``LT.lt #[mkNatLit q,mkNatLit 87])
    let proof := mkAppN (mkConst ``advance) #[mkNatLit q,mkNatLit d,pe,tableExpr t,tableExpr u,
      ht,←mkEqRefl (mkNatLit d),←mkEqRefl pe,prev,←mkEqRefl (mkConst ``Bool.true)]
    let type := mkApp2 (mkConst ``fits) (mkNatLit (q+1)) (tableExpr u)
    addDecl (.thmDecl {name,type,value:=proof,levelParams:=[]})
    t := u
    prev := mkConst name

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
certifyNestedModels%

open Lean Elab Term in
elab "finalNestedModel%" : term => pure (mkConst (Name.str (Name.str ``fits "checked") "s87"))

end LegendreP2.NestedModelRatios
