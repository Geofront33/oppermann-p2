module

public import LegendreP2.CompletePrimeCounts
public import LegendreP2.BlockSieve
public import Mathlib.Algebra.Order.Floor.Div
public meta import LegendreP2.CompletePrimes

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.NestedSmallProduct
open CompletePrimes Finset
abbrev Bounds := ℕ × ℕ
def scale : ℕ := 2^90

def step (s : Bounds) (p : ℕ) : Bounds :=
  (s.1*(p-1)/p,(s.2*(p-1)+p-1)/p)

def scan : ℕ → ℕ → ℕ → Bounds → Bounds
  | 0,a,m,s => if m.testBit 0 then step s a else s
  | k+1,a,m,s => if m=0 then s else
    let w := 2^k
    scan k (a+w) (m >>> w) (scan k a (m%2^w) s)

theorem scan_list (k a m : ℕ) (s : Bounds) : scan k a m s = (members k a m).foldl step s := by
  induction k generalizing a m s with
  | zero => rw [scan,members]; split <;> simp
  | succ k ih => rw [scan,members]; split <;> simp [List.foldl_append,ih]

noncomputable def factor (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹

theorem step_bounds (s : Bounds) {p : ℕ} (hp : p.Prime) {t : ℝ} (hl : s.1 ≤ t) (hu : t ≤ s.2) :
    ((step s p).1:ℝ) ≤ t*factor p ∧ t*factor p ≤ ((step s p).2:ℝ) := by
  have h1 : 1 ≤ p := hp.one_lt.le
  have pos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hsub : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast h1)
  have eqn : t*factor p = t*((p:ℝ)-1)/p := by unfold factor; field_simp
  rw [eqn,le_div_iff₀ pos,div_le_iff₀ pos]
  constructor
  · calc
      _ ≤ ((s.1 * (p-1):ℕ):ℝ) := by exact_mod_cast Nat.div_mul_le_self (s.1*(p-1)) p
      _ = (s.1:ℝ)*((p:ℝ)-1) := by simp [Nat.cast_sub h1]
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hsub
  · have hround : s.2*(p-1) ≤ (step s p).2 * p := by
      rw [Nat.mul_comm ((step s p).2)]
      exact (ceilDiv_le_iff_le_mul hp.pos).mp (le_refl (s.2*(p-1) ⌈/⌉ p))
    calc
      _ ≤ (s.2:ℝ)*((p:ℝ)-1) := mul_le_mul_of_nonneg_right hu hsub
      _ = ((s.2*(p-1):ℕ):ℝ) := by simp [Nat.cast_sub h1]
      _ ≤ _ := by exact_mod_cast hround

theorem list_bounds (xs : List ℕ) (hx : ∀ p ∈ xs, p.Prime) (s : Bounds) (t : ℝ)
    (hl : s.1 ≤ t) (hu : t ≤ s.2) :
    ((xs.foldl step s).1:ℝ) ≤ t*(xs.map factor).prod ∧
    t*(xs.map factor).prod ≤ ((xs.foldl step s).2:ℝ) := by
  induction xs generalizing s t with
  | nil => simpa using And.intro hl hu
  | cons p xs ih =>
    have h := step_bounds s (hx p (by simp)) hl hu
    simpa [mul_assoc] using ih (fun q hq => hx q (by simp [hq])) (step s p) (t*factor p) h.1 h.2

theorem combine {k a m : ℕ} {st mid fin : Bounds} (h0 : m≠0)
    (hl : scan k a (m%2^(2^k)) st=mid) (hr : scan k (a+2^k) (m >>> 2^k) mid=fin) :
    scan (k+1) a m st=fin := by
  rw [scan,if_neg h0]
  dsimp only
  rw [hl,hr]

open Lean Elab Command Meta in
private def boundsExpr (p : Bounds) : TermElabM Expr := mkAppM ``Prod.mk #[mkNatLit p.1,mkNatLit p.2]

open Lean Elab Command Meta in
private partial def checkProduct (a k m : ℕ) (st : Bounds) : TermElabM (Bounds × Expr) := do
  let n := Name.str (Name.str ``scan "checked") s!"a{a}k{k}"
  let (v,proof) ← if k ≤ 11 || m=0 then do
    let v := scan k a m st
    pure (v,←mkEqRefl (←boundsExpr v))
  else do
    let w := 2^(k-1)
    let (mid,hl) ← checkProduct a (k-1) (m%2^w) st
    let (v,hr) ← checkProduct (a+w) (k-1) (m >>> w) mid
    let h0 ← mkDecideProof (←mkAppM ``Ne #[mkNatLit m,mkNatLit 0])
    pure (v,mkAppN (mkConst ``combine) #[mkNatLit (k-1),mkNatLit a,mkNatLit m,←boundsExpr st,
      ←boundsExpr mid,←boundsExpr v,h0,hl,hr])
  let type ← mkEq (mkApp4 (mkConst ``scan) (mkNatLit k) (mkNatLit a) (mkNatLit m) (←boundsExpr st))
    (←boundsExpr v)
  addDecl (.thmDecl {name := n,type,value := proof,levelParams := []})
  return (v,mkConst n)

open Lean Elab Command in
elab "checkNestedProduct%" : command => liftTermElabM do
  let _ ← checkProduct 0 22 (bits%2^smallLimit) (scale,scale)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
checkNestedProduct%

theorem from_product {m : ℕ} {v : Bounds} (hm : bits%2^smallLimit=m)
    (hc : scan 22 0 m (scale,scale)=v) : (primeList smallLimit).foldl step (scale,scale)=v := by
  change (members 22 0 (bits%2^smallLimit)).foldl step (scale,scale)=v
  rw [←scan_list,hm,hc]

open Lean Meta Elab Term in
elab "nestedProductIdentity%" : term => do
  let n := Name.str (Name.str ``scan "checked") "a0k22"
  let info ← getConstInfo n
  let some (_,lhs,v) := info.type.eq? | throwError "expected a product equality"
  let m := lhs.getAppArgs[2]!
  pure (mkAppN (mkConst ``from_product) #[m,v,←mkEqRefl m,mkConst n])

theorem computed : (primeList smallLimit).foldl step (scale,scale) =
    (46334460386902240876890637,46334460386902240877108459) := nestedProductIdentity%

theorem enclosure :
    46334460386902240876890637 ≤ (scale:ℝ)*BlockSieve.V (primeSet smallLimit) ∧
    (scale:ℝ)*BlockSieve.V (primeSet smallLimit) ≤ 46334460386902240877108459 := by
  have ht : smallLimit ≤ limit := by decide +kernel
  have hx (p) (hp : p ∈ primeList smallLimit) := ((primeList_spec ht p).mp hp).2
  have h := list_bounds (primeList smallLimit) hx (scale,scale) scale le_rfl le_rfl
  rw [computed] at h
  have he : ((primeList smallLimit).map factor).prod = BlockSieve.V (primeSet smallLimit) := by
    rw [←List.prod_toFinset factor (primeList_sorted _).nodup, primeList_set ht]
    rfl
  rw [he] at h
  exact_mod_cast h

end LegendreP2.NestedSmallProduct
