import LegendreP2.CompletePrimeCounts
import LegendreP2.Initial

namespace OppermannP2.InitialCertificate.Primorial

open LegendreP2.CompletePrimes LegendreP2.Initial LegendreP2.FiniteCheck

/-- The product of the selected integers, evaluated by splitting the bitmap. -/
def product : ℕ → ℕ → ℕ → ℕ
  | 0, a, m => if m.testBit 0 then a else 1
  | k + 1, a, m => if m = 0 then 1 else
      let width := 2 ^ k
      product k a (m % 2 ^ width) * product k (a + width) (m >>> width)

theorem product_members (k a m : ℕ) : product k a m = (members k a m).prod := by
  induction k generalizing a m with
  | zero => rw [product, members]; split <;> simp
  | succ k ih => rw [product, members]; split <;> simp [List.prod_append, ih]

theorem product_split {k a m mid mₗ mᵣ left right : ℕ} (hnz : m ≠ 0)
    (hmid : a + 2 ^ k = mid) (hₗ : m % 2 ^ (2 ^ k) = mₗ) (hᵣ : m >>> (2 ^ k) = mᵣ)
    (hl : product k a mₗ = left) (hr : product k mid mᵣ = right) :
    product (k + 1) a m = left * right := by
  rw [product, ite_eq_right hnz]
  dsimp only
  rw [hmid, hₗ, hᵣ, hl, hr]

private theorem prime_dvd_product {k p : ℕ} (hk : k ≤ 22) (hp : p.Prime)
    (hlt : p < 2 ^ k) : p ∣ product k 0 (bits % 2 ^ (2 ^ k)) := by
  rw [product_members]
  apply List.dvd_prod
  rw [mem_members]
  have ht : p < limit := hlt.trans_le (Nat.pow_le_pow_right (by decide) hk)
  simp [hlt, (bits_spec ht).mpr hp]

theorem verify_window (lo hi gap k F : ℕ) (tree : GapTree) (inverse : ℕ)
    (identity : product k 0 (bits % 2 ^ (2 ^ k)) = F) (hk : k ≤ 22)
    (hg : 2 ≤ gap) (lim : (hi + gap).sqrt < 2 ^ k) (valid : tree.covers gap lo hi = true)
    (coprime : (F * inverse) % tree.product gap lo = 1) : PrimeWindow lo hi gap := by
  intro t hlo hhi
  by_cases hzero : t = 0
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  obtain ⟨q, hqlo, hqhi, hqdiv⟩ := tree.sound (by omega) lo hi valid t hlo hhi
  refine ⟨q, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, hqlo, hqhi⟩
  intro d hd hdlim hdq
  have hdpos : 0 < d := by omega
  have hdp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hds : d.minFac < 2 ^ k := (Nat.minFac_le hdpos).trans_lt
    (hdlim.trans_lt ((Nat.sqrt_le_sqrt (by omega : q ≤ hi + gap)).trans_lt lim))
  have hprod : d.minFac ∣ F := identity ▸ prime_dvd_product hk hdp hds
  have hanchors := (Nat.minFac_dvd d).trans (hdq.trans hqdiv)
  have hone := (Nat.dvd_mod_iff hanchors).mpr (dvd_mul_of_dvd_left hprod inverse)
  rw [coprime] at hone
  exact hdp.not_dvd_one hone

set_option compiler.relaxedMetaCheck true

open Lean Meta Elab Command in
private partial def checkProduct (k start m : ℕ) : TermElabM (Expr × Expr × Expr) := do
  let name := Name.str (Name.str ``product "checked") s!"k{k}a{start}"
  let valueName := name ++ `value
  let bitmap := LegendreP2.ProofNumeral.encodeWith m 4096 LegendreP2.ProofNumeral.fingerprintedLeaf
  if (← getEnv).contains name then
    return (bitmap, mkConst valueName, mkConst name)
  let (value, proof) ← if k ≤ 11 || m = 0 then do
    let value := LegendreP2.ProofNumeral.encode (product k start m) 4096
    pure (value, ← mkEqRefl value)
  else do
    let width := 2 ^ (k - 1)
    let mid := start + width
    let (ml, left, hl) ← checkProduct (k - 1) start (m % 2 ^ width)
    let (mr, right, hr) ← checkProduct (k - 1) mid (m >>> width)
    let nonzero ← mkDecideProof (← mkAppM ``Ne #[bitmap, mkNatLit 0])
    let value := mkApp2 (mkConst ``Nat.mul) left right
    let proof := mkAppN (mkConst ``product_split) #[mkNatLit (k - 1), mkNatLit start, bitmap,
      mkNatLit mid, ml, mr, left, right, nonzero, ← mkEqRefl (mkNatLit mid), ← mkEqRefl ml,
      ← mkEqRefl mr, hl, hr]
    pure (value, proof)
  addDecl (forceExpose := true) (.defnDecl {
    name := valueName, type := mkConst ``Nat, value, levelParams := [],
    hints := .regular 1, safety := .safe })
  let ref := mkConst valueName
  let type ← mkEq (mkApp3 (mkConst ``product) (mkNatLit k) (mkNatLit start) bitmap) ref
  addDecl (.thmDecl { name, type, value := proof, levelParams := [] })
  return (bitmap, ref, mkConst name)

open Lean Elab Command in
elab "certifyPrimorial% " exponent:num : command => liftTermElabM do
  let k := exponent.getNat
  if k > 22 then throwError "the checked bitmap ends at 2^22"
  let _ ← checkProduct k 0 (bits % 2 ^ (2 ^ k))

open Lean Elab Term in
elab "primorialValue% " exponent:num : term => do
  let name := Name.str (Name.str ``product "checked") s!"k{exponent.getNat}a0"
  let _ ← getConstInfo name
  return mkConst (name ++ `value)

open Lean Elab Term in
elab "primorialIdentity% " exponent:num : term => do
  let name := Name.str (Name.str ``product "checked") s!"k{exponent.getNat}a0"
  let _ ← getConstInfo name
  return mkConst name

end OppermannP2.InitialCertificate.Primorial
