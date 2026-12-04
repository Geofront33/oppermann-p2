import OppermannP2.InitialCertificate.FrontierProducts
import OppermannP2.InitialCertificate.SegmentPrimes

namespace OppermannP2.InitialCertificate.SegmentPrimes

open LegendreP2.CompletePrimes LegendreP2.FiniteCheck LegendreP2.Initial
open OppermannP2.InitialCertificate.Primorial (product product_members product_split)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 9000000
set_option compiler.relaxedMetaCheck true

open Lean Elab Term in
elab "upperSieveBits%" : term => pure (LegendreP2.ProofNumeral.encode upperSieve)

def rightBitmap : ℕ := upperSieveBits%

private theorem rightBitmap_checked : upperSieve = rightBitmap := by decide +kernel

private theorem rightBitmap_spec {i : ℕ} (hi : i < limit) :
    rightBitmap.testBit i = true ↔ (limit + i).Prime := rightBitmap_checked ▸ upperSieve_prime hi

open Lean Meta Elab Command in
private partial def checkSegmentProduct (k start m : ℕ) : TermElabM (Expr × Expr × Expr) := do
  let name := Name.str (Name.str ``product "checkedSegment") s!"k{k}a{start}"
  let valueName := name ++ `value
  let bitmap := LegendreP2.ProofNumeral.encodeWith m 4096 LegendreP2.ProofNumeral.fingerprintedLeaf
  let (value, proof) ← if k ≤ 11 || m = 0 then do
    let value := LegendreP2.ProofNumeral.encode (product k start m) 4096
    pure (value, ← mkEqRefl value)
  else do
    let width := 2 ^ (k - 1)
    let mid := start + width
    let (ml, left, hl) ← checkSegmentProduct (k - 1) start (m % 2 ^ width)
    let (mr, right, hr) ← checkSegmentProduct (k - 1) mid (m >>> width)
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
elab "certifySegmentProduct%" : command => liftTermElabM do
  let _ ← checkSegmentProduct 22 limit rightBitmap

certifySegmentProduct%

open Lean Elab Term in
elab "segmentValue%" : term =>
  return mkConst (Name.str (Name.str ``product "checkedSegment") s!"k22a{limit}" ++ `value)

open Lean Elab Term in
elab "segmentIdentity%" : term =>
  return mkConst (Name.str (Name.str ``product "checkedSegment") s!"k22a{limit}")

noncomputable def factorProduct : ℕ := (primorialValue% 22) * segmentValue%

private theorem factorProduct_dvd {p : ℕ} (hp : p.Prime) (hlt : p < 2 ^ 23) : p ∣ factorProduct := by
  unfold factorProduct
  by_cases h : p < limit
  · apply dvd_mul_of_dvd_left _ _
    have identity : product 22 0 (bits % 2 ^ (2 ^ 22)) = primorialValue% 22 := primorialIdentity% 22
    rw [← identity, product_members]
    apply List.dvd_prod
    have bound : p < 2 ^ 22 := h
    apply (mem_members ..).mpr
    refine ⟨Nat.zero_le _, bound, ?_⟩
    simp only [Nat.sub_zero, Nat.testBit_mod_two_pow, bound, decide_true, Bool.true_and]
    exact (bits_spec h).mpr hp
  · apply dvd_mul_of_dvd_right _ _
    have identity : product 22 limit rightBitmap = segmentValue% := segmentIdentity%
    rw [← identity, product_members]
    apply List.dvd_prod
    have hlo : limit ≤ p := Nat.le_of_not_gt h
    have hi : p < limit + 2 ^ 22 := hlt
    have sub : p - limit < limit := by unfold limit at hi ⊢; omega
    have bit := (rightBitmap_spec sub).mpr (by simpa only [Nat.add_sub_of_le hlo, Nat.add_comm] using hp)
    apply (mem_members ..).mpr
    exact ⟨hlo, hi, bit⟩

/-- A window whose candidate anchors have square roots below 2^23. -/
theorem verify_window_upper (lo hi gap : ℕ) (tree : GapTree) (inverse : ℕ)
    (hg : 2 ≤ gap) (lim : (hi + gap).sqrt < 2 ^ 23) (valid : tree.covers gap lo hi = true)
    (coprime : (factorProduct * inverse) % tree.product gap lo = 1) : PrimeWindow lo hi gap := by
  intro t hlo hhi
  by_cases hzero : t = 0
  · exact ⟨2, Nat.prime_two, by omega, by omega⟩
  obtain ⟨q, hqlo, hqhi, hqdiv⟩ := tree.sound (by omega) lo hi valid t hlo hhi
  refine ⟨q, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, hqlo, hqhi⟩
  intro d hd hdlim hdq
  have hdpos : 0 < d := by omega
  have hdp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hds : d.minFac < 2 ^ 23 := (Nat.minFac_le hdpos).trans_lt
    (hdlim.trans_lt ((Nat.sqrt_le_sqrt (by omega : q ≤ hi + gap)).trans_lt lim))
  have hprod := factorProduct_dvd hdp hds
  have hanchors := (Nat.minFac_dvd d).trans (hdq.trans hqdiv)
  have hone := (Nat.dvd_mod_iff hanchors).mpr (dvd_mul_of_dvd_left hprod inverse)
  rw [coprime] at hone
  exact hdp.not_dvd_one hone

end OppermannP2.InitialCertificate.SegmentPrimes
