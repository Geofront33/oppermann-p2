import OppermannP2.Analytic.EulerVolumeUpperCore

/-! Once-only upper Euler product scan of the checked bitmap. -/

namespace OppermannP2.EulerVolumeUpper

open LegendreP2.CompletePrimes
open VolumeBase (Bounds scan)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 9000000

open Lean Elab Command Meta in
private def pairExpr (p : Bounds) : TermElabM Expr := mkAppM ``Prod.mk #[mkNatLit p.1,mkNatLit p.2]

open Lean Elab Command Meta in
private def proofOfScan (k a m : ℕ) (start : Bounds) : TermElabM (Bounds × Expr) := do
  let shared := Name.str (Name.str ``scan "checked") s!"a{a}k{k}"
  if let some info := (← getEnv).find? shared then
    let some (_,_,rhs) := info.type.eq? | throwError "expected a shared product equality"
    let some lower ← getNatValue? (← whnf (← mkAppM ``Prod.fst #[rhs]))
      | throwError "expected a shared lower product word at {a}, exponent {k}"
    let some upper ← getNatValue? (← whnf (← mkAppM ``Prod.snd #[rhs]))
      | throwError "expected a shared upper product word at {a}, exponent {k}"
    return ((lower,upper),mkConst shared)
  if k > 11 then throwError "missing shared product for {a}, exponent {k}"
  let finish := scan k a m start
  let lhs := mkApp4 (mkConst ``scan) (mkNatLit k) (mkNatLit a) (mkNatLit m) (← pairExpr start)
  let rhs ← pairExpr finish
  let name := Name.str (Name.str ``Checked "scan") s!"a{a}k{k}"
  addDecl (.thmDecl {name,type := ← mkEq lhs rhs,value := ← mkEqRefl rhs,levelParams := []})
  return (finish,mkConst name)

open Lean Elab Command Meta in
private def checkedLog (endpoint : ℕ) : TermElabM (ℕ × ℕ × Expr) := do
  let e := endpoint.log2
  let w := ((logScale:ℚ)*logUpperRational endpoint e).ceil.toNat + 1
  let proof ← mkDecideProof (mkApp3 (mkConst ``LogCheck) (mkNatLit endpoint) (mkNatLit e) (mkNatLit w))
  return (e,w,proof)

open Lean Elab Command Meta in
private partial def checkVolume (k a m : ℕ) (start : Bounds) : TermElabM (Bounds × Expr) := do
  let width := 2^k
  let (finish,proof) ← if k > 0 && a < 128*width then do
    let hk := k-1
    let split := 2^hk
    let (mid,left) ← checkVolume hk a (m%2^split) start
    let (finish,right) ← checkVolume hk (a+split) (m >>> split) mid
    let proof := mkAppN (mkConst ``checked_join) #[mkNatLit hk,mkNatLit a,mkNatLit m,
      ← pairExpr start,← pairExpr mid,← pairExpr finish,left,right]
    pure (finish,proof)
  else do
    let (finish,replay) ← proofOfScan k a m start
    let args := #[mkNatLit a,mkNatLit m,← pairExpr start,← pairExpr finish]
    if a+width < 3 then
      let h ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit (a+width),mkNatLit 3])
      pure (finish,mkAppN (mkConst ``checked_empty) (#[mkNatLit k] ++ args ++ #[h,replay]))
    else
      let (e,w,hlog) ← checkedLog (a+width)
      let upper := if k=0 then finish.2 else start.2
      let hword ← mkDecideProof (mkApp2 (mkConst ``WordCheck) (mkNatLit upper) (mkNatLit w))
      let method := if k=0 then ``checked_unit else ``checked_cell
      let firstArgs := if k=0 then #[] else #[mkNatLit k]
      let proof := mkAppN (mkConst method) (firstArgs ++ args ++ #[mkNatLit e,mkNatLit w,replay,hlog,hword])
      pure (finish,proof)
  let name := Name.str (Name.str ``Checked "proof") s!"a{a}k{k}"
  let type := mkAppN (mkConst ``Checked) #[mkNatLit k,mkNatLit a,mkNatLit m,
    ← pairExpr start,← pairExpr finish]
  addDecl (.thmDecl {name,type,value := proof,levelParams := []})
  return (finish,mkConst name)

open Lean Elab Command in
elab "checkEulerVolume" : command => liftTermElabM do
  let (finish,_) ← checkVolume 22 0 (bits%2^limit) (productScale,productScale)
  unless finish.2 = 42447883615155861 do throwError "unexpected terminal product word {finish.2}"

checkEulerVolume

private theorem root_mask : Mask 22 0 (bits%2^limit) := by
  intro p _ hp
  simp only [Nat.sub_zero, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
  have h : p < limit := by exact hp
  exact (and_iff_right h).trans (bits_spec h)

private theorem at_zero : Volume.sieveVolume 0 = 1 := by
  simp [Volume.sieveVolume, Volume.sievePrimes, LegendreP2.BlockSieve.V]

theorem finite_and_anchor :
    (productScale:ℝ)*Volume.sieveVolume ((2:ℝ)^22) ≤ 42447883615155861 ∧
    ∀ x : ℝ, 3 ≤ x → x ≤ (2:ℝ)^22 → Volume.sieveVolume x * (Real.log x+1/2000) < 281/500 := by
  have h := Checked.proof.a0k22 root_mask (by norm_num [at_zero,productScale])
  have endpointCast : ((0+2^22:ℕ):ℝ) = (2:ℝ)^22 := by norm_num
  rw [endpointCast] at h
  refine ⟨h.1,fun x low high => h.2 x low ?_ high⟩
  norm_num
  linarith only [low]

#print axioms finite_and_anchor

end OppermannP2.EulerVolumeUpper
