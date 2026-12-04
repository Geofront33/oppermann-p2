import OppermannP2.Analytic.FinalStock64Reduction
import OppermannP2.Analytic.Stock64MiddleQuotes
import OppermannP2.Analytic.Stock64TailQuotesNarrow
import OppermannP2.HalfTerminalQuadraticStock64TailHardPlateauVerified

/-! After the common physical checks, only the grouped head sums remain. -/

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Lean Elab Term
open private cachedBase cachedBase_eq from OppermannP2.HalfTerminalQuadraticRebate800WideGeometry

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 45000

elab "stock64HeadCaps%" : term => do
  let some source := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing the stock64 target source directory"
  let file := source / "../../data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/affine-path-scout/stock64/head-affine192/head-budgets.tsv"
  let lines ← IO.FS.lines file
  unless lines.size = 99 do throwError "unexpected number of height rows"
  let caps ← lines.mapM fun line => do
    let some [_, _, _, _, _, _, cap, _] := (line.splitOn "\t").mapM String.toNat?
      | throwError "invalid stock64 head budget {line}"
    return mkRawNatLit cap
  Meta.mkArrayLit (mkConst ``Nat) caps.toList

private def headCaps : Array ℕ := stock64HeadCaps%

def fusedHeadCap (i : Fin 99) : ℕ := headCaps[i.val]!

private def cachedRoom (i : Fin 99) : Prop :=
  let r := rowAt i
  fusedHeadCap i+tailCap i+squareWord r.hi+1141307 ≤
    HalfJoint.grossWord (cachedBase r.lo) r.hi (r.hi-400)

private noncomputable instance (i : Fin 99) : Decidable (cachedRoom i) := by
  unfold cachedRoom
  infer_instance

private theorem fusedRoomChecked : ∀ i : Fin 99, cachedRoom i := by decide +kernel

theorem fusedReserve (i : Fin 99) :
    let r := rowAt i
    fusedHeadCap i+tailCap i+squareWord r.hi+1141307 ≤
      HalfJoint.grossWord (baseWord r.lo) r.hi (r.hi-400) := by
  simpa only [cachedRoom, cachedBase_eq] using fusedRoomChecked i

theorem target_of_fused_head_charge
    (head : ∀ i, headCharge (feesWith middleFee i) ≤ fusedHeadCap i) : Target := by
  apply target_of_stock_bands head _ middle_quotes
    (tail_quotes_of_prefix_and_hard stock64_prefixStageAnchor stockTailHardReadoutsPlateau)
  intro i
  have reserve := fusedReserve i
  dsimp only at reserve ⊢
  omega

#print axioms fusedReserve
#print axioms target_of_fused_head_charge

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
