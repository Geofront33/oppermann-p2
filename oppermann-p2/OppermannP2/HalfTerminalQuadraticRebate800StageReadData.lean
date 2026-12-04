import OppermannP2.HalfTerminalQuadraticRebate800StageReads

/-! Address the existing tail-route tape by its sieve stage. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800StageReads

open Lean Elab Term
open Rebate800RightEndpoints (BandColumn)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

elab "rebate800StageRanges%" : term => do
  let path := "data/handoff-2026-12-03/quadratic/bridge-to-d9/rebate800-phase/ordinary-two/common-tail-runs.bin"
  let data ← IO.FS.readBinFile path
  unless data.size=6*2456 do throwError "unexpected size for the shared tail routes"
  let read (p : ℕ) := data[p]!.toNat+256*data[p+1]!.toNat
  let mut board : Array (Array (List (ℕ × ℕ × ℕ))) := Array.replicate 74 (Array.replicate 32 [])
  let mut lo := 0
  for j in [:2456] do
    let hi := read (6*j)
    let slot := read (6*j+2)
    let offset := read (6*j+4)
    unless lo<hi && slot≤Rebate800Schedule.count do throwError "invalid route rectangle at {j}"
    board := board.modify (slot/32) fun page => page.modify (slot%32) (fun entries => (lo,hi,offset)::entries)
    lo := hi
  return toExpr board

private def bank : Array (Array (List (ℕ × ℕ × ℕ))) := rebate800StageRanges%

def tailAt (slot : ℕ) : List Range :=
  (((bank[slot/32]?.getD #[])[slot%32]?).getD []).map fun ⟨lo,hi,offset⟩ => ⟨lo,hi,offset⟩

theorem routing_checked : checkRouting tailAt = true := by decide +kernel

def headAt (start : ℕ) (columns : List BandColumn) (k : ℕ) : BandColumn :=
  if start≤k then (columns[k-start]?).getD ⟨0,0⟩ else ⟨0,0⟩

#print axioms routing_checked

end OppermannP2.HalfTerminalQuadratic.Rebate800StageReads
