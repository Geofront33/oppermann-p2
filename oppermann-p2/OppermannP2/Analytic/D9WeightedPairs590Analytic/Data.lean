import OppermannP2.Analytic.D9TerminalAnalyticRefund
import OppermannP2.Analytic.D9TerminalAnalyticPairHigh
import OppermannP2.Analytic.AdaptiveD9CompactRows.All
import OppermannP2.Analytic.AdaptiveD9VariableReadouts
import OppermannP2.Analytic.AdaptiveD9VariableData
import OppermannP2.DyadicBandNoPairs

/-! The score-2360 analytic pair refund, reused throughout the band. -/

namespace OppermannP2.D9Terminal.H590Analytic

open Finset LegendreP2 SievePointwise
open AdaptiveD9VariableReadouts (at_index pairBox)
open AdaptiveD9CompactRows.All (pairBank)
open AdaptivePairRepriced (Choice)
open FineD9 (ledgerPairs primePairBit)
open HalfTable (scale halfTableVolume)
open DyadicPrimeMass (boundary)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

def pairData : Array Choice := d9VariablePairData% "data/d9-dual-quarter282/scouting/sharp-weighted/left-extension2360-analytic/pairs.tsv"

def checkedChoice (i : ℕ) : Prop :=
  let c := pairData[i]!
  if c.p≤66 then AdaptiveD9CompactPairBanks.Checked pairBank 2360 256 2361 1153 c
  else AnalyticPairHigh.Checked 2360 256 2361 1153 c

noncomputable instance (i : ℕ) : Decidable (checkedChoice i) := by
  dsimp [checkedChoice]
  split <;> infer_instance

end OppermannP2.D9Terminal.H590Analytic
