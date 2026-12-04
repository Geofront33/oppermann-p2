import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9TerminalNumbers1096
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff443
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1106. -/

namespace OppermannP2.D9Terminal.H1106

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (scale)
open HalfTable.Packed (expandQuarter lane)
open HalfTable.Packed.HighReadout
open Rosser.Groups.VectorWords (Words)
open LegendreP2.FiniteSieve.SimdWords (drop)
open ScoredSieve.Model (levels)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff443.output

private def lowerLane : ℕ := packedLowerTail% physical, 5006
private def topLane : ℕ := packedUpperTail% physical, 7083

def rough (h : ℕ) : ℕ := roughRead lowerLane 5006 h
def top (h : ℕ) : ℕ := topRead topLane 7083 h 2160 519

theorem rough_checked {h : ℕ} (last : h<1108) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1108) :
    (∑ i∈Ico 519 540,markedBitWords (expandQuarter physical) (offset h) 443 2160 i) ≤ top h :=
  top_le (start:=7083) (by rfl) (by unfold offset; omega) (by decide)

abbrev level := OppermannP2.D9Terminal.H1096.level
noncomputable abbrev snapshot := OppermannP2.D9Terminal.H1096.snapshot
noncomputable abbrev harmonic := OppermannP2.D9Terminal.H1096.harmonic
theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 443=some snapshot :=
  OppermannP2.D9Terminal.H1096.snapshot_checked
theorem level_fit (i : ℕ) : level i<levels := OppermannP2.D9Terminal.H1096.level_fit i
theorem harmonic_exact : (∑ i∈Ico 110 519,harmonic i)=8307533235977 :=
  OppermannP2.D9Terminal.H1096.harmonic_exact

def spatialLimit (h : ℕ) : ℕ := 88825267632

theorem positive_height {h : ℕ} (first : 1106≤ h) (last : h<1108) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2160/scale:ℕ):ℤ) -
      ((8307533235977+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 443 scale+155095703204 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1106