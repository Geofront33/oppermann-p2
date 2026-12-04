import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9TerminalNumbers1119
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff452
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1129. -/

namespace OppermannP2.D9Terminal.H1129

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

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff452.output

private def lowerLane : ℕ := packedLowerTail% physical, 4960
private def topLane : ℕ := packedUpperTail% physical, 7085

def rough (h : ℕ) : ℕ := roughRead lowerLane 4960 h
def top (h : ℕ) : ℕ := topRead topLane 7085 h 2206 531

theorem rough_checked {h : ℕ} (last : h<1131) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1131) :
    (∑ i∈Ico 531 552,markedBitWords (expandQuarter physical) (offset h) 452 2206 i) ≤ top h :=
  top_le (start:=7085) (by rfl) (by unfold offset; omega) (by decide)

abbrev level := OppermannP2.D9Terminal.H1119.level
noncomputable abbrev snapshot := OppermannP2.D9Terminal.H1119.snapshot
noncomputable abbrev harmonic := OppermannP2.D9Terminal.H1119.harmonic
theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 452=some snapshot :=
  OppermannP2.D9Terminal.H1119.snapshot_checked
theorem level_fit (i : ℕ) : level i<levels := OppermannP2.D9Terminal.H1119.level_fit i
theorem harmonic_exact : (∑ i∈Ico 113 531,harmonic i)=8315470663278 :=
  OppermannP2.D9Terminal.H1119.harmonic_exact

def spatialLimit (h : ℕ) : ℕ := 87583473600

theorem positive_height {h : ℕ} (first : 1129≤ h) (last : h<1131) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2206/scale:ℕ):ℤ) -
      ((8315470663278+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 452 scale+155723436096 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1129