import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9TerminalNumbers1131
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff457
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1142. -/

namespace OppermannP2.D9Terminal.H1142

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

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff457.output

private def lowerLane : ℕ := packedLowerTail% physical, 4934
private def topLane : ℕ := packedUpperTail% physical, 7083

def rough (h : ℕ) : ℕ := roughRead lowerLane 4934 h
def top (h : ℕ) : ℕ := topRead topLane 7083 h 2230 537

theorem rough_checked {h : ℕ} (last : h<1144) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1144) :
    (∑ i∈Ico 537 558,markedBitWords (expandQuarter physical) (offset h) 457 2230 i) ≤ top h :=
  top_le (start:=7083) (by rfl) (by unfold offset; omega) (by decide)

abbrev level := OppermannP2.D9Terminal.H1131.level
noncomputable abbrev snapshot := OppermannP2.D9Terminal.H1131.snapshot
noncomputable abbrev harmonic := OppermannP2.D9Terminal.H1131.harmonic
theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 457=some snapshot :=
  OppermannP2.D9Terminal.H1131.snapshot_checked
theorem level_fit (i : ℕ) : level i<levels := OppermannP2.D9Terminal.H1131.level_fit i
theorem harmonic_exact : (∑ i∈Ico 114 537,harmonic i)=8315952704961 :=
  OppermannP2.D9Terminal.H1131.harmonic_exact

def spatialLimit (h : ℕ) : ℕ := 86877730654

theorem positive_height {h : ℕ} (first : 1142≤ h) (last : h<1144) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2230/scale:ℕ):ℤ) -
      ((8315952704961+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 457 scale+156521987436 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1142