import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9TerminalNumbers1144
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff462
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1154. -/

namespace OppermannP2.D9Terminal.H1154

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

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff462.output

private def lowerLane : ℕ := packedLowerTail% physical, 4910
private def topLane : ℕ := packedUpperTail% physical, 7083

def rough (h : ℕ) : ℕ := roughRead lowerLane 4910 h
def top (h : ℕ) : ℕ := topRead topLane 7083 h 2254 543

theorem rough_checked {h : ℕ} (last : h<1156) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1156) :
    (∑ i∈Ico 543 564,markedBitWords (expandQuarter physical) (offset h) 462 2254 i) ≤ top h :=
  top_le (start:=7083) (by rfl) (by unfold offset; omega) (by decide)

abbrev level := OppermannP2.D9Terminal.H1144.level
noncomputable abbrev snapshot := OppermannP2.D9Terminal.H1144.snapshot
noncomputable abbrev harmonic := OppermannP2.D9Terminal.H1144.harmonic
theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 462=some snapshot :=
  OppermannP2.D9Terminal.H1144.snapshot_checked
theorem level_fit (i : ℕ) : level i<levels := OppermannP2.D9Terminal.H1144.level_fit i
theorem harmonic_exact : (∑ i∈Ico 115 543,harmonic i)=8316534437847 :=
  OppermannP2.D9Terminal.H1144.harmonic_exact

def spatialLimit (h : ℕ) : ℕ := 85943976848

theorem positive_height {h : ℕ} (first : 1154≤ h) (last : h<1156) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2254/scale:ℕ):ℤ) -
      ((8316534437847+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 462 scale+155757973115 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1154