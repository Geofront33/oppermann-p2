import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9TerminalNumbers1074
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff434
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1083. -/

namespace OppermannP2.D9Terminal.H1083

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

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff434.output

private def lowerLane : ℕ := packedLowerTail% physical, 5052
private def topLane : ℕ := packedUpperTail% physical, 7085

def rough (h : ℕ) : ℕ := roughRead lowerLane 5052 h
def top (h : ℕ) : ℕ := topRead topLane 7085 h 2116 508

theorem rough_checked {h : ℕ} (last : h<1085) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1085) :
    (∑ i∈Ico 508 529,markedBitWords (expandQuarter physical) (offset h) 434 2116 i) ≤ top h :=
  top_le (start:=7085) (by rfl) (by unfold offset; omega) (by decide)

abbrev level := OppermannP2.D9Terminal.H1074.level
noncomputable abbrev snapshot := OppermannP2.D9Terminal.H1074.snapshot
noncomputable abbrev harmonic := OppermannP2.D9Terminal.H1074.harmonic
theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 434=some snapshot :=
  OppermannP2.D9Terminal.H1074.snapshot_checked
theorem level_fit (i : ℕ) : level i<levels := OppermannP2.D9Terminal.H1074.level_fit i
theorem harmonic_exact : (∑ i∈Ico 108 508,harmonic i)=8305102903029 :=
  OppermannP2.D9Terminal.H1074.harmonic_exact

def spatialLimit (h : ℕ) : ℕ := 90778486343

theorem positive_height {h : ℕ} (first : 1083≤ h) (last : h<1085) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2116/scale:ℕ):ℤ) -
      ((8305102903029+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 434 scale+154017719065 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1083