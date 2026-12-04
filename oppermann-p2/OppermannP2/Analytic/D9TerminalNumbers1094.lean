import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9TerminalNumbers1085
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff438
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1094. -/

namespace OppermannP2.D9Terminal.H1094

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

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff438.output

private def lowerLane : ℕ := packedLowerTail% physical, 5030
private def topLane : ℕ := packedUpperTail% physical, 7087

def rough (h : ℕ) : ℕ := roughRead lowerLane 5030 h
def top (h : ℕ) : ℕ := topRead topLane 7087 h 2138 514

theorem rough_checked {h : ℕ} (last : h<1096) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1096) :
    (∑ i∈Ico 514 535,markedBitWords (expandQuarter physical) (offset h) 438 2138 i) ≤ top h :=
  top_le (start:=7087) (by rfl) (by unfold offset; omega) (by decide)

abbrev level := OppermannP2.D9Terminal.H1085.level
noncomputable abbrev snapshot := OppermannP2.D9Terminal.H1085.snapshot
noncomputable abbrev harmonic := OppermannP2.D9Terminal.H1085.harmonic
theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 438=some snapshot :=
  OppermannP2.D9Terminal.H1085.snapshot_checked
theorem level_fit (i : ℕ) : level i<levels := OppermannP2.D9Terminal.H1085.level_fit i
theorem harmonic_exact : (∑ i∈Ico 109 514,harmonic i)=8312709290108 :=
  OppermannP2.D9Terminal.H1085.harmonic_exact

def spatialLimit (h : ℕ) : ℕ := 90256620705

theorem positive_height {h : ℕ} (first : 1094≤ h) (last : h<1096) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2138/scale:ℕ):ℤ) -
      ((8312709290108+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 438 scale+155539606152 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1094