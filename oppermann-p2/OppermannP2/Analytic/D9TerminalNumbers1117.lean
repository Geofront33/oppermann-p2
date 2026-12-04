import OppermannP2.Analytic.D9TerminalReadouts
import OppermannP2.Analytic.D9TerminalWords
import OppermannP2.Analytic.D9TerminalNumbers1108
import OppermannP2.HalfTableHighD3Stages.TerminalCutoff447
import LegendreP2.ProofNumeral

/-! Directed integer readouts for the rough and marked charges at height 1117. -/

namespace OppermannP2.D9Terminal.H1117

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

noncomputable abbrev physical := HalfTable.Packed.TerminalCutoff447.output

private def lowerLane : ℕ := packedLowerTail% physical, 4984
private def topLane : ℕ := packedUpperTail% physical, 7085

def rough (h : ℕ) : ℕ := roughRead lowerLane 4984 h
def top (h : ℕ) : ℕ := topRead topLane 7085 h 2182 525

theorem rough_checked {h : ℕ} (last : h<1119) :
    scale-expandQuarter physical false (offset h)=rough h :=
  rough_eq (by rfl) (by unfold offset; omega)

theorem top_checked {h : ℕ} (last : h<1119) :
    (∑ i∈Ico 525 546,markedBitWords (expandQuarter physical) (offset h) 447 2182 i) ≤ top h :=
  top_le (start:=7085) (by rfl) (by unfold offset; omega) (by decide)

abbrev level := OppermannP2.D9Terminal.H1108.level
noncomputable abbrev snapshot := OppermannP2.D9Terminal.H1108.snapshot
noncomputable abbrev harmonic := OppermannP2.D9Terminal.H1108.harmonic
theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 447=some snapshot :=
  OppermannP2.D9Terminal.H1108.snapshot_checked
theorem level_fit (i : ℕ) : level i<levels := OppermannP2.D9Terminal.H1108.level_fit i
theorem harmonic_exact : (∑ i∈Ico 111 525,harmonic i)=8314742273574 :=
  OppermannP2.D9Terminal.H1108.harmonic_exact

def spatialLimit (h : ℕ) : ℕ := 88772968569

theorem positive_height {h : ℕ} (first : 1117≤ h) (last : h<1119) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2182/scale:ℕ):ℤ) -
      ((8314742273574+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 447 scale+156407339775 := by
  interval_cases h <;> decide +kernel

#print axioms harmonic_exact
#print axioms positive_height

end OppermannP2.D9Terminal.H1117