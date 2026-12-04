import NoPsiA8Replay.Batch704_736
import NoPsiA8Replay.Join512
import OppermannP2.Analytic.HighMarkedHarmonicNoPsi

/-! The exact Rosser checkpoint at the first terminal D9 sieve cutoff. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi.Block512

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000

replayA8NoPsi 736 through 742

end OppermannP2.TailA8Repriced.NoFinitePsi.Block512

namespace OppermannP2.TailA8Repriced.NoFinitePsi

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checkpoint742 : type_of% (Block512.at742 joined512) := Block512.at742 joined512

#print axioms checkpoint742

end OppermannP2.TailA8Repriced.NoFinitePsi

namespace OppermannP2.D9TerminalFirst

open Finset LegendreP2 FineD9 BrunBudget SievePointwise
open DyadicPrimeMass (Theta4 boundary)
open HalfTable (quarterPrefix halfTableVolume)
open HighMarkedRosser (harmonicWord reciprocal upperModuli weight)
open ScoredSieve.Model (levels)
open Rosser.Groups.VectorWords (Words)
open BrunMarkedAdapter (sieveSign)
open private HighMarkedHarmonicNoPsi.reciprocal_of_checked from OppermannP2.Analytic.HighMarkedHarmonicNoPsi

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000

open Lean Elab Term in
elab "archivedTerminal1837Levels%" : term => do
  let bytes ← IO.FS.readBinFile "data/terminal-1837.levels"
  unless bytes.size = 1402 do throwError "expected 701 marked levels for the first terminal band"
  return toExpr (Array.ofFn fun i : Fin 701 => bytes[2*i.val]!.toNat + 256*bytes[2*i.val+1]!.toNat)

def choices : Array ℕ := archivedTerminal1837Levels%

def level (i : ℕ) : ℕ := choices[i-185]?.getD 0

private theorem levels_fit : choices.toList.all (fun j => decide (j < levels)) = true := by decide +kernel

theorem level_fit (i : ℕ) : level i < levels := by
  unfold level
  cases h : choices[i-185]? with
  | none => simp [levels]
  | some j =>
    have hm : choices.toList[i-185]? = some j := by simpa only [Array.getElem?_toList] using h
    exact of_decide_eq_true (List.all_eq_true.mp levels_fit j (List.mem_of_getElem? hm))

open Lean Elab Term in
elab "terminal742Snapshot%" : term => do
  let info ← getConstInfo ``TailA8Repriced.NoFinitePsi.checkpoint742
  let some (_, _, rhs) := info.type.eq? | throwError "expected the score-742 replay certificate"
  return rhs.appArg!

noncomputable def snapshot : Words := terminal742Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 742 = some snapshot :=
  TailA8Repriced.NoFinitePsi.checkpoint742

def harmonicWordFrom (words : Words) (i : ℕ) : ℕ :=
  harmonicWord 3626 (markedBitLo 742 i) (markedBitHi 3626 i)
    (ceilDiv (words.cell levels true (level i)) 32)

theorem one_mark (theta : Theta4) {n A i spatial : ℕ} (hi : i∈Ico 185 886)
    (rect : |halfTentRectangle n A (upperModuli 742 (level i))
        (FinePrimeMass.block (markedBitLo 742 i) (markedBitHi 3626 i)) sieveSign (weight 3626)| ≤
        value spatial*halfTableVolume n 742) :
    (unit:ℝ)*(∑ p∈FinePrimeMass.block (markedBitLo 742 i) (markedBitHi 3626 i),
      max 0 ((3626:ℝ)-score p)*SieveMass.cofactorMass n A p (boundary 742)) ≤
    ((harmonicWordFrom snapshot i+spatial:ℕ):ℝ)*3626*halfTableVolume n 742 := by
  obtain ⟨imin,imax⟩ := mem_Ico.mp hi
  have order : markedBitLo 742 i < markedBitHi 3626 i := by unfold markedBitLo markedBitHi; omega
  have span : markedBitHi 3626 i ≤ markedBitLo 742 i+16 := by unfold markedBitLo markedBitHi; omega
  have logMin : 26 ≤ 69*markedBitLo 742 i/1600 := by unfold markedBitLo; omega
  have cap : markedBitHi 3626 i ≤ 4*3626 := min_le_left _ _
  have recip := HighMarkedHarmonicNoPsi.reciprocal_of_checked TailPrimeInputsRH.rh theta
    (v:=742) (Z:=742) (by decide) le_rfl snapshot_checked (level_fit i)
  exact HighMarkedRosser.block_of_words theta order span logMin cap recip rect

#print axioms one_mark

end OppermannP2.D9TerminalFirst
