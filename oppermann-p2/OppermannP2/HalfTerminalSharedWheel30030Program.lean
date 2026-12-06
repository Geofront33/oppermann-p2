import OppermannP2.HalfTerminalSharedWheelMask
import LegendreP2.ProofNumeral

/-! Kernel replay of the period-30030 wheel on the clipped half grid. -/

namespace OppermannP2.HalfTerminalSharedWheel.Period30030

open Finset LegendreP2 Greaves.Wheel
open FiniteSieve.SimdWords
open Lean Elab Command Meta

set_option compiler.relaxedMetaCheck true
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false
set_option exponentiation.threshold 1000000

def period : ℕ := 30030
def origin : ℕ := 2*period
def centerCount : ℕ := period+1
def maxRadius : ℕ := 10000

elab "wheel30030PointWord%" : term =>
  pure (ProofNumeral.encode (maskChunk period 0 18) 16384)

def pointWord : ℕ := wheel30030PointWord%

private theorem pointWord_eq : pointWord=maskChunk period 0 18 := by decide +kernel

theorem pointWord_spec (i : ℕ) :
    digit pointWord i=hit (tile period (classes period)) (-(origin:ℤ)+i) := by
  rw [pointWord_eq]
  have h := maskChunk_sound (W:=period) (depth:=18) (by decide) (by decide) i
  simpa [origin] using h

elab "wheel30030Nodes%" side:num : term => do
  let column := side.getNat
  unless column < 2 do throwError "expected lower or upper column"
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "missing source path"
  let file := dir/".."/"data"/"research-2026-12-05"/"finite-shared-sieve"/"wheel-30030-corners.tsv"
  let lines ← IO.FS.lines file
  unless lines.size = maxRadius+1 do throwError "wrong number of corners"
  let mut word := 0
  for reverseIndex in [:lines.size] do
    let line := lines[lines.size-1-reverseIndex]!
    let some v := (line.splitOn " ")[column]?.bind String.toNat? | throwError "invalid corner line"
    unless v < 2^32 do throwError "corner height needs more than 32 bits"
    word := (word <<< 32)+v
  return ProofNumeral.encode word 2048

def lowWord : ℕ := wheel30030Nodes% 0
def highWord : ℕ := wheel30030Nodes% 1
def lower (j : ℕ) : ℕ := (lowWord >>> (32*j)) % 2^32
def upper (j : ℕ) : ℕ := (highWord >>> (32*j)) % 2^32

private theorem small (j : ℕ) : lower j<radix ∧ upper j<radix := by
  change _ < 2^160 ∧ _ < 2^160
  constructor
  · exact (Nat.mod_lt _ (by decide : 0<2^32)).trans (by decide)
  · exact (Nat.mod_lt _ (by decide : 0<2^32)).trans (by decide)

private theorem space : (origin+2)*((tile period (classes period)).card+2)<radix := by
  have cls : (classes period).card ≤ period := by
    apply (card_le_card (filter_subset _ _)).trans
    norm_num [period,Int.card_Ico]
  have tiles : (tile period (classes period)).card ≤ period*3 := by
    apply card_image_le.trans
    rw [card_product,show threePeriods.card=3 by decide]
    exact Nat.mul_le_mul_right _ cls
  have bound : (origin+2)*((tile period (classes period)).card+2) ≤ (origin+2)*(period*3+2) :=
    Nat.mul_le_mul_left _ (by omega)
  exact bound.trans_lt (by decide)

def startWave : Wave := initial pointWord origin centerCount
def run (start count : ℕ) (previous : Wave) : Option Wave :=
  waveRun pointWord origin centerCount lower upper start count previous

theorem append {start a b : ℕ} {first middle last : Wave}
    (left : run start a first=some middle) (right : run (start+a) b middle=some last) :
    run start (a+b) first=some last :=
  join_wave left right

theorem corners {limit : ℕ} {last : Wave} (fits : limit ≤ maxRadius)
    (verified : run 0 limit startWave=some last) :
    ∀ r ≤ limit, ∀ c ≤ period,
      (lower r:ℤ) ≤ cornersAt (tile period (classes period)) c r ∧
        cornersAt (tile period (classes period)) c r ≤ (upper r:ℤ) := by
  have low0 : lower 0=0 := by decide +kernel
  have live : limit ≤ origin := fits.trans (by decide)
  exact corners_of_wave low0 live pointWord_spec space (fun j _ => small j) verified

#print axioms pointWord_spec
#print axioms corners

end OppermannP2.HalfTerminalSharedWheel.Period30030

