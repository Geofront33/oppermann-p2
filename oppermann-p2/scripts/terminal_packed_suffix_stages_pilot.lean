import TerminalPackedPilot.PrunedThird
import OppermannP2.HalfTerminalQuadraticGapSchedule

namespace OppermannPackedStagePilot

open Lean Elab Term OppermannP2.HalfTerminalQuadratic
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (mix)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

private def stateWord (bytes : ByteArray) (lane column : ℕ) : ℤ :=
  let word := (List.range 8).foldl (fun word b =>
    word+((bytes[(10*lane+column)*8+b]!).toNat <<< (8*b))) 0
  if word%2=0 then ((word/2:ℕ):ℤ) else -((word/2:ℕ):ℤ)

private partial def packRange (lane : ℕ → ℕ) (start : ℕ) (count : ℕ) : ℕ :=
  if count ≤ 1 then
    if count=0 then 0 else lane start
  else
    let left := count/2
    packRange lane start left + (packRange lane (start+left) (count-left) <<< (160*left))

private def loadGapSuffixSample (stage lanes : ℕ) : TermElabM Expr := do
  let configured ← IO.getEnv "OPPERMANN_QUADRATIC_SUFFIX_WITNESS"
  let root := System.FilePath.mk (configured.getD "data/handoff-2026-12-03/quadratic")
  let bytes ← IO.FS.readBinFile (root / s!"packed-suffix-{stage}.bin")
  unless bytes.size=lanes*10*8 do throwError "incorrect suffix checkpoint size"
  let col (c : ℕ) := mkRawNatLit (packRange (fun i =>
    let word := stateWord bytes i c
    if c=0 then word.toNat else if c=1 then (-word).toNat else (2^72+word).toNat) 0 lanes)
  let pair (c : ℕ) := mkApp2 (mkConst ``Pair.mk) (col c) (col (c+1))
  return mkAppN (mkConst ``PackedStage.mk) #[pair 0,pair 2,pair 4,pair 6,pair 8]

elab "gapSuffixSample%" stage:num : term => loadGapSuffixSample stage.getNat 10389

elab "gapSuffixSampleAt%" stage:num lanes:num : term => loadGapSuffixSample stage.getNat lanes.getNat

elab "gapSlice%" source:ident discard:num : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo source
  let some (.defnInfo snapshot) := (← getEnv).find? name
    | throwError "missing packed snapshot"
  let crop (part : Expr) : TermElabM Expr := do
    let #[.lit (.natVal first),.lit (.natVal second)] := part.getAppArgs
      | throwError "expected literal packed words"
    let offset := 160*discard.getNat
    return mkApp2 (mkConst ``Pair.mk) (mkRawNatLit (first >>> offset)) (mkRawNatLit (second >>> offset))
  return mkAppN (mkConst ``PackedStage.mk) (← snapshot.value.getAppArgs.mapM crop)

def gapSample3 : PackedStage := gapSuffixSample% 3
def gapSample4 : PackedStage := gapSuffixSample% 4
def gapSample5 : PackedStage := gapSuffixSample% 5

def gapSampleGroup4 : LegendreP2.FiniteSieve.Group := freezeGroup 1608 7
  #[8796093022208,10223037760,5086393,1403,0,0,0,0]
  #[8796093022208,10223037761,5095856,1413,1,1,1,1]

def gapSampleGroup5 : LegendreP2.FiniteSieve.Group := freezeGroup 1610 8
  #[8796093022208,11567724677,6650177,2182,0,0,0,0,0]
  #[8796093022208,11567724678,6660498,2194,1,1,1,1,1]

theorem gapSampleGroup4_checked : checkGroup terminalHigh (GapSchedule.group 3) gapSampleGroup4=true := by
  decide +kernel

theorem gapSampleGroup5_checked : checkGroup terminalHigh (GapSchedule.group 4) gapSampleGroup5=true := by
  decide +kernel

theorem gapSample4_from_native :
    PackedStage.stepSuffixPruned 6635 10388 (mix 10389 coordinate 0) (suffixPair 6635 base)
      gapSample3 gapSampleGroup4 false 1606 662=some gapSample4 := by
  rfl

theorem gapSample5_checked :
    PackedStage.stepSuffixPruned 6635 10388 (mix 10389 coordinate 0) (suffixPair 6635 base)
      gapSample4 gapSampleGroup5 false 1608 664=some gapSample5 := by
  rfl

#print axioms gapSampleGroup4_checked
#print axioms gapSampleGroup5_checked
#print axioms gapSample4_from_native
#print axioms gapSample5_checked

end OppermannPackedStagePilot
