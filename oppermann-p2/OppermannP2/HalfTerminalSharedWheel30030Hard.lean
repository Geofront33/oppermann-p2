import OppermannP2.HalfTerminalSharedWheel30030Ledger
import OppermannP2.HalfTerminalQuadraticHardProgram

/-! Start the verified ordinary hard recurrence from the period-30030 wheel. -/

namespace OppermannP2.HalfTerminalSharedWheel.Period30030

open Finset LegendreP2 FiniteSieve
open Packed (Pair)
open OppermannP2.HalfTerminalQuadratic
open OppermannP2.HalfTerminalQuadratic.HardReplay
open LegendreP2.Greaves.First (prior)
open Lean Elab Term Meta

set_option compiler.relaxedMetaCheck true
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false
set_option exponentiation.threshold 1000000

elab "wheel30030Table%" cooked:num : term => do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "missing source path"
  let name := if cooked.getNat=0 then "wheel-30030-raw-seed.bin" else "hard-30030-bank-1664.bin"
  let file := dir/".."/"data"/"research-2026-12-05"/"finite-shared-sieve"/name
  let bytes ← IO.FS.readBinFile file
  let count := terminalHigh+1
  unless bytes.size=16*count do throwError "incorrect packed seed length"
  let readColumn (column : ℕ) := Id.run do
    let mut word := 0
    for t in [:count] do
      let i := count-1-t
      let mut digit := 0
      for j in [:8] do
        digit := digit ||| (bytes[8*(column*count+i)+j]!.toNat <<< (8*j))
      word := (word <<< SimdWords.width)+digit
    return word
  return mkApp2 (mkConst ``Pair.mk) (mkRawNatLit (readColumn 0)) (mkRawNatLit (readColumn 1))

def packed30030 : Pair := wheel30030Table% 0

def packedSeedCheck (s : ℕ) : Bool :=
  addressCheck s && decide
    (SimdWords.digit packed30030.a s=seedUpper s ∧ SimdWords.digit packed30030.b s=seedLower s)

theorem wheelCut : prior 474 = {2,3,5,7,11,13} := by
  have lo : (13:ℝ)<Cutpoints.edge 474 := by
    have score : (13:ℕ)^128 < 2^474 := by decide +kernel
    apply lt_of_le_of_ne ((scored_iff 13 474).mp score.le)
    intro same
    have eq := congrArg (fun x : ℝ => x^128) same
    rw [show (Cutpoints.edge (474:ℕ))^128 = (2:ℝ)^(474:ℕ) by
      unfold Cutpoints.edge
      rw [←Real.rpow_mul_natCast (by norm_num),show ((474:ℕ):ℝ)/128*↑(128:ℕ)=(474:ℕ) by
        push_cast; ring,Real.rpow_natCast]] at eq
    exact score.ne (by exact_mod_cast eq)
  have hi : Cutpoints.edge 474 < (14:ℝ) := by
    by_contra! reverse
    have wrong := (scored_iff 14 474).mpr reverse
    exact (by decide +kernel : ¬14^128 ≤ (2:ℕ)^474) wrong
  have stop : ⌈Cutpoints.edge 474⌉₊=14 := by
    have l := Nat.lt_ceil.mpr (show ((13:ℕ):ℝ)<Cutpoints.edge 474 from lo)
    have u := Nat.ceil_le.mpr (show Cutpoints.edge 474≤((14:ℕ):ℝ) from hi.le)
    omega
  unfold prior
  change (⌈Cutpoints.edge 474⌉₊).primesBelow={2,3,5,7,11,13}
  rw [stop]
  decide +kernel

private theorem fixedDigits {s : ℕ} (h : s ≤ fixedAddress) :
    SimdWords.digit packed30030.a s=fixedUpper ∧ SimdWords.digit packed30030.b s=fixedLower := by
  let count := fixedAddress+1
  have live : s<count := Nat.lt_succ_of_le h
  have lane {w v : ℕ} (small : v<SimdWords.radix)
      (stored : SimdWords.mix count w 0=SimdWords.splat count v) : SimdWords.digit w s=v := by
    have get := congrArg (fun data : ℕ => SimdWords.digit data s) stored
    simpa only [SimdWords.mix_get,SimdWords.digit_splat _ _ _ small,ite_eq_left live] using get
  exact ⟨lane (by decide) (by decide +kernel),lane (by decide) (by decide +kernel)⟩

theorem fixedSeedCheck {s : ℕ} (h : s ≤ fixedAddress) : packedSeedCheck s=true := by
  obtain ⟨upper,lower⟩ := fixedDigits h
  simp [packedSeedCheck,fixedAddressCheck h,seedLower,seedUpper,h,upper,lower]

theorem packed_seed_sound {result : Greaves.Wheel.Wave}
    (cornersChecked : run 0 maxRadius startWave=some result)
    (suffixChecked : ∀ j, 0 < j → j ≤ maxRadius → suffixCheck j=true)
    (seedChecked : ∀ s ≤ terminalHigh, packedSeedCheck s=true)
    {n A lo : ℕ} (fit : lo ≤ 33536) (length : (2:ℕ)^lo ≤ (HalfJoint.width n)^128) :
    Sound n A lo (prior 474) packed30030 := by
  rw [wheelCut]
  intro d s cell
  have address (x : ℕ) (h : x ≤ terminalHigh) : addressCheck x=true := by
    have q := seedChecked x h
    rw [packedSeedCheck,Bool.and_eq_true] at q
    exact q.1
  have loaded := seedChecked s cell.live
  rw [packedSeedCheck,Bool.and_eq_true] at loaded
  obtain ⟨pos,neg⟩ := of_decide_eq_true loaded.2
  rw [pos,neg]
  exact physical_wheel cornersChecked suffixChecked address fit length cell

theorem hard_cutoff : prior 1664 = (8192:ℕ).primesBelow := by
  have endpoint : Cutpoints.edge 1664 = (8192:ℝ) := by
    norm_num [Cutpoints.edge, show (1664:ℝ)/128=(13:ℕ) by norm_num, Real.rpow_natCast]
  unfold prior
  change (⌈Cutpoints.edge (1664:ℝ)⌉₊).primesBelow = _
  rw [endpoint, show (8192:ℝ)=(8192:ℕ) by norm_num, Nat.ceil_natCast]

theorem hard_table_sound {result : Greaves.Wheel.Wave} {output : Pair}
    (cornersChecked : run 0 maxRadius startWave=some result)
    (suffixChecked : ∀ j, 0 < j → j ≤ maxRadius → suffixCheck j=true)
    (addressChecked : ∀ s, fixedAddress < s → s ≤ terminalHigh → packedSeedCheck s=true)
    (replay : scan 474 1190 packed30030=some output)
    {n A lo : ℕ} (fit : lo ≤ 33536) (length : (2:ℕ)^lo ≤ (HalfJoint.width n)^128) :
    Sound n A lo ((8192:ℕ).primesBelow) output := by
  have allAddresses (s : ℕ) (hs : s ≤ terminalHigh) : packedSeedCheck s=true := by
    by_cases starts : s ≤ fixedAddress
    · exact fixedSeedCheck starts
    · exact addressChecked s (Nat.lt_of_not_ge starts) hs
  have init : Sound n A lo (prior 474) packed30030 :=
    packed_seed_sound cornersChecked suffixChecked allAddresses fit length
  have cert : Sound n A lo (prior (474+1190)) output :=
    scan_sound (by decide : 474+1190 ≤ 2816) init replay
  rw [show 474+1190=1664 by decide,hard_cutoff] at cert
  exact @cert

#print axioms hard_table_sound

end OppermannP2.HalfTerminalSharedWheel.Period30030

