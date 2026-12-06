import OppermannP2.HalfTerminalSharedWheelSplitBounds
import OppermannP2.HalfTerminalSharedWheel30030Hard

/-! Exact address ledger for the split wheel and its ordinary hard prefix. -/

namespace OppermannP2.HalfTerminalSharedWheel.Split

open LegendreP2 FiniteSieve Greaves.Wheel
open Packed (Pair)
open SimdWords (digit)
open Period30030 (run startWave fixedAddress fixedLower fixedUpper ratio wheelCut hard_cutoff)
open HalfTerminalQuadratic
open HalfTerminalQuadratic.HardReplay
open Greaves.First (prior)
open Lean Elab Term Meta

set_option compiler.relaxedMetaCheck true
set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 1000000

elab "splitWheelWords%" kind:num : term => do
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "missing source path"
  let kind := kind.getNat
  let name := if kind=0 then "wheel-30030-split-suffix.bin" else
    if kind=1 then "wheel-30030-split-seed.bin" else "hard-30030-split-1664.bin"
  let file := dir/".."/"data"/"research-2026-12-05"/"finite-shared-sieve"/name
  let bytes ← IO.FS.readBinFile file
  let count := if kind=0 then stop+1 else terminalHigh+1
  unless bytes.size=16*count do throwError "incorrect split wheel data length"
  let readColumn (column : ℕ) := Id.run do
    let mut result := 0
    for k in [:count] do
      let offset := 8*(column*count+count-1-k)
      let mut entry := 0
      for j in [:8] do
        entry := entry ||| (bytes[offset+j]!.toNat <<< (8*j))
      result := (result <<< SimdWords.width)+entry
    return result
  return mkApp2 (mkConst ``Pair.mk) (mkRawNatLit (readColumn 0)) (mkRawNatLit (readColumn 1))

def suffixWords : Pair := splitWheelWords% 0
def initialWords : Pair := splitWheelWords% 1
def hardWords : Pair := splitWheelWords% 2

def suffixCheck (i : ℕ) : Bool :=
  let lo := digit suffixWords.b i
  let hi := digit suffixWords.a i
  if i<stop then checkBand i (knot i) 1 lo hi &&
    decide (lo ≤ digit suffixWords.b (i+1) ∧ digit suffixWords.a (i+1) ≤ hi)
  else checkTail30030 (knot stop) 1 lo hi

def addressCheck (s : ℕ) : Bool :=
  let q := ratio s
  let j := Grid.Q/q
  let i := bandIndex j
  let lo := digit initialWords.b s
  let hi := digit initialWords.a s
  decide (0 < q ∧ (s<28032 ∨ 2^(s-28032) ≤ q^128)) &&
    if knot stop ≤ j then checkTail30030 Grid.Q q lo hi
    else checkBand i Grid.Q q lo hi &&
      decide (lo ≤ digit suffixWords.b (i+1) ∧ digit suffixWords.a (i+1) ≤ hi)

theorem fixedAddressCheck {s : ℕ} (h : s ≤ fixedAddress) : addressCheck s=true := by
  let count := fixedAddress+1
  have live : s<count := Nat.lt_succ_of_le h
  have lane {w v : ℕ} (small : v<SimdWords.radix)
      (stored : SimdWords.mix count w 0=SimdWords.splat count v) : digit w s=v := by
    have get := congrArg (fun data : ℕ => digit data s) stored
    simpa only [SimdWords.mix_get,SimdWords.digit_splat _ _ _ small,ite_eq_left live] using get
  have lo : digit initialWords.b s=fixedLower := lane (by decide) (by decide +kernel)
  have hi : digit initialWords.a s=fixedUpper := lane (by decide) (by decide +kernel)
  have exp : 2^(s-28032) ≤ (2:ℕ)^128 := by
    rw [show s-28032=0 from Nat.sub_eq_zero_of_le h]
    decide
  have far : knot stop ≤ Grid.Q / 2 := by decide
  have checked : checkTail30030 Grid.Q 2 fixedLower fixedUpper=true := by decide +kernel
  simp only [addressCheck,ratio,ite_eq_left h,ite_eq_left far,lo,hi,exp,or_true,checked]
  decide

theorem suffix_sound {corners : Wave} (cornersChecked : run 0 clip startWave=some corners)
    (tested : ∀ i, 0 < i → i ≤ stop → suffixCheck i=true) :
    ∀ i, 0 < i → i ≤ stop → ∀ {a c : ℝ}, 0<a → (knot i:ℝ) ≤ 2*a →
    (digit suffixWords.b i:ℝ) ≤ normalized 30030 a c ∧
      normalized 30030 a c ≤ digit suffixWords.a i := by
  intro i pos fit
  generalize remaining : stop-i=k
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    intro a c a0 size
    have packet := tested i pos fit
    by_cases finished : i=stop
    · subst i
      rw [suffixCheck,ite_eq_right (lt_irrefl _)] at packet
      have tail := tail30030_of_check packet (by decide : 0<1)
      simp only [Nat.cast_one,div_one] at tail
      exact far_bounds a0 size (by norm_num : (0:ℝ) ≤ 7406) (residual30030 a0.le c) tail
    have live : i<stop := lt_of_le_of_ne fit finished
    rw [suffixCheck,ite_eq_left live,Bool.and_eq_true] at packet
    by_cases back : (knot (i+1):ℝ) ≤ 2*a
    · have shorter : stop-(i+1)<k := by omega
      have later := ih (stop-(i+1)) shorter (i+1) (by omega) (by omega) rfl (c:=c) a0 back
      obtain ⟨lo,hi⟩ := of_decide_eq_true packet.2
      exact ⟨(by exact_mod_cast lo : (digit suffixWords.b i:ℝ) ≤ digit suffixWords.b (i+1)).trans later.1,
        later.2.trans (by exact_mod_cast hi)⟩
    exact checkBand_sound cornersChecked (by decide : 0<1) packet.1 a0 size
      (by simp only [Nat.cast_one,div_one]; exact size) (lt_of_not_ge back)

theorem address_sound {corners : Wave} (cornersChecked : run 0 clip startWave=some corners)
    (suffixChecked : ∀ i, 0 < i → i ≤ stop → suffixCheck i=true)
    {s : ℕ} (tested : addressCheck s=true) {a c : ℝ} (a0 : 0<a)
    (weight : (Grid.Q:ℝ) ≤ 2*a*ratio s) :
    (digit initialWords.b s:ℝ) ≤ normalized 30030 a c ∧
      normalized 30030 a c ≤ digit initialWords.a s := by
  let q := ratio s
  let j := Grid.Q/q
  let i := bandIndex j
  rw [addressCheck,Bool.and_eq_true] at tested
  have qpos : 0 < q := (of_decide_eq_true tested.1).1
  have qr : (0:ℝ) < q := by exact_mod_cast qpos
  have start : (Grid.Q:ℝ)/q ≤ 2*a := (div_le_iff₀ qr).mpr weight
  have data := tested.2
  change (if knot stop ≤ j then checkTail30030 Grid.Q q (digit initialWords.b s) (digit initialWords.a s)
    else checkBand i Grid.Q q (digit initialWords.b s) (digit initialWords.a s) && _) = true at data
  by_cases outside : knot stop ≤ j
  · rw [ite_eq_left outside] at data
    have tail := tail30030_of_check data qpos
    exact far_bounds a0 start (by norm_num : (0:ℝ) ≤ 7406) (residual30030 a0.le c) tail
  have cell := selected_band j
  have live := selected_live (lt_of_not_ge outside)
  rw [ite_eq_right outside,Bool.and_eq_true] at data
  by_cases after : (knot (i+1):ℝ) ≤ 2*a
  · have later := suffix_sound cornersChecked suffixChecked (i+1) (by omega) (by omega) (c:=c) a0 after
    obtain ⟨lo,hi⟩ := of_decide_eq_true data.2
    exact ⟨(by exact_mod_cast lo : (digit initialWords.b s:ℝ) ≤ digit suffixWords.b (i+1)).trans later.1,
      later.2.trans (by exact_mod_cast hi)⟩
  have div : (j:ℝ) ≤ (Grid.Q:ℝ)/q := (le_div_iff₀ qr).mpr (by exact_mod_cast Nat.div_mul_le_self Grid.Q q)
  have inside : (knot i:ℝ) ≤ 2*a := (by exact_mod_cast cell.1 : (knot i:ℝ) ≤ j).trans (div.trans start)
  exact checkBand_sound cornersChecked qpos data.1 a0 inside start (lt_of_not_ge after)

theorem seed_sound {corners : Wave} (cornersChecked : run 0 clip startWave=some corners)
    (suffixChecked : ∀ i, 0 < i → i ≤ stop → suffixCheck i=true)
    (addressesChecked : ∀ s, fixedAddress < s → s ≤ terminalHigh → addressCheck s=true)
    {n A lo : ℕ} (fit : lo ≤ 33536) (length : (2:ℕ)^lo ≤ (HalfJoint.width n)^128) :
    Sound n A lo (prior 474) initialWords := by
  rw [wheelCut]
  let P : Finset ℕ := {2,3,5,7,11,13}
  have primes : ∀ p∈P, p.Prime := by intro p hp; fin_cases hp <;> decide
  have prod : ∏ p∈P, p=30030 := by decide
  have all (s : ℕ) (hs : s ≤ terminalHigh) : addressCheck s=true := by
    by_cases base : s ≤ fixedAddress
    · exact fixedAddressCheck base
    · exact addressesChecked s (lt_of_not_ge base) hs
  have checkedRatio (s : ℕ) (hs : s ≤ terminalHigh) :
      0<ratio s ∧ (s<28032 ∨ (2:ℕ)^(s-28032) ≤ (ratio s)^128) := by
    have result := all s hs
    rw [addressCheck,Bool.and_eq_true] at result
    exact of_decide_eq_true result.1
  intro d s cell
  have result := physical_seed (W:=30030) (A:=A) (by decide) P primes prod fit length ratio checkedRatio
    (fun i => (digit initialWords.a i:ℤ)) (fun i => -(digit initialWords.b i:ℤ))
    (fun {_} a0 c i live h => by
      obtain ⟨lower,upper⟩ := address_sound cornersChecked suffixChecked (all i live) (c:=c) a0 h
      constructor
      · simpa only [normalized,Int.cast_natCast] using upper
      · simpa only [normalized,Int.cast_neg,Int.cast_natCast] using neg_le_neg lower) cell
  simpa only [Int.cast_neg] using result

theorem hard_sound {corners : Wave} (cornersChecked : run 0 clip startWave=some corners)
    (suffixChecked : ∀ i, 0 < i → i ≤ stop → suffixCheck i=true)
    (addressesChecked : ∀ s, fixedAddress < s → s ≤ terminalHigh → addressCheck s=true)
    (scanned : scan 474 1190 initialWords=some hardWords)
    {n A lo : ℕ} (fit : lo ≤ 33536) (length : (2:ℕ)^lo ≤ (HalfJoint.width n)^128) :
    Sound n A lo ((8192:ℕ).primesBelow) hardWords := by
  have start : Sound n A lo (prior 474) initialWords :=
    seed_sound cornersChecked suffixChecked addressesChecked fit length
  have cert : Sound n A lo (prior (474+1190)) hardWords :=
    scan_sound (by decide : 474+1190 ≤ 2816) start scanned
  rw [show 474+1190=1664 by decide,hard_cutoff] at cert
  exact @cert

#print axioms seed_sound
#print axioms hard_sound

end OppermannP2.HalfTerminalSharedWheel.Split
