import OppermannP2.HalfTerminalQuadraticRebate800Active

/-! The packed word scan uses exactly the sieve groups of the ordinary
terminal replay. Its semantic proof is independent of the length of a checkpoint. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate800Initial

open LegendreP2 FiniteSieve
open FiniteSieve.Packed (Pair)
open Rebate800Schedule (group active)

set_option Elab.async false
set_option maxRecDepth 60000

def packedHardScan (first : ℕ) (length : ℕ) (input : Pair) : Option Pair :=
  match length with
  | 0 => some input
  | i+1 =>
    (packedHardScan first i input).bind (Simd.stage HardReplay.ops terminalHigh (group (first+i)))

theorem packedHardScan_join {first n m : ℕ} {before mid result : Pair}
    (left : packedHardScan first n before = some mid)
    (right : packedHardScan (first+n) m mid = some result) :
    packedHardScan first (n+m) before = some result := by
  induction m generalizing result with
  | zero =>
    change some mid = some result at right
    rw [Nat.add_zero, left, right]
  | succ m ih =>
    rw [packedHardScan, Option.bind_eq_some_iff] at right
    obtain ⟨via, scanned, last⟩ := right
    have verified := ih scanned
    rw [Nat.add_succ, packedHardScan, verified]
    simpa [Nat.add_assoc] using last

theorem packedHardScan_sound {first length : ℕ} {before result : Pair}
    (known : HardAgrees first before) (checked : packedHardScan first length before = some result) :
    HardAgrees (first+length) result := by
  induction length generalizing result with
  | zero =>
    change some before = some result at checked
    obtain rfl := Option.some.inj checked
    exact known
  | succ len ih =>
    rw [packedHardScan, Option.bind_eq_some_iff] at checked
    obtain ⟨mid, scanned, last⟩ := checked
    exact ordinaryHard_step (ordinary_active _) (ih scanned) last

theorem packedHardScan_exact {first length : ℕ} (early : first+length ≤ 1216) (input : Pair) :
    packedHardScan first length input = HardReplay.scan (1600+first) length input := by
  induction length with
  | zero => rfl
  | succ len ih =>
    rw [packedHardScan, HardReplay.scan, ih (by omega), exact_group (show first+len < 1216 by omega)]
    rw [Nat.add_assoc]

theorem packedHardScan_prefix {first length keep : ℕ} {input output : Pair}
    (less : keep ≤ length) (checked : packedHardScan first length input = some output) :
    ∃ words, packedHardScan first keep input = some words := by
  induction length generalizing output with
  | zero =>
    obtain rfl : keep = 0 := Nat.eq_zero_of_le_zero less
    exact ⟨input, rfl⟩
  | succ len ih =>
    by_cases same : keep = len+1
    · subst keep
      exact ⟨output, checked⟩
    · rw [packedHardScan, Option.bind_eq_some_iff] at checked
      obtain ⟨_, part, _⟩ := checked
      exact ih (by omega) part

#print axioms packedHardScan_sound

end OppermannP2.HalfTerminalQuadratic.Rebate800Initial
