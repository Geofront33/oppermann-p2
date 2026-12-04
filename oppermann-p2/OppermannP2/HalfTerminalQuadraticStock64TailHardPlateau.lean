import OppermannP2.HalfTerminalQuadraticStock64TailHardKernel

/-! Equal hard lanes at two archived checkpoints certify all intervening reads. -/
namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (digit digit_and digit_drop digit_lt drop radix)
open Rebate800Initial (HardAgrees ordinaryReplay ordinary_active)
open Rebate800Schedule (recordedStage)
open Rebate800WideRows (ordinaryReplay_hard_antitone)
open private queryFits queryFits_checked from OppermannP2.HalfTerminalQuadraticStock64TailHardKernel

set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

private theorem exact_word_between {first stage last address : ℕ} {hard : ℤ}
    (left : first ≤ stage) (right : stage ≤ last)
    (upper : (ordinaryReplay first).hard.pos address = hard)
    (lower : (ordinaryReplay last).hard.pos address = hard) :
    (ordinaryReplay stage).hard.pos address = hard := by
  have anti : Antitone (fun t => (ordinaryReplay t).hard.pos address) := by
    intro a b ordered
    simpa only [recordedStage, Nat.findGreatest_eq (ordinary_active _)] using
      ordinaryReplay_hard_antitone address ordered
  exact le_antisymm ((anti left).trans_eq upper) (lower.symm.le.trans (anti right))

private def checkReplayWindow (stage : ℕ) (packed : Pair) : Bool :=
  let w := hardWindow stage
  (drop packed.a w.origin &&& w.mask) == w.expected

def checkHardPlateau (first length : ℕ) (leftWords rightWords : Pair) : Bool :=
  (List.range' first length).all fun stage => checkReplayWindow stage leftWords && checkReplayWindow stage rightWords

def HardPlateauRange (first past : ℕ) : Prop :=
  ∀ stage, first ≤ stage → stage < past → ∃ low high leftWords rightWords,
    low ≤ stage ∧ stage ≤ high ∧ HardAgrees low leftWords ∧ HardAgrees high rightWords ∧
      checkReplayWindow stage leftWords = true ∧ checkReplayWindow stage rightWords = true

theorem HardPlateauRange.of_check {first length last : ℕ} {leftWords rightWords : Pair}
    (knownBefore : HardAgrees first leftWords) (knownAfter : HardAgrees last rightWords)
    (ordered : first+length ≤ last+1)
    (checked : checkHardPlateau first length leftWords rightWords = true) :
    HardPlateauRange first (first+length) := by
  intro stage begins ends
  have present : stage ∈ List.range' first length := List.mem_range'_1.mpr ⟨begins, ends⟩
  obtain ⟨low, high⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked stage present)
  exact ⟨first, last, leftWords, rightWords, begins, by omega, knownBefore, knownAfter, low, high⟩

theorem HardPlateauRange.append {first next past : ℕ}
    (earlier : HardPlateauRange first next) (later : HardPlateauRange next past) :
    HardPlateauRange first past := by
  intro stage low high
  by_cases inside : stage < next
  · exact earlier stage low inside
  · exact later stage (Nat.le_of_not_gt inside) high

private theorem hard_word_of_window {stage checkpoint point wanted : ℕ} {packed : Pair}
    (first : (hardWindow stage).origin ≤ point) (live : point ≤ terminalHigh)
    (mask : digit (hardWindow stage).mask (point-(hardWindow stage).origin) = radix-1)
    (expected : digit (hardWindow stage).expected (point-(hardWindow stage).origin) = wanted)
    (agrees : HardAgrees checkpoint packed) (checked : checkReplayWindow stage packed = true) :
    (ordinaryReplay checkpoint).hard.pos point = (wanted : ℤ) := by
  have equality := beq_iff_eq.mp checked
  have lane := congrArg (fun word => digit word (point-(hardWindow stage).origin)) equality
  rw [digit_and, mask, radix, Nat.and_two_pow_sub_one_eq_mod] at lane
  change digit _ _ % radix = _ at lane
  rw [Nat.mod_eq_of_lt (digit_lt _ _), expected, digit_drop, Nat.add_sub_of_le first] at lane
  rw [(agrees _ live).1]
  change (digit packed.a point : ℤ) = (wanted : ℤ)
  exact_mod_cast lane

theorem tailHardReadouts_of_plateaux (windowsChecked : HardPlateauRange 256 2337) : TailHardReadouts := by
  intro q lower upper nonzero
  have taken := queryFits_checked lower upper
  have query : 10950+(q-10950)=q := by omega
  simp only [queryFits, query, ite_eq_right nonzero, decide_eq_true_eq] at taken
  obtain ⟨minStage, maxStage, first, mask, expected⟩ := taken
  obtain ⟨live, _⟩ := tail_source lower upper
  obtain ⟨lo, hi, leftWords, rightWords, earlier, later, prev, next, firstCheck, lastCheck⟩ :=
    windowsChecked (tailStage q) (by omega) (by omega)
  exact exact_word_between earlier later (hard_word_of_window first live mask expected prev firstCheck)
    (hard_word_of_window first live mask expected next lastCheck)

#print axioms tailHardReadouts_of_plateaux

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
