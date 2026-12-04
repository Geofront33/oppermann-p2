import OppermannP2.HalfTerminalFiveLimitBank
import OppermannP2.HalfTerminalFiveObservedAssembly

/-! Compare compact limits against the dense words already stored in a verified replay. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (bias)
open private encodeRun smallDigit place fallback from OppermannP2.HalfTerminalFiveLimitBank

set_option Elab.async false

private def lowBits (n word : ℕ) : ℕ :=
  word &&& ((1 <<< (LegendreP2.FiniteSieve.SimdWords.width*n))-1)

private def highBits (n word : ℕ) : ℕ :=
  word >>> (LegendreP2.FiniteSieve.SimdWords.width*n)

private theorem lowBits_eq (n word : ℕ) : lowBits n word = word % radix^n := by
  rw [lowBits, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, radix, pow_mul]

private theorem highBits_eq (n word : ℕ) : highBits n word = word / radix^n := by
  simp only [highBits, Nat.shiftRight_eq_div_pow, radix, pow_mul]

def CeilingLane.checkDense : CeilingLane → ℕ → Bool
  | .broad count, word => word == splat count (bias+fallback)
  | .data count packed, word =>
    decide (word < radix^count) &&
      (List.range count).all fun i => digit word i == bias+smallDigit packed i
  | .join left right, word =>
    left.checkDense (lowBits left.size word) && right.checkDense (highBits left.size word)

private theorem encodeRun_of_digits {fee : ℕ → ℕ} {first count word : ℕ}
    (fits : word < radix^count)
    (reads : ∀ i < count, digit word i = bias+fee (first+i)) : encodeRun fee first count = word := by
  induction count generalizing first word with
  | zero =>
    simp only [encodeRun, pow_zero] at *
    omega
  | succ count ih =>
    have divFit : word/radix < radix^count :=
      (Nat.div_lt_iff_lt_mul (by decide : 0<radix)).mpr (by simpa only [pow_succ] using fits)
    have high : encodeRun fee (first+1) count = word/radix := by
      apply ih divFit
      intro i live
      rw [← digit_succ, reads (i+1) (by omega)]
      have index : first+(i+1)=first+1+i := by omega
      rw [index]
    have low := reads 0 (Nat.zero_lt_succ _)
    rw [digit_zero, Nat.add_zero] at low
    rw [encodeRun, high, ← low]
    exact Nat.mod_add_div _ _

theorem CeilingLane.encode_of_checkDense {lane : CeilingLane} {word : ℕ}
    (checked : lane.checkDense word = true) : lane.encode = word := by
  induction lane generalizing word with
  | broad count =>
    exact (beq_iff_eq.mp checked).symm
  | data count packed =>
    rw [checkDense, Bool.and_eq_true, decide_eq_true_eq] at checked
    apply encodeRun_of_digits checked.1
    intro i live
    simpa only [Nat.zero_add] using
      (beq_iff_eq.mp (List.all_eq_true.mp checked.2 i (List.mem_range.mpr live)))
  | join l r lh rh =>
    rw [checkDense, Bool.and_eq_true, lowBits_eq, highBits_eq] at checked
    rw [encode, place, mix, Nat.mul_div_cancel_left _ (pow_pos (by decide : 0<radix) _),
      lh checked.1, rh checked.2, Nat.mod_mod]
    exact Nat.mod_add_div _ _

def CeilingStage.checkDense (stage : CeilingStage) (actual : Limits) : Bool :=
  stage.narrow.checkDense actual.narrow && stage.wide.checkDense actual.wide

theorem CeilingStage.toLimits_eq_of_checkDense {stage : CeilingStage} {actual : Limits}
    (checked : stage.checkDense actual = true) : stage.toLimits = actual := by
  rw [checkDense, Bool.and_eq_true] at checked
  obtain ⟨narrow, wide⟩ := checked
  exact (show Limits.mk stage.narrow.encode stage.wide.encode = actual from by
    rw [CeilingLane.encode_of_checkDense narrow, CeilingLane.encode_of_checkDense wide])

def CeilingBank.checkDenseRange (bank : CeilingBank) (actual : ℕ → Limits)
    (first length : ℕ) : Bool :=
  (List.range' first length).all fun i => (bank.get i).checkDense (actual i)

theorem CeilingBank.checkDenseRange_append {bank : CeilingBank} {actual : ℕ → Limits}
    {first mid left right length : ℕ} (middle : first+left=mid) (size : left+right=length)
    (earlier : bank.checkDenseRange actual first left = true)
    (later : bank.checkDenseRange actual mid right = true) :
    bank.checkDenseRange actual first length = true := by
  unfold checkDenseRange at *
  rw [← size, ← List.range'_append_1, List.all_append, earlier, middle, later]
  rfl

theorem CeilingBank.agreement_of_checkDenseRange {bank : CeilingBank} {actual : ℕ → Limits}
    {first length i : ℕ} (checked : bank.checkDenseRange actual first length = true)
    (earlier : first ≤ i) (later : i < first+length) : (bank.get i).toLimits = actual i :=
  CeilingStage.toLimits_eq_of_checkDense
    (List.all_eq_true.mp checked i (List.mem_range'_1.mpr ⟨earlier, later⟩))

theorem ObservedSegment.useCeilingBank {bank : CeilingBank} {actual : ℕ → Limits}
    {first past length : ℕ} {start finish : PackedState}
    (segment : ObservedSegment actual first past start finish)
    (size : first+length=past) (checked : bank.checkDenseRange actual first length = true) :
    ObservedSegment (fun i => (bank.get i).toLimits) first past start finish := by
  apply segment.change_limits
  intro i earlier later
  exact (CeilingBank.agreement_of_checkDenseRange checked earlier (size.symm ▸ later)).symm

#print axioms CeilingLane.encode_of_checkDense
#print axioms CeilingStage.toLimits_eq_of_checkDense
#print axioms ObservedSegment.useCeilingBank

end OppermannP2.HalfTerminalFive
