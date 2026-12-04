import Mathlib.Tactic
import Lean

/-! Compare all 16-bit stage words by comparing their bit planes in parallel. -/

namespace OppermannP2.HalfTerminalFive.StageCap

set_option Elab.async false

def digit (packed offset : ℕ) : ℕ := (packed >>> (16*offset)) % 2^16

private def above (packed cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | bit+1 =>
    let lower := above packed cap bit
    let plane := packed >>> bit
    if cap.testBit bit then plane &&& lower else plane ||| lower

private theorem mod_step (n bit : ℕ) :
    n % 2^(bit+1) = n % 2^bit + if n.testBit bit then 2^bit else 0 := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n/2^bit) with low | high
  · simp [low]
  · simp [high]

private theorem above_bit (packed cap bits start : ℕ) :
    (above packed cap bits).testBit start =
      decide (cap % 2^bits < (packed >>> start) % 2^bits) := by
  induction bits with
  | zero => simp [above,Nat.mod_one]
  | succ bit ih =>
    have shifted : (packed >>> bit).testBit start = (packed >>> start).testBit bit := by
      simp only [Nat.testBit_shiftRight,Nat.add_comm bit start]
    have l : cap % 2^bit < 2^bit := Nat.mod_lt _ (Nat.two_pow_pos _)
    have r : (packed >>> start) % 2^bit < 2^bit := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [above,mod_step cap,mod_step (packed >>> start)]
    have lower : cap % 2^bit < (packed >>> start) % 2^bit + 2^bit := by omega
    have upper : ¬ cap % 2^bit + 2^bit < (packed >>> start) % 2^bit := by omega
    cases hb : cap.testBit bit <;> cases hq : (packed >>> start).testBit bit
    · simp [hq,Nat.testBit_or,shifted,ih]
    · simp [hq,Nat.testBit_or,shifted,ih,lower]
    · simp [hq,Nat.testBit_and,shifted,ih,upper]
    · simp [hq,Nat.testBit_and,shifted,ih]

private abbrev radix : ℕ := 2^16

private def mask (lanes : ℕ) : ℕ := (radix^lanes-1)/(radix-1)

private theorem mask_eq_sum (lanes : ℕ) : mask lanes = ∑ j∈Finset.range lanes,radix^j := by
  have identity :
      (∑ j∈Finset.range lanes,radix^j)*(radix-1)+1=radix^lanes := by
    induction lanes with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,add_mul,pow_succ]
      have scale := congrArg (radix^n * ·) (Nat.sub_add_cancel (by decide : 1≤radix))
      linarith only [ih,scale]
  rw [mask,←identity,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0<radix-1)]

private theorem mask_succ (lanes : ℕ) : mask (lanes+1)=radix*mask lanes+1 := by
  rw [mask_eq_sum,mask_eq_sum,Finset.sum_range_succ']
  simp only [pow_succ',←Finset.mul_sum,pow_zero]

private theorem mask_bit {lanes offset : ℕ} (inRange : offset<lanes) :
    (mask lanes).testBit (16*offset)=true := by
  induction lanes generalizing offset with
  | zero => omega
  | succ lanes ih =>
    rw [mask_succ,Nat.testBit_two_pow_mul_add _ (by decide : 1<2^16)]
    cases offset with
    | zero => simp
    | succ offset =>
      rw [ite_eq_right (by omega),show 16*(offset+1)-16=16*offset by omega]
      exact ih (by omega)

def check (lanes cap packed : ℕ) : Bool := above packed cap 16 &&& mask lanes == 0

theorem digit_le_of_check {lanes cap packed offset : ℕ} (capRange : cap<2^16)
    (accepted : check lanes cap packed=true) (inRange : offset<lanes) :
    digit packed offset ≤ cap := by
  have zero := congrArg (fun w : ℕ => w.testBit (16*offset)) (beq_iff_eq.mp accepted)
  rw [Nat.testBit_and,mask_bit inRange,Bool.and_true,above_bit,Nat.mod_eq_of_lt capRange,Nat.zero_testBit] at zero
  exact Nat.le_of_not_gt (of_decide_eq_false zero)


private partial def readWords (data : ByteArray) (first count : ℕ) : ℕ :=
  if count=0 then 0
  else if count=1 then
    (data.get! (2*first)).toNat + 256*(data.get! (2*first+1)).toNat
  else
    let left := count/2
    readWords data first left + (readWords data (first+left) (count-left) <<< (16*left))

open Lean Elab Term in
elab "fiveStages%" path:str "," first:num "," count:num : term => do
  let data ← IO.FS.readBinFile path.getString
  let lo := first.getNat
  let n := count.getNat
  unless 2*(lo+n) ≤ data.size do
    throwError "five-column witness tape does not contain the requested slice"
  return mkRawNatLit (readWords data lo n)

#print axioms digit_le_of_check

end OppermannP2.HalfTerminalFive.StageCap
