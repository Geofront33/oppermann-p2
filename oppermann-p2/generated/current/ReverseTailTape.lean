import SharedFeeCorrelation

/-! Read a physical tail directly from the reversed word used in its radix product. -/

namespace OppermannP2.FiniteFeeChord

open Finset FourierRadixCertificate

private theorem sum_readDigit (bits length word : ℕ) :
    ∑ i ∈ range length, readDigit word bits i * (2^bits)^i = word % (2^bits)^length := by
  induction length with
  | zero => simp [Nat.mod_one]
  | succ length ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ]
    simp only [readDigit, Nat.shiftRight_eq_div_pow, pow_mul, Nat.mul_comm]

theorem sum_readDigits_eq_mod (bits length word : ℕ) :
    ∑ i ∈ range length, readDigit word bits i * (2^bits)^i = word % (2^bits)^length :=
  sum_readDigit bits length word

theorem packBits_readDigit (bits height word : ℕ) :
    packBits bits height (readDigit word bits) = word % 2^(bits*2^height) := by
  rw [packBits_eq, pack_eq_sum, sum_readDigit, pow_mul]

def reverseTailAt (bits support word index : ℕ) : ℕ :=
  if index < support then readDigit word bits (support-1-index) else 0

theorem reverseTailAt_read {bits support word index : ℕ} (live : index < support) :
    reverseTailAt bits support word index = readDigit word bits (support-1-index) := by
  rw [reverseTailAt, ite_eq_left live]

theorem packBits_reverseTailAt {bits height support word : ℕ} (fits : support ≤ 2^height)
    (bound : word < 2^(bits*support)) :
    packBits bits height (reversedWords support (reverseTailAt bits support word)) = word := by
  have reads : reversedWords support (reverseTailAt bits support word) = readDigit word bits := by
    funext i
    by_cases live : i < support
    · have reverseLive : support-1-i < support := by omega
      rw [reversedWords, ite_eq_left live, reverseTailAt_read reverseLive, show support-1-(support-1-i)=i by omega]
    · have exponent := Nat.mul_le_mul_left bits (Nat.le_of_not_gt live)
      have small := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) exponent)
      rw [reversedWords, ite_eq_right live, readDigit, Nat.shiftRight_eq_zero _ _ small, Nat.zero_mod]
  rw [reads, packBits_readDigit, Nat.mod_eq_of_lt]
  exact bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.mul_le_mul_left bits fits))

theorem readDigit_mod {bits length word i : ℕ} (live : i < length) :
    readDigit (word % 2^(bits*length)) bits i = readDigit word bits i := by
  simp only [readDigit, Nat.shiftRight_eq_div_pow]
  have length_split : (2:ℕ)^(bits*length) = 2^(bits*i)*2^(bits*(length-i)) := by
    rw [←pow_add, ←Nat.mul_add, Nat.add_sub_of_le live.le]
  rw [length_split, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt live))

theorem readDigit_slice {bits start length word i : ℕ} (live : i < length) :
    readDigit ((word >>> (bits*start)) % 2^(bits*length)) bits i = readDigit word bits (start+i) := by
  rw [readDigit_mod live, readDigit, readDigit, Nat.mul_add, Nat.shiftRight_add]

/-- Physical `start` is measured from the forward beginning of the tail. -/
def reverseTailPage (bits support word start length : ℕ) : ℕ :=
  (word >>> (bits*(support-(start+length)))) % 2^(bits*length)

theorem reverseTailPage_at {bits support word start length i : ℕ}
    (fits : start+length ≤ support) (live : i < length) :
    reverseTailAt bits length (reverseTailPage bits support word start length) i =
      reverseTailAt bits support word (start+i) := by
  have index : length-1-i < length := by omega
  rw [reverseTailAt_read live, reverseTailAt_read (show start+i < support by omega), reverseTailPage,
    readDigit_slice index, show support-(start+length)+(length-1-i)=support-1-(start+i) by omega]

namespace Zero800

def tailAt (word j : ℕ) : ℕ := reverseTailAt 128 35678 word j

theorem tailAt_packed {word : ℕ} (bound : word < 2^(128*35678)) :
    packBits 128 16 (reversedWords 35678 (tailAt word)) = word :=
  packBits_reverseTailAt (by decide) bound

def tailPage (word start length : ℕ) : ℕ := reverseTailPage 128 35678 word start length

theorem tailPage_at {word start length i : ℕ} (fits : start+length ≤ 35678) (live : i < length) :
    readDigit (tailPage word start length) 128 (length-1-i) = tailAt word (start+i) := by
  simpa only [tailPage, tailAt, reverseTailAt_read live] using reverseTailPage_at (word:=word) (bits:=128) fits live

end Zero800

#print axioms Zero800.tailAt_packed
#print axioms Zero800.tailPage_at

end OppermannP2.FiniteFeeChord
