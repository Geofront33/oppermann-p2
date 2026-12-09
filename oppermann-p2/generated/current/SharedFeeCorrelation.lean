import OppermannP2.Analytic.FourierRadixCertificate

/-! Reuse the verified carry-free radix product for the translated tail fee. -/

namespace OppermannP2.FiniteFeeChord

open Finset Polynomial FourierRadixCertificate

def reversedWords (len : ℕ) (words : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j<len then words (len-1-j) else 0

def clippedRates (len : ℕ) (rates : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j<len then rates j else 0

def tailProduct (bits height len : ℕ) (words rates : ℕ → ℕ) : ℕ :=
  packBits bits height (clippedRates len rates)*packBits bits height (reversedWords len words)

/-- One packed multiplication provides each translated suffix payment.
The offsets can be chosen after the product has been checked. -/
theorem tail_correlation {bits height len offset : ℕ} (words rates : ℕ → ℕ)
    (fits : len≤2^height) (inside : offset<len)
    (carryFree : pack 1 height (clippedRates len rates)*pack 1 height (reversedWords len words) < 2^bits) :
    readDigit (tailProduct bits height len words rates) bits (len-1-offset) =
      ∑ j ∈ range (len-offset), rates j*words (offset+j) := by
  let ratePoly := digitPolynomial height (clippedRates len rates)
  let wordPoly := digitPolynomial height (reversedWords len words)
  have small : (ratePoly*wordPoly).eval 1<2^bits := by
    simpa only [ratePoly,wordPoly,eval_mul,eval_digitPolynomial] using carryFree
  have value : (ratePoly*wordPoly).eval (2^bits)=tailProduct bits height len words rates := by
    simp only [ratePoly,wordPoly,eval_mul,eval_digitPolynomial,tailProduct,packBits_eq]
  rw [←value,←readDigit_of_eval _ _ _ small,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (len-1-offset).succ=len-offset by omega]
  apply sum_congr rfl
  intro j member
  have stays := mem_range.mp member
  have first : j<len := by omega
  have second : len-1-offset-j<len := by omega
  simp only [ratePoly,wordPoly,coeff_digitPolynomial,clippedRates,reversedWords,
    ite_eq_left (first.trans_le fits),ite_eq_left (second.trans_le fits),
    ite_eq_left first,ite_eq_left second,
    show len-1-(len-1-offset-j)=offset+j by omega]

/-- Directed upper bound on the negative second differences of a readout. -/
def lowerCurvatureCheck (last error : ℕ) (read : ℕ → ℕ) : Bool :=
  (List.range (last-1)).all fun j => decide (2*read (j+1) ≤ read (j+2)+read j+error)

theorem lowerCurvatureCheck_sound {last error : ℕ} {read : ℕ → ℕ}
    (checked : lowerCurvatureCheck last error read=true) :
    ∀ j, j+2≤last → -(error:ℤ)≤(read (j+2):ℤ)-2*(read (j+1):ℤ)+(read j:ℤ) := by
  intro j before
  have selected : j ∈ List.range (last-1) := List.mem_range.mpr (by omega)
  have line : 2*read (j+1)≤read (j+2)+read j+error :=
    of_decide_eq_true (List.all_eq_true.mp checked j selected)
  omega

#print axioms tail_correlation
#print axioms lowerCurvatureCheck_sound

end OppermannP2.FiniteFeeChord
