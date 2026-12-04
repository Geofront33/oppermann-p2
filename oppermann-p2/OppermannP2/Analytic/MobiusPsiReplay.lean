import OppermannP2.Analytic.MobiusLogFactorial
import OppermannP2.Analytic.MobiusQuotient

/-! A directed fixed-point replay of the grouped Chebyshev formula. -/

namespace OppermannP2.MobiusChebyshev

open Finset Real
open scoped ArithmeticFunction.Moebius

def scaleWord (weight : ℤ) (bounds : ℤ × ℤ) : ℤ × ℤ :=
  if 0 ≤ weight then (weight*bounds.1,weight*bounds.2)
  else (weight*bounds.2,weight*bounds.1)

theorem scaleWord_sound (weight : ℤ) {bounds : ℤ×ℤ} {x : ℝ}
    (lo : (bounds.1:ℝ) ≤ x) (hi : x ≤ (bounds.2:ℝ)) :
    ((scaleWord weight bounds).1:ℝ) ≤ (weight:ℝ)*x ∧
      (weight:ℝ)*x ≤ ((scaleWord weight bounds).2:ℝ) := by
  by_cases nonnegative : 0 ≤ weight
  · have w : 0 ≤ (weight:ℝ) := by exact_mod_cast nonnegative
    simpa only [scaleWord,ite_eq_left nonnegative,Int.cast_mul] using
      ⟨mul_le_mul_of_nonneg_left lo w,mul_le_mul_of_nonneg_left hi w⟩
  · have w : (weight:ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge nonnegative).le
    simpa only [scaleWord,ite_eq_right nonnegative,Int.cast_mul] using
      ⟨mul_le_mul_of_nonpos_left hi w,mul_le_mul_of_nonpos_left lo w⟩

structure PsiCarry where
  next : ℕ
  low : ℤ
  high : ℤ
  deriving DecidableEq

def PsiCarry.start : PsiCarry := ⟨1,0,0⟩

def PsiCarry.step (n : ℕ) (read : ℕ → ℤ) (s : PsiCarry) : PsiCarry :=
  if n < s.next then s else
    let last := quotientEnd n s.next
    let words := scaleWord (read last - read (s.next-1)) (logFactorialWords (n/s.next))
    ⟨last+1,s.low+words.1,s.high+words.2⟩

private noncomputable def cumulative (n t : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 t, (μ d : ℝ)*log (n/d).factorial

def PsiCarry.Correct (n : ℕ) (read : ℕ → ℤ) (s : PsiCarry) : Prop :=
  1 ≤ s.next ∧ s.next ≤ n+1 ∧ read (s.next-1)=mertens (s.next-1) ∧
    (s.low:ℝ) ≤ factorialDen*cumulative n (s.next-1) ∧
    factorialDen*cumulative n (s.next-1) ≤ (s.high:ℝ)

theorem PsiCarry.start_correct {n : ℕ} {read : ℕ → ℤ} (zero : read 0 = mertens 0) :
    PsiCarry.start.Correct n read := by simp [Correct,start,cumulative,zero]

theorem PsiCarry.step_correct {n : ℕ} {read : ℕ → ℤ} (fit : n < 2^37)
    (valid : ∀ k, 0<k → read (n/k)=mertens (n/k)) {s : PsiCarry}
    (good : s.Correct n read) : (s.step n read).Correct n read := by
  unfold step
  split
  · exact good
  · rename_i running
    obtain ⟨positive,_,prior,lo,hi⟩ := good
    have available : s.next ≤ n := Nat.le_of_not_gt running
    let last := quotientEnd n s.next
    let q := n/s.next
    have qpos : 0<q := (Nat.le_div_iff_mul_le positive).mpr (by simpa using available)
    have qfit : q.log2 ≤ 36 := by
      have h : q < 2^37 := (Nat.div_le_self n s.next).trans_lt fit
      exact Nat.lt_succ_iff.mp ((Nat.log2_lt qpos.ne').mpr h)
    obtain ⟨grow,endFit,equal⟩ := quotientEnd_spec positive available
    have atLast : read last=mertens last := valid q qpos
    let value (d : ℕ) : ℝ := (μ d : ℝ)*log (n/d).factorial
    have split : Icc 1 last = Icc 1 (s.next-1) ∪ Icc s.next last := by
      ext k
      simp only [mem_Icc,mem_union]
      omega
    have separate : Disjoint (Icc 1 (s.next-1)) (Icc s.next last) :=
      disjoint_left.mpr (by simp only [mem_Icc]; omega)
    have run := quotient_run (fun q => log q.factorial) positive grow rfl equal
    have joined : cumulative n last = cumulative n (s.next-1) +
        (↑(read last-read (s.next-1)):ℝ)*log q.factorial := by
      rw [cumulative,split,sum_union separate]
      change cumulative n (s.next-1) + ∑ d ∈ Icc s.next last, value d = _
      rw [atLast,prior,←run]
    let word := scaleWord (read last-read (s.next-1)) (logFactorialWords q)
    have range := logFactorialWords_sound qpos qfit
    have sums := scaleWord_sound (read last-read (s.next-1)) range.1 range.2
    change (⟨last+1,s.low+word.1,s.high+word.2⟩ : PsiCarry).Correct n read
    simp only [Correct,Nat.add_sub_cancel]
    refine ⟨by omega,by omega,atLast,?_⟩
    rw [joined,mul_add,mul_left_comm (factorialDen:ℝ)]
    simp only [Int.cast_add]
    exact ⟨add_le_add lo sums.1,add_le_add hi sums.2⟩

theorem PsiCarry.readout {n : ℕ} {read : ℕ → ℤ} {s : PsiCarry}
    (good : s.Correct n read) (finished : s.next = n+1) :
    (s.low:ℝ) ≤ factorialDen*Chebyshev.psi (n:ℝ) ∧
      factorialDen*Chebyshev.psi (n:ℝ) ≤ (s.high:ℝ) := by
  obtain ⟨_,_,_,lo,hi⟩ := good
  rw [psi_eq_mobius_factorial]
  simpa only [finished,Nat.add_sub_cancel,cumulative] using And.intro lo hi

def PsiCarry.replay (n : ℕ) (read : ℕ → ℤ) : ℕ → PsiCarry → PsiCarry
  | 0,s => s
  | count+1,s => replay n read count (s.step n read)

theorem PsiCarry.replay_correct {n : ℕ} {read : ℕ → ℤ} (fit : n < 2^37)
    (valid : ∀ k, 0<k → read (n/k)=mertens (n/k)) (count : ℕ) {s : PsiCarry}
    (good : s.Correct n read) : (replay n read count s).Correct n read := by
  induction count generalizing s with
  | zero => exact good
  | succ count ih => exact ih (step_correct fit valid good)

theorem PsiCarry.absolute_error {n error : ℕ} {read : ℕ → ℤ} {s : PsiCarry}
    (good : s.Correct n read) (finished : s.next = n+1)
    (lower : (factorialDen:ℤ)*((n:ℤ)-error) ≤ s.low)
    (upper : s.high ≤ (factorialDen:ℤ)*((n:ℤ)+error)) :
    |Chebyshev.psi (n:ℝ)-(n:ℝ)| ≤ error := by
  obtain ⟨lo,hi⟩ := PsiCarry.readout good finished
  have dpos : (0:ℝ) < factorialDen := by exact_mod_cast (by decide : 0 < factorialDen)
  have lower' : (((factorialDen:ℤ)*((n:ℤ)-error):ℤ):ℝ) ≤ (s.low:ℝ) := Int.cast_le.mpr lower
  have upper' : (s.high:ℝ) ≤ (((factorialDen:ℤ)*((n:ℤ)+error):ℤ):ℝ) := Int.cast_le.mpr upper
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast] at lower' upper'
  have a := (mul_le_mul_iff_of_pos_left dpos).mp (lower'.trans lo)
  have b := (mul_le_mul_iff_of_pos_left dpos).mp (hi.trans upper')
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [a,b]

#print axioms PsiCarry.step_correct
#print axioms PsiCarry.readout
#print axioms PsiCarry.absolute_error

end OppermannP2.MobiusChebyshev
