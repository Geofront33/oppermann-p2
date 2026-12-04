import OppermannP2.Analytic.MobiusCutReplay

/-! Resume an integer quotient sum from an already checked short chunk. -/

namespace OppermannP2.MobiusChebyshev

open private OppermannP2.MobiusChebyshev.sumFrom from
  OppermannP2.Analytic.MobiusMertensQuotientReplay
open private excluded from OppermannP2.Analytic.MobiusCutReplay
open ButheTransfer (wideLogWords)

structure IntegerCarry where
  next : ℕ
  value : ℤ
  deriving DecidableEq

def IntegerCarry.step (n : ℕ) (read : ℕ → ℤ) (s : IntegerCarry) : IntegerCarry :=
  if n<s.next then s else
    let last := quotientEnd n s.next
    ⟨last+1,s.value+((last+1-s.next:ℕ):ℤ)*read (n/s.next)⟩

def IntegerCarry.advance (n : ℕ) (read : ℕ → ℤ) : ℕ → IntegerCarry → IntegerCarry
  | 0,s => s
  | count+1,s => advance n read count (s.step n read)

theorem IntegerCarry.advance_add (n : ℕ) (read : ℕ → ℤ) (first rest : ℕ) (s : IntegerCarry) :
    advance n read (first+rest) s = advance n read rest (advance n read first s) := by
  induction first generalizing s with
  | zero => simp [advance]
  | succ first ih => rw [Nat.succ_add,advance,advance,ih]

private theorem sum_past {n first fuel : ℕ} {read : ℕ → ℤ} {acc : ℤ} (stop : n<first) :
    OppermannP2.MobiusChebyshev.sumFrom n read first acc fuel = acc := by
  cases fuel <;> simp [OppermannP2.MobiusChebyshev.sumFrom,stop]

private theorem sum_succ (n : ℕ) (read : ℕ → ℤ) (count : ℕ) (s : IntegerCarry) :
    OppermannP2.MobiusChebyshev.sumFrom n read s.next s.value (count+1) =
      OppermannP2.MobiusChebyshev.sumFrom n read (s.step n read).next (s.step n read).value count := by
  by_cases done : n<s.next
  · rw [sum_past done, IntegerCarry.step,ite_eq_left done,sum_past done]
  · simp only [IntegerCarry.step,OppermannP2.MobiusChebyshev.sumFrom,ite_eq_right done]
    cases s.value+((quotientEnd n s.next+1-s.next:ℕ):ℤ)*read (n/s.next) <;> rfl

private theorem sum_advance (n : ℕ) (read : ℕ → ℤ) (first rest : ℕ) (s : IntegerCarry) :
    OppermannP2.MobiusChebyshev.sumFrom n read s.next s.value (first+rest) =
      OppermannP2.MobiusChebyshev.sumFrom n read (s.advance n read first).next (s.advance n read first).value rest := by
  induction first generalizing s with
  | zero => simp [IntegerCarry.advance]
  | succ first ih => rw [Nat.succ_add,sum_succ,IntegerCarry.advance,ih]

theorem excluded_of_chunks {n cap k rounds : ℕ} {read : ℕ → ℤ} {out : IntegerCarry}
    (room : rounds≤n/k)
    (replay : IntegerCarry.advance (n/k) read rounds ⟨cutAt n cap/k+1,0⟩=out)
    (finished : n/k<out.next) : excluded n cap read k = out.value := by
  let s : IntegerCarry := ⟨cutAt n cap/k+1,0⟩
  have eq := sum_advance (n/k) read rounds (n/k-rounds) s
  simp only [Nat.add_sub_of_le room] at eq
  rw [show s.advance (n/k) read rounds=out from replay,sum_past finished] at eq
  exact eq

theorem cutSmall_of_excluded {n cap k : ℕ} {read : ℕ → ℤ} {s : PsiCarry} {value : ℤ}
    (cursor : s.next=k) (available : k≤cutAt n cap) (power : IsPrimePow k)
    (verified : excluded n cap read k=value) :
    cutSmall n cap read s =
      let word := wideLogWords k.minFac
      let price := scaleWord (1-value) (2*(word.1:ℤ),2*(word.2:ℤ))
      ⟨k+1,s.low+price.1,s.high+price.2⟩ := by
  rw [cutSmall,cursor,ite_eq_right (Nat.not_lt_of_ge available),cutCorrection,ite_eq_left power,
    verified]

def cutSmallCached (n cap first last : ℕ) (weights : ℕ → ℤ) (s : PsiCarry) : PsiCarry :=
  if first≤s.next ∧ s.next≤last ∧ s.next≤cutAt n cap then
    let price := if IsPrimePow s.next then
      let word := wideLogWords s.next.minFac
      scaleWord (1-weights s.next) (2*(word.1:ℤ),2*(word.2:ℤ))
    else (0,0)
    ⟨s.next+1,s.low+price.1,s.high+price.2⟩
  else s

theorem cutSmallCached_correct {n cap first last : ℕ} {read : ℕ → ℤ} {weights : ℕ → ℤ}
    (fit : n<2^37) (valid : ∀ q≤cap, read q=mertens q)
    (entries : ∀ k, first≤k → k≤last → IsPrimePow k → excluded n cap read k=weights k)
    {s : PsiCarry} (state : SmallCorrect n cap s) :
    SmallCorrect n cap (cutSmallCached n cap first last weights s) := by
  by_cases within : first≤s.next ∧ s.next≤last ∧ s.next≤cutAt n cap
  · have agrees : cutSmallCached n cap first last weights s=cutSmall n cap read s := by
      rw [cutSmallCached,ite_eq_left within,cutSmall,ite_eq_right (Nat.not_lt_of_ge within.2.2)]
      by_cases power : IsPrimePow s.next
      · simp only [cutCorrection,ite_eq_left power,entries s.next within.1 within.2.1 power]
      · simp only [cutCorrection,ite_eq_right power]
    rw [agrees]
    exact cutSmall_step fit valid state
  · simpa only [cutSmallCached,ite_eq_right within] using state

#print axioms excluded_of_chunks
#print axioms cutSmall_of_excluded
#print axioms cutSmallCached_correct

end OppermannP2.MobiusChebyshev
