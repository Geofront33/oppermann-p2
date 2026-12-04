import OppermannP2.Analytic.MobiusCutChebyshev
import OppermannP2.Analytic.MobiusMertensQuotientReplay
import OppermannP2.Analytic.MobiusPsiReplay

/-! Directed words for the two sums after truncated Möbius cancellation. -/

namespace OppermannP2.MobiusChebyshev

open Real Finset ArithmeticFunction
open ButheTransfer (wideLogWords wideLogWords_sound)
open ExplicitChebyshevButhe (logDen)
open private log_Icc_eq_factorial from OppermannP2.Analytic.MobiusCutChebyshev
open private sumFrom sumFrom_eq from OppermannP2.Analytic.MobiusMertensQuotientReplay

def cutAt (n cap : ℕ) := n/(cap+1)

private theorem quotient_below {n cap k : ℕ} (high : cutAt n cap < k) : n/k ≤ cap := by
  have kp : 0 < k := (Nat.zero_le _).trans_lt high
  apply Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul kp).mpr ?_)
  have h := (Nat.div_lt_iff_lt_mul (Nat.succ_pos cap)).mp high
  simpa only [Nat.mul_comm] using h

private def logRangeWords (first last : ℕ) : ℤ × ℤ :=
  let small := logFactorialWords (first-1)
  let large := logFactorialWords last
  (large.1-small.2,large.2-small.1)

private theorem logRangeWords_sound {first last : ℕ} (lower : 1<first)
    (fits : first≤last) (bound : last<2^37) :
    ((logRangeWords first last).1:ℝ) ≤ factorialDen*(∑ d ∈ Icc first last, Real.log d) ∧
    factorialDen*(∑ d ∈ Icc first last, Real.log d) ≤ ((logRangeWords first last).2:ℝ) := by
  have sp : 0<first-1 := by omega
  have lp : 0<last := (zero_lt_one.trans lower).trans_le fits
  have sf : (first-1).log2≤36 := Nat.lt_succ_iff.mp ((Nat.log2_lt sp.ne').mpr (by omega))
  have lf : last.log2≤36 := Nat.lt_succ_iff.mp ((Nat.log2_lt lp.ne').mpr bound)
  have sw := logFactorialWords_sound sp sf
  have lw := logFactorialWords_sound lp lf
  have diff : ∑ d ∈ Icc first last, Real.log d = Real.log last.factorial-Real.log (first-1).factorial := by
    have eq := sum_cut (fun d : ℕ => Real.log d) (cut:=first-1) (n:=last) (by omega)
    rw [log_Icc_eq_factorial,log_Icc_eq_factorial, Nat.sub_add_cancel (by omega : 1≤first)] at eq
    linarith only [eq]
  rw [diff,mul_sub]
  simp only [logRangeWords,Int.cast_sub]
  exact ⟨sub_le_sub lw.1 sw.2,sub_le_sub lw.2 sw.1⟩

def cutMain (n _cap : ℕ) (read : ℕ → ℤ) (s : PsiCarry) : PsiCarry :=
  if n<s.next then s else
    let last := quotientEnd n s.next
    let price := scaleWord (read (n/s.next)) (logRangeWords s.next last)
    ⟨last+1,s.low+price.1,s.high+price.2⟩

noncomputable def mainValue (n cap stop : ℕ) : ℝ :=
  ∑ d ∈ Icc (cutAt n cap+1) stop, (mertens (n/d):ℝ)*Real.log d

def MainCorrect (n cap : ℕ) (s : PsiCarry) : Prop :=
  cutAt n cap+1≤s.next ∧ s.next≤n+1 ∧
    (s.low:ℝ)≤factorialDen*mainValue n cap (s.next-1) ∧
    factorialDen*mainValue n cap (s.next-1)≤(s.high:ℝ)

theorem cutMain_start {n cap : ℕ} : MainCorrect n cap ⟨cutAt n cap+1,0,0⟩ := by
  have h : cutAt n cap≤n := Nat.div_le_self ..
  simp [MainCorrect,mainValue,h]

theorem cutMain_step {n cap : ℕ} {read : ℕ → ℤ} (fit : n<2^37) (cutPos : 0<cutAt n cap)
    (valid : ∀ q≤cap, read q=mertens q) {s : PsiCarry} (start : MainCorrect n cap s) :
    MainCorrect n cap (cutMain n cap read s) := by
  unfold cutMain
  split
  · exact start
  · rename_i running
    obtain ⟨first,_,lo,hi⟩ := start
    have available : s.next≤n := Nat.le_of_not_gt running
    have positive : 0<s.next := by omega
    let last := quotientEnd n s.next
    let q := n/s.next
    have ⟨grow,lastFit,same⟩ := quotientEnd_spec positive available
    have readOK : read q=mertens q := valid q (quotient_below (by omega))
    let value (d : ℕ) : ℝ := (mertens (n/d):ℝ)*Real.log d
    have constant (k : ℕ) (hk : k ∈ Icc s.next last) : n/k=q := by
      obtain ⟨lower,upper⟩ := mem_Icc.mp hk
      have equal : n/last=q := same
      refine le_antisymm (Nat.div_le_div_left lower positive) ?_
      rw [←equal]
      exact Nat.div_le_div_left upper (positive.trans_le lower)
    have piece : (∑ d ∈ Icc s.next last, value d) =
        (read q:ℝ)*(∑ d ∈ Icc s.next last, Real.log d) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro d hd
      simp only [value,constant d hd,readOK]
    have split : Icc (cutAt n cap+1) last = Icc (cutAt n cap+1) (s.next-1) ∪ Icc s.next last := by
      ext k
      simp only [mem_Icc,mem_union]
      omega
    have separate : Disjoint (Icc (cutAt n cap+1) (s.next-1)) (Icc s.next last) :=
      disjoint_left.mpr (by simp only [mem_Icc]; omega)
    have joined : mainValue n cap last = mainValue n cap (s.next-1) +
        (read q:ℝ)*(∑ d ∈ Icc s.next last, Real.log d) := by
      rw [mainValue,split,sum_union separate]
      change mainValue n cap (s.next-1) + ∑ d ∈ Icc s.next last, value d = _
      rw [piece]
    have words := logRangeWords_sound (by omega : 1<s.next) grow (lastFit.trans_lt fit)
    have prices := scaleWord_sound (read q) words.1 words.2
    change MainCorrect n cap ⟨last+1,s.low+_,s.high+_⟩
    simp only [MainCorrect,Nat.add_sub_cancel]
    refine ⟨by omega,by omega,?_⟩
    rw [joined,mul_add,mul_left_comm (factorialDen:ℝ)]
    simp only [Int.cast_add]
    exact ⟨add_le_add lo prices.1,add_le_add hi prices.2⟩

private def excluded (n cap : ℕ) (read : ℕ → ℤ) (k : ℕ) : ℤ :=
  sumFrom (n/k) read (cutAt n cap/k+1) 0 (n/k)

private theorem excluded_eq {n cap k : ℕ} {read : ℕ → ℤ} (kpos : 0<k)
    (valid : ∀ q≤cap, read q=mertens q) :
    excluded n cap read k = ∑ d ∈ Icc (cutAt n cap/k+1) (n/k), mertens ((n/k)/d) := by
  simp only [excluded,sumFrom_eq,zero_add]
  rw [quotientSum_eq (n/k) read (first:=cutAt n cap/k+1) (fuel:=n/k)
    (Nat.succ_pos _) (by rw [Nat.add_sub_add_right]; exact Nat.sub_le _ _)]
  apply sum_congr rfl
  intro d hd
  have bigger : cutAt n cap < k*d := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul kpos).mp (Nat.lt_of_succ_le (mem_Icc.mp hd).1)
  rw [Nat.div_div_eq_div_mul]
  exact valid _ (quotient_below bigger)

def cutCorrection (n cap : ℕ) (read : ℕ → ℤ) (k : ℕ) : ℤ×ℤ :=
  if IsPrimePow k then
    let words := wideLogWords k.minFac
    scaleWord (1-excluded n cap read k) (2*(words.1:ℤ),2*(words.2:ℤ))
  else (0,0)

noncomputable def correctionValue (n cap k : ℕ) : ℝ :=
  Λ k*(1-(∑ d ∈ Icc (cutAt n cap/k+1) (n/k), mertens ((n/k)/d):ℤ):ℝ)

theorem correction_sound {n cap k : ℕ} {read : ℕ → ℤ} (kpos : 0<k) (fit : k<2^37)
    (valid : ∀ q≤cap, read q=mertens q) :
    ((cutCorrection n cap read k).1:ℝ)≤factorialDen*correctionValue n cap k ∧
    factorialDen*correctionValue n cap k≤((cutCorrection n cap read k).2:ℝ) := by
  by_cases power : IsPrimePow k
  · have mp := Nat.minFac_pos k
    have mf : k.minFac.log2≤36 := Nat.lt_succ_iff.mp ((Nat.log2_lt mp.ne').mpr
      ((Nat.minFac_le (by omega : 0<k)).trans_lt fit))
    have words := wideLogWords_sound mp mf
    have dp : (0:ℝ)<logDen := by exact_mod_cast (by decide : 0<logDen)
    have lo := mul_le_mul_of_nonneg_left ((div_le_iff₀ dp).mp words.1) (by norm_num : (0:ℝ)≤2)
    have hi := mul_le_mul_of_nonneg_left ((le_div_iff₀ dp).mp words.2.1) (by norm_num : (0:ℝ)≤2)
    let word : ℤ×ℤ := (2*((wideLogWords k.minFac).1:ℤ),2*((wideLogWords k.minFac).2:ℤ))
    have bounds : (word.1:ℝ) ≤ factorialDen*Real.log k.minFac ∧
        factorialDen*Real.log k.minFac ≤ (word.2:ℝ) := by
      have denom : (factorialDen:ℝ) = 2*(logDen:ℝ) := by exact_mod_cast (by rfl : factorialDen=2*logDen)
      rw [denom]
      simp only [word,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
      rw [mul_assoc,mul_comm (logDen:ℝ)]
      exact ⟨lo,hi⟩
    have result := scaleWord_sound (1-excluded n cap read k) (bounds:=word) bounds.1 bounds.2
    rw [cutCorrection, ite_eq_left power, correctionValue, vonMangoldt_apply, ite_eq_left power,
      ← excluded_eq kpos valid]
    have equal : (factorialDen:ℝ)*(Real.log k.minFac*(1-(excluded n cap read k:ℝ))) =
        (((1-excluded n cap read k):ℤ):ℝ)*(factorialDen*Real.log k.minFac) := by
      simp only [Int.cast_sub,Int.cast_one]
      ring
    rw [equal]
    exact result
  · simp [cutCorrection,power,correctionValue,vonMangoldt_apply]

def cutSmall (n cap : ℕ) (read : ℕ → ℤ) (s : PsiCarry) : PsiCarry :=
  if cutAt n cap<s.next then s else
    let price := cutCorrection n cap read s.next
    ⟨s.next+1,s.low+price.1,s.high+price.2⟩

noncomputable def smallValue (n cap stop : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 stop, correctionValue n cap k

def SmallCorrect (n cap : ℕ) (s : PsiCarry) : Prop :=
  1≤s.next ∧ s.next≤cutAt n cap+1 ∧
    (s.low:ℝ)≤factorialDen*smallValue n cap (s.next-1) ∧
    factorialDen*smallValue n cap (s.next-1)≤(s.high:ℝ)

theorem cutSmall_start {n cap : ℕ} : SmallCorrect n cap PsiCarry.start := by
  simp [SmallCorrect,PsiCarry.start,smallValue]

theorem cutSmall_step {n cap : ℕ} {read : ℕ → ℤ} (fit : n<2^37)
    (valid : ∀ q≤cap, read q=mertens q) {s : PsiCarry} (start : SmallCorrect n cap s) :
    SmallCorrect n cap (cutSmall n cap read s) := by
  unfold cutSmall
  split
  · exact start
  · rename_i running
    obtain ⟨first,_,lo,hi⟩ := start
    have current : s.next≤cutAt n cap := Nat.le_of_not_gt running
    have top : s.next<2^37 := (current.trans (Nat.div_le_self ..)).trans_lt fit
    have piece := correction_sound (n:=n) (cap:=cap) (k:=s.next) first top valid
    have joined : smallValue n cap s.next = smallValue n cap (s.next-1)+correctionValue n cap s.next := by
      have sets : Icc 1 s.next = insert s.next (Icc 1 (s.next-1)) := by
        ext k
        simp only [mem_Icc,mem_insert]
        omega
      unfold smallValue
      rw [sets,Finset.sum_insert (by simp only [mem_Icc]; omega),add_comm]
    simp only [SmallCorrect,Nat.add_sub_cancel]
    refine ⟨by omega,by omega,?_⟩
    rw [joined,mul_add]
    simp only [Int.cast_add]
    exact ⟨add_le_add lo piece.1,add_le_add hi piece.2⟩

def walk (step : PsiCarry → PsiCarry) : ℕ → PsiCarry → PsiCarry
  | 0,s => s
  | count+1,s => walk step count (step s)

theorem walk_correct {step : PsiCarry → PsiCarry} {P : PsiCarry → Prop}
    (preserve : ∀ {s}, P s → P (step s)) (count : ℕ) {s : PsiCarry} (initial : P s) :
    P (walk step count s) := by
  induction count generalizing s with
  | zero => exact initial
  | succ count ih => exact ih (preserve initial)

theorem cut_readout {n cap : ℕ} {main small : PsiCarry}
    (hmain : MainCorrect n cap main) (done : main.next=n+1)
    (hsmall : SmallCorrect n cap small) (finished : small.next=cutAt n cap+1) :
    ((main.low+small.low:ℤ):ℝ)≤factorialDen*Chebyshev.psi (n:ℝ) ∧
    factorialDen*Chebyshev.psi (n:ℝ)≤((main.high+small.high:ℤ):ℝ) := by
  obtain ⟨_,_,l1,u1⟩ := hmain
  obtain ⟨_,_,l2,u2⟩ := hsmall
  simp only [done,finished,Nat.add_sub_cancel] at l1 u1 l2 u2
  have eq : Chebyshev.psi (n:ℝ) = mainValue n cap n+smallValue n cap (cutAt n cap) :=
    psi_eq_cut_mertens n (cutAt n cap) (Nat.div_le_self ..)
  rw [eq,mul_add]
  simp only [Int.cast_add]
  exact ⟨add_le_add l1 l2,add_le_add u1 u2⟩

theorem cut_absolute_error {n cap error : ℕ} {main small : PsiCarry}
    (hmain : MainCorrect n cap main) (done : main.next=n+1)
    (hsmall : SmallCorrect n cap small) (finished : small.next=cutAt n cap+1)
    (lower : (factorialDen:ℤ)*((n:ℤ)-error)≤main.low+small.low)
    (upper : main.high+small.high≤(factorialDen:ℤ)*((n:ℤ)+error)) :
    |Chebyshev.psi (n:ℝ)-(n:ℝ)|≤error := by
  obtain ⟨lo,hi⟩ := cut_readout hmain done hsmall finished
  have dpos : (0:ℝ)<factorialDen := by exact_mod_cast (by decide : 0<factorialDen)
  have lower' : (((factorialDen:ℤ)*((n:ℤ)-error):ℤ):ℝ) ≤ ((main.low+small.low:ℤ):ℝ) :=
    Int.cast_le.mpr lower
  have upper' : ((main.high+small.high:ℤ):ℝ) ≤ (((factorialDen:ℤ)*((n:ℤ)+error):ℤ):ℝ) :=
    Int.cast_le.mpr upper
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast] at lower' upper' lo hi
  have a := (mul_le_mul_iff_of_pos_left dpos).mp (lower'.trans lo)
  have b := (mul_le_mul_iff_of_pos_left dpos).mp (hi.trans upper')
  refine abs_le.mpr ⟨?_,?_⟩ <;> linarith only [a,b]

#print axioms cutMain_step
#print axioms correction_sound
#print axioms cut_absolute_error

end OppermannP2.MobiusChebyshev
