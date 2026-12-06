import OppermannP2.Analytic.FourierRadixCertificate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-! Finite width-64 Fourier data with a seven-block interval correction.
The analytic comparison to the physical mask is independent of the
integer computation below. -/

namespace OppermannP2.ScoreGroupedFourierArithmetic

open Finset Polynomial FourierRadixCertificate

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Band := Fin 4
/-- The index is the number of ordinary comparison gates besides the interval. -/
abbrev OrdinaryCount := Fin 3

def coefficientScale : ℕ := 10^12
def shiftScale : ℕ := 10^9
def minCycle : ℕ := 2780000
def frequencyCutoff : ℕ := 200000
def blockWidth : ℕ := 64
def dataHeight : ℕ := 13
def centralBlock : ℕ := frequencyCutoff / blockWidth
def correctionLength : ℕ := 7
def correctionStart : ℕ := centralBlock - 3

def slope (band : Band) : ℕ := ![114, 171, 285, 513] band

def roundUp (numerator denominator : ℕ) : ℕ :=
  (numerator + denominator - 1) / denominator

def pointCoefficient (d : ℕ) : ℕ :=
  roundUp (coefficientScale * 100000) (314159 * d) +
    roundUp (coefficientScale * 9 * d) (10 * minCycle^2)

private def nearPoint (adjustment : Option ℕ) (q j : ℕ) : ℕ :=
  let low := q * blockWidth - blockWidth / 2
  let high := q * blockWidth + blockWidth / 2
  let d := low + j
  if d < high && d ≤ frequencyCutoff && d % 2 == 1 then
    let a := pointCoefficient d
    match adjustment with
    | none => a
    | some s => roundUp (a * min 20000 (s*d)) 10000
  else 0

def nearBlock (adjustment : Option ℕ) (q : ℕ) : ℕ :=
  let mass := ((List.range blockWidth).map (nearPoint adjustment q)).sum
  if q == 0 then 2 * mass + (if adjustment.isNone then coefficientScale / 2 else 0) else mass

def endpointBlock (q : ℕ) : ℕ :=
  let first := q * blockWidth - blockWidth / 2 + 1
  let last := min (frequencyCutoff - 1) (q * blockWidth + blockWidth / 2 - 1)
  let count := (last - first) / 2 + 1
  let endpointSum := count * (first + last)
  roundUp (coefficientScale * 100000 * endpointSum) (2 * 314159 * first * last) +
    roundUp (coefficientScale * 9 * endpointSum) (20 * minCycle^2) + 2 * count

def ordinaryBlock (q : ℕ) : ℕ :=
  if q < 16 then nearBlock none q else endpointBlock q

/-- Saturated blocks are shared, including the outward endpoint sum. -/
def intervalBlock (band : Band) (q : ℕ) : ℕ :=
  if q < 4 then nearBlock (some (slope band)) q else 2 * ordinaryBlock q

private theorem slope_lower (band : Band) : 114 ≤ slope band := by
  fin_cases band <;> norm_num [slope]

private theorem sum_scaled (xs : List ℕ) (f : ℕ → ℕ) :
    (xs.map (fun i => 2 * f i)).sum = 2 * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons head tail ih => simp [ih, Nat.mul_add]

/-- The rounded multiplier is exactly two outside the central cells,
not an approximation to two after rounding. -/
theorem nearBlock_saturated (band : Band) {q : ℕ} (hq : 4 ≤ q) :
    nearBlock (some (slope band)) q = 2 * nearBlock none q := by
  have hq0 : q ≠ 0 := by omega
  have point (j : ℕ) : nearPoint (some (slope band)) q j = 2 * nearPoint none q j := by
    have hs : 20000 ≤ slope band * (q * blockWidth - blockWidth/2 + j) := by
      have hd : 20000 ≤ 114 * (q * 64 - 32 + j) := by omega
      exact hd.trans (Nat.mul_le_mul_right _ (slope_lower band))
    unfold nearPoint
    dsimp only
    split_ifs with h
    · rw [min_eq_left hs]
      unfold roundUp
      omega
    · simp
  simp only [nearBlock, beq_iff_eq, hq0, ite_false]
  rw [show nearPoint (some (slope band)) q = fun j => 2 * nearPoint none q j by
    funext j; exact point j]
  exact sum_scaled _ _

/-- The shared generator agrees with direct grouping and outward
rounding at the actual endpoint slopes. -/
theorem intervalBlock_eq_direct (band : Band) (q : ℕ) :
    intervalBlock band q =
      if q < 16 then nearBlock (some (slope band)) q else 2 * endpointBlock q := by
  by_cases hs : q < 4
  · simp [intervalBlock, hs, show q < 16 by omega]
  · have hq : 4 ≤ q := by omega
    simp only [intervalBlock, hs, ite_false, ordinaryBlock]
    split <;> simp [nearBlock_saturated band hq]

private theorem nearPoint_le_twice (band : Band) (q j : ℕ) :
    nearPoint (some (slope band)) q j ≤ 2 * nearPoint none q j := by
  unfold nearPoint
  dsimp only
  split
  · rename_i h
    have step (a s d : ℕ) : roundUp (a*min 20000 (s*d)) 10000 ≤ 2*a := by
      have hle := Nat.mul_le_mul_left a (min_le_left 20000 (s*d))
      unfold roundUp
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul (by norm_num : 0 < (10000 : ℕ))).2
      omega
    apply step
  · simp

private theorem nearBlock_le_twice (band : Band) (q : ℕ) :
    nearBlock (some (slope band)) q ≤ 2 * nearBlock none q := by
  have total (xs : List ℕ) : (xs.map (nearPoint (some (slope band)) q)).sum ≤
      2 * (xs.map (nearPoint none q)).sum := by
    induction xs with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (nearPoint_le_twice band q j) ih
  unfold nearBlock
  dsimp only
  split
  · have h := total (List.range blockWidth)
    change 2 * ((List.range blockWidth).map (nearPoint (some (slope band)) q)).sum + 0 ≤
      2 * (2 * ((List.range blockWidth).map (nearPoint none q)).sum + coefficientScale / 2)
    omega
  · exact total _

theorem intervalBlock_le_twice (band : Band) (q : ℕ) :
    intervalBlock band q ≤ 2 * ordinaryBlock q := by
  by_cases hq : q < 4
  · simpa [intervalBlock, ordinaryBlock, hq, show q < 16 by omega] using nearBlock_le_twice band q
  · simp [intervalBlock, hq]

def blockAddress (i : ℕ) : ℕ := max i centralBlock - min i centralBlock

def ordinaryCoeff (i : ℕ) : ℕ :=
  if i ≤ 2 * centralBlock then ordinaryBlock (blockAddress i) else 0

def intervalCoeff (band : Band) (i : ℕ) : ℕ :=
  if i ≤ 2 * centralBlock then intervalBlock band (blockAddress i) else 0

def shortfall (band : Band) (i : ℕ) : ℕ :=
  2 * ordinaryCoeff (correctionStart+i) - intervalCoeff band (correctionStart+i)

noncomputable def ordinaryPoly := digitPolynomial dataHeight ordinaryCoeff

noncomputable def intervalPoly (band : Band) := digitPolynomial dataHeight (intervalCoeff band)

noncomputable def shortfallPoly (band : Band) : ℕ[X] :=
  ∑ i ∈ range correctionLength, monomial (correctionStart+i) (shortfall band i)

theorem intervalCoeff_le_twice (band : Band) (i : ℕ) :
    intervalCoeff band i ≤ 2 * ordinaryCoeff i := by
  by_cases h : i ≤ 2 * centralBlock
  · simpa [intervalCoeff, ordinaryCoeff, h] using intervalBlock_le_twice band (blockAddress i)
  · simp [intervalCoeff, ordinaryCoeff, h]

/-- The two generators differ only on the seven centered addresses. -/
theorem shortfall_support (band : Band) {i : ℕ}
    (outside : i < correctionStart ∨ correctionStart+correctionLength ≤ i) :
    intervalCoeff band i = 2 * ordinaryCoeff i := by
  by_cases h : i ≤ 2 * centralBlock
  · have large : ¬ blockAddress i < 4 := by
      unfold blockAddress correctionStart correctionLength centralBlock frequencyCutoff blockWidth at *
      simp only [Nat.reduceDiv, Nat.reduceSub, Nat.reduceAdd] at *
      omega
    simp [intervalCoeff, ordinaryCoeff, intervalBlock, h, large]
  · simp [intervalCoeff, ordinaryCoeff, h]

theorem interval_add_shortfall (band : Band) :
    intervalPoly band + shortfallPoly band = ordinaryPoly + ordinaryPoly := by
  ext n
  simp only [coeff_add, intervalPoly, ordinaryPoly, coeff_digitPolynomial]
  by_cases inside : correctionStart ≤ n ∧ n < correctionStart+correctionLength
  · obtain ⟨hlo, hhi⟩ := inside
    have inData : n < 2^dataHeight := by
      unfold correctionStart correctionLength centralBlock frequencyCutoff blockWidth dataHeight at *
      omega
    simp only [ite_eq_left inData]
    have d : n-correctionStart ∈ range correctionLength := mem_range.mpr (by omega)
    have short : (shortfallPoly band).coeff n = shortfall band (n-correctionStart) := by
      simp only [shortfallPoly, finsetSum_coeff, coeff_monomial,
        show ∀ i : ℕ, correctionStart+i = n ↔ i = n-correctionStart by omega, sum_ite_eq', d, ite_true]
    rw [short]
    unfold shortfall
    rw [Nat.add_sub_of_le hlo]
    have h := intervalCoeff_le_twice band n
    omega
  · have short : (shortfallPoly band).coeff n = 0 := by
      unfold shortfallPoly
      rw [finsetSum_coeff]
      apply sum_eq_zero
      intro i hi
      have bound := mem_range.mp hi
      simp [coeff_monomial, show correctionStart+i ≠ n by omega]
    have point := shortfall_support band (i:=n) (by omega)
    by_cases inData : n < 2^dataHeight <;> simp [short, inData, point, two_mul]

def gateCount (g : OrdinaryCount) : ℕ := g.val+1
def windowHeight (g : OrdinaryCount) : ℕ := 13+g.val
def radixBits (g : OrdinaryCount) : ℕ := 96+40*g.val
def windowCenter (g : OrdinaryCount) : ℕ := gateCount g * centralBlock
def targetDigit (g : OrdinaryCount) : ℕ := 2 * windowCenter g

def shiftNumerator (g : OrdinaryCount) (i : ℕ) : ℕ :=
  let origin := windowCenter g
  if i ≤ 2 * origin then
    let mid := blockWidth * (max i origin - min i origin)
    let radius := gateCount g * (blockWidth/2)
    let lo := mid-radius
    let hi := mid+radius
    if lo == 0 then shiftScale else
      min shiftScale (roundUp (shiftScale*704) lo +
        roundUp (shiftScale*9*hi) (10*1260*minCycle))
  else 0

/-- Compute the reciprocal window only once at each address. -/
def windowPair (g : OrdinaryCount) (i : ℕ) : ℕ × ℕ :=
  let w := shiftNumerator g i
  (roundUp (w*w) shiftScale, w)

def windowCoeff (g : OrdinaryCount) (tv : Bool) (i : ℕ) : ℕ :=
  if tv then (windowPair g i).2 else (windowPair g i).1

noncomputable def windowPoly (g : OrdinaryCount) (tv : Bool) :=
  digitPolynomial (windowHeight g) (windowCoeff g tv)

/-- Materialize a natural number once before reusing it in the kernel. -/
def forceNat {α : Type*} (n : ℕ) (use : ℕ → α) : α :=
  match n with
  | 0 => use 0
  | k+1 => use (k+1)

@[simp] theorem forceNat_eq {α : Type*} (n : ℕ) (use : ℕ → α) : forceNat n use = use n := by
  cases n <;> rfl

/-- Add packed masses without repeatedly calculating powers of one. -/
def mass : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | h+1, f => mass h f + mass h (fun i => f (2^h+i))

theorem mass_eq_pack (h : ℕ) (f : ℕ → ℕ) : mass h f = pack 1 h f := by
  induction h generalizing f with
  | zero => rfl
  | succ h ih => simp only [mass, pack, one_pow, one_mul, ih]

private def massBound (bits power height weightHeight : ℕ) (a w : ℕ → ℕ) : Prop :=
  let am := mass height a
  let wc := am^power * mass weightHeight w
  wc < 2^bits ∧ am*wc < 2^bits

private def carryCheckPair (bits power height weightHeight : ℕ) (a w₀ w₁ : ℕ → ℕ) : Bool :=
  forceNat (mass height a) fun am =>
    forceNat (am^power) fun p =>
      let check (w : ℕ → ℕ) := forceNat (mass weightHeight w) fun wm =>
        decide (p*wm < 2^bits) && decide (am*(p*wm) < 2^bits)
      check w₀ && check w₁

private theorem carryCheckPair_iff (bits power height weightHeight : ℕ) (a w₀ w₁ : ℕ → ℕ) :
    carryCheckPair bits power height weightHeight a w₀ w₁ = true ↔
      massBound bits power height weightHeight a w₀ ∧ massBound bits power height weightHeight a w₁ := by
  simp only [carryCheckPair, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq, massBound]

private def carryCheck (g : OrdinaryCount) : Bool :=
  carryCheckPair (radixBits g) g.val dataHeight (windowHeight g) ordinaryCoeff
    (windowCoeff g false) (windowCoeff g true)

private theorem carry_one : carryCheck 0 = true := by decide +kernel
private theorem carry_two : carryCheck 1 = true := by decide +kernel
private theorem carry_three : carryCheck 2 = true := by decide +kernel

private theorem carry_checked (g : OrdinaryCount) : carryCheck g = true := by
  fin_cases g
  · exact carry_one
  · exact carry_two
  · exact carry_three

noncomputable def precursorPoly (g : OrdinaryCount) (tv : Bool) := ordinaryPoly^g.val * windowPoly g tv

noncomputable def mainPoly (g : OrdinaryCount) (tv : Bool) := ordinaryPoly * precursorPoly g tv

private theorem massBound_sound (bits power height weightHeight : ℕ) (a w : ℕ → ℕ)
    (h : massBound bits power height weightHeight a w) :
    let P := digitPolynomial height a
    let Q := P^power * digitPolynomial weightHeight w
    Q.eval 1 < 2^bits ∧ (P*Q).eval 1 < 2^bits := by
  simpa only [massBound, eval_mul, eval_pow, eval_digitPolynomial, mass_eq_pack] using h

private theorem carry_sound (g : OrdinaryCount) (tv : Bool) :
    (precursorPoly g tv).eval 1 < 2^radixBits g ∧ (mainPoly g tv).eval 1 < 2^radixBits g := by
  have h := (carryCheckPair_iff (radixBits g) g.val dataHeight (windowHeight g) ordinaryCoeff
    (windowCoeff g false) (windowCoeff g true)).mp (carry_checked g)
  have htv : massBound (radixBits g) g.val dataHeight (windowHeight g) ordinaryCoeff (windowCoeff g tv) := by
    cases tv
    · exact h.1
    · exact h.2
  dsimp only [mainPoly, precursorPoly, ordinaryPoly, windowPoly]
  exact massBound_sound (radixBits g) g.val dataHeight (windowHeight g) ordinaryCoeff (windowCoeff g tv) htv

noncomputable def weightedPoly (g : OrdinaryCount) (band : Band) (tv : Bool) :=
  precursorPoly g tv * intervalPoly band

structure Digits where
  main : ℕ
  correction : ℕ → ℕ

def digits (g : OrdinaryCount) (ordinary weights : ℕ) : Digits :=
  let precursor := ordinary^g.val * weights
  ⟨readDigit (ordinary*precursor) (radixBits g) (targetDigit g),
    fun i => readDigit precursor (radixBits g) (targetDigit g-correctionStart-i)⟩

def scenarioDigits (g : OrdinaryCount) (tv : Bool) : Digits :=
  let ordinary := packBits (radixBits g) dataHeight ordinaryCoeff
  let weights := packBits (radixBits g) (windowHeight g) (windowCoeff g tv)
  digits g ordinary weights

def correction (band : Band) (data : Digits) : ℕ :=
  (List.range correctionLength).foldl (fun acc i => acc+shortfall band i*data.correction i) 0

theorem correction_eq_sum (band : Band) (data : Digits) :
    correction band data = ∑ i ∈ range correctionLength, shortfall band i*data.correction i := by
  have fold_eq (a : ℕ → ℕ) (n acc : ℕ) :
      (List.range n).foldl (fun sum i => sum+a i) acc = acc + ∑ i ∈ range n, a i := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, add_assoc]
  exact (fold_eq _ _ _).trans (Nat.zero_add _)

private theorem fits_target (g : OrdinaryCount) : correctionStart+correctionLength ≤ targetDigit g+1 := by
  change 3129 ≤ 2 * ((g.val + 1) * 3125) + 1
  omega

private theorem separate_weight (g : OrdinaryCount) (tv : Bool) :
    scenarioDigits g tv = digits g (ordinaryPoly.eval (2^radixBits g))
      ((windowPoly g tv).eval (2^radixBits g)) := by
  let radix := 2^radixBits g
  exact congrArg₂ (digits g)
    ((packBits_eq (radixBits g) dataHeight ordinaryCoeff).trans
      (eval_digitPolynomial radix dataHeight ordinaryCoeff).symm)
    ((packBits_eq (radixBits g) (windowHeight g) (windowCoeff g tv)).trans
      (eval_digitPolynomial radix (windowHeight g) (windowCoeff g tv)).symm)

private theorem combineCorrection (A Q H : ℕ[X]) (band : Band) (k : ℕ) (data : Digits)
    (split : H + shortfallPoly band = A + A) (fit : correctionStart+correctionLength ≤ k+1)
    (main : (A * Q).coeff k = data.main)
    (near : ∀ i : ℕ, Q.coeff (k-correctionStart-i) = data.correction i) :
    (Q * H).coeff k + correction band data = 2 * data.main := by
  have hc : (Q * shortfallPoly band).coeff k = correction band data := by
    rw [shortfallPoly, coeff_mul_shifted_block _ _ _ _ _ fit, correction_eq_sum]
    simp only [near]
  calc
    _ = (Q * H + Q * shortfallPoly band).coeff k := by rw [coeff_add, hc]
    _ = (Q * (A + A)).coeff k := by rw [← mul_add, split]
    _ = 2 * data.main := by rw [mul_add, coeff_add, mul_comm Q A, main, two_mul]

private theorem combinePacked (g : OrdinaryCount) (band : Band) (A W H : ℕ[X])
    (split : H + shortfallPoly band = A + A)
    (carry : (A^g.val * W).eval 1 < 2^radixBits g ∧ (A * (A^g.val * W)).eval 1 < 2^radixBits g) :
    let data := digits g (A.eval (2^radixBits g)) (W.eval (2^radixBits g))
    ((A^g.val * W) * H).coeff (targetDigit g) + correction band data = 2 * data.main := by
  let Q := A^g.val * W
  let data := digits g (A.eval (2^radixBits g)) (W.eval (2^radixBits g))
  have main : (A * Q).coeff (targetDigit g) = data.main := by
    simpa only [Q, eval_mul, eval_pow, data, digits] using
      readDigit_of_eval (A * Q) (radixBits g) (targetDigit g) carry.2
  have near (i : ℕ) : Q.coeff (targetDigit g-correctionStart-i) = data.correction i := by
    simpa only [Q, eval_mul, eval_pow, data, digits] using
      readDigit_of_eval Q (radixBits g) (targetDigit g-correctionStart-i) carry.1
  exact combineCorrection A Q H band (targetDigit g) data split (fits_target g) main near

/-- One wide convolution for each window supplies the main coefficient and
seven nearby coefficients. All four bands use those same coefficients. -/
theorem weighted_plus_correction (g : OrdinaryCount) (band : Band) (tv : Bool) :
    let data := scenarioDigits g tv
    (weightedPoly g band tv).coeff (targetDigit g) + correction band data = 2 * data.main := by
  dsimp only [weightedPoly, precursorPoly]
  rw [separate_weight]
  have h := carry_sound g tv
  dsimp only [precursorPoly, mainPoly] at h
  exact combinePacked g band ordinaryPoly (windowPoly g tv) (intervalPoly band)
    (interval_add_shortfall band) h

end OppermannP2.ScoreGroupedFourierArithmetic
