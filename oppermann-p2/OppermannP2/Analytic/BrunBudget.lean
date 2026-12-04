import OppermannP2.Analytic.BrunBudgetGeometry

/-! Fixed-point certificates for D7 rectangle words at denominator (2^{43}).
A proposed grid entry is checked by an integer power comparison. -/

namespace OppermannP2.BrunBudget

open Finset BrunFourier BrunRectangle BrunLag
open scoped BigOperators

abbrev unit : ℕ := 2^43

noncomputable def value (w : ℕ) : ℝ := (w:ℝ)/(unit:ℝ)

def ceilDiv (x y : ℕ) : ℕ := (x+y-1)/y

def upperRoot (x : ℕ) : ℕ :=
  let l := x.sqrt
  if l^2 < x then l+1 else l

def productWord (u v : ℕ) : ℕ := ceilDiv (u*v) unit

def scaleWord (w c d : ℕ) : ℕ := ceilDiv (w*c) d

private theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]
private theorem unit_ne : (unit:ℝ) ≠ 0 := unit_pos.ne'

private theorem value_nonneg (w : ℕ) : 0 ≤ value w := div_nonneg (Nat.cast_nonneg _) unit_pos.le

private theorem ceilDiv_spec (x y : ℕ) (hy : 0 < y) : x ≤ ceilDiv x y * y := by
  have rem_lt := Nat.mod_lt (x+y-1) hy
  have sum := Nat.mod_add_div (x+y-1) y
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

private theorem upperRoot_spec (x : ℕ) : x ≤ upperRoot x ^ 2 := by
  change x ≤ (if x.sqrt^2 < x then x.sqrt+1 else x.sqrt)^2
  split_ifs with h
  · exact (Nat.lt_succ_sqrt' x).le
  · exact le_of_not_gt h

private theorem ceilDiv_real (x y : ℕ) (hy : 0 < y) :
    (x:ℝ)/y ≤ (ceilDiv x y:ℝ) :=
  (div_le_iff₀ (Nat.cast_pos.mpr hy)).mpr (by exact_mod_cast ceilDiv_spec x y hy)

/-- The archive's product with outward division by the fixed-point unit. -/
theorem productWord_sound (u v : ℕ) :
    value u * value v ≤ value (productWord u v) := by
  unfold value productWord
  have h := (div_le_div_of_nonneg_right (ceilDiv_real (u*v) unit (by decide)) unit_pos.le)
  push_cast at h ⊢
  refine (le_of_eq ?_).trans h
  ring

/-- The archive's multiplication by a nonnegative rational constant. -/
theorem scaleWord_sound (w c d : ℕ) (hd : 0 < d) :
    (c:ℝ)/d * value w ≤ value (scaleWord w c d) := by
  unfold value scaleWord
  have h := div_le_div_of_nonneg_right (ceilDiv_real (w*c) d hd) unit_pos.le
  push_cast at h ⊢
  refine (le_of_eq ?_).trans h
  ring

/-- The archive's square-root of a word, returned at the same denominator. -/
theorem rootWord_sound (w : ℕ) :
    Real.sqrt (value w) ≤ value (upperRoot (w*unit)) := by
  apply (Real.sqrt_le_left (value_nonneg _)).mpr
  have h : (w:ℝ)*(unit:ℝ) ≤ (upperRoot (w*unit):ℝ)^2 := by
    exact_mod_cast upperRoot_spec (w*unit)
  unfold value
  rw [div_pow, div_le_div_iff₀ unit_pos (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h unit_pos.le]

/-- The archive's three-component Euclidean norm, with outward rounding. -/
theorem jointWord_sound (d a c : ℕ) :
    Real.sqrt (value d ^ 2 + value a ^ 2 + value c ^ 2) ≤
      value (upperRoot (d^2+a^2+c^2)) := by
  apply (Real.sqrt_le_left (value_nonneg _)).mpr
  have h : (d:ℝ)^2+(a:ℝ)^2+(c:ℝ)^2 ≤ (upperRoot (d^2+a^2+c^2):ℝ)^2 := by
    exact_mod_cast upperRoot_spec (d^2+a^2+c^2)
  unfold value
  simp only [div_pow, ← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Exact integer certificate for an upper word for (2^{m/d}). -/
def PowerWord (m : ℤ) (d w : ℕ) : Prop :=
  if 0 ≤ m then unit^d * 2^m.toNat ≤ w^d
  else unit^d ≤ w^d * 2^(-m).toNat

instance (m : ℤ) (d w : ℕ) : Decidable (PowerWord m d w) := by
  unfold PowerWord
  infer_instance

/-- No floating-point estimates are needed to check the archive's power
words, including cells with negative exponents. -/
theorem powerWord_sound {m : ℤ} {d w : ℕ} (hd : 0 < d) (check : PowerWord m d w) :
    binaryPower ((m:ℝ)/d) ≤ value w := by
  have pow_le : binaryPower (m:ℝ) ≤ value w ^ d := by
    unfold PowerWord at check
    split_ifs at check with hp
    · have hm : ((m.toNat:ℕ):ℝ) = (m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp
      have eq : binaryPower (m:ℝ) = (2:ℝ)^m.toNat := by
        rw [← hm, binaryPower, Real.rpow_natCast]
      have test : (unit:ℝ)^d * (2:ℝ)^m.toNat ≤ (w:ℝ)^d := by exact_mod_cast check
      rw [eq,value,div_pow,le_div_iff₀ (by positivity)]
      simpa only [mul_comm] using test
    · have hneg : 0 ≤ -m := by omega
      have hm : (((-m).toNat:ℕ):ℝ) = -(m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hneg
      have eq : binaryPower (m:ℝ) = ((2:ℝ)^(-m).toNat)⁻¹ := by
        rw [← Real.rpow_natCast, hm, Real.rpow_neg (by norm_num : (0:ℝ)≤2), binaryPower, inv_inv]
      have test : (unit:ℝ)^d ≤ (w:ℝ)^d * (2:ℝ)^(-m).toNat := by exact_mod_cast check
      rw [eq,value,div_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact test
  by_contra! hlt
  have step := pow_lt_pow_left₀ hlt (value_nonneg w) hd.ne'
  have eq : (binaryPower ((m:ℝ)/d))^d = binaryPower (m:ℝ) := by
    unfold binaryPower
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    have dpos : (0:ℝ)<d := Nat.cast_pos.mpr hd
    field_simp [dpos.ne']
  rw [eq] at step
  exact (not_lt_of_ge pow_le) step


/-- Round the nonnegative rational constant `x/y` up at the archive's denominator. -/
def fractionWord (x y : ℕ) : ℕ := ceilDiv (x*unit) y

theorem fractionWord_sound (x y : ℕ) (hy : 0 < y) :
    (x:ℝ)/(y:ℝ) ≤ value (fractionWord x y) := by
  have h := div_le_div_of_nonneg_right (ceilDiv_real (x*unit) y hy) unit_pos.le
  change (x:ℝ)/y ≤ (ceilDiv (x*unit) y:ℝ)/(unit:ℝ)
  have eq : ((x*unit:ℕ):ℝ)/y/(unit:ℝ) = (x:ℝ)/y := by
    have yp : (0:ℝ)<y := Nat.cast_pos.mpr hy
    rw [Nat.cast_mul]
    field_simp [yp.ne',unit_ne]
  rw [←eq]
  exact h

private theorem value_min (x y : ℕ) : value (min x y) = min (value x) (value y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact (min_eq_left (show value x ≤ value y from
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h) unit_pos.le)).symm
  · rw [min_eq_right h]
    exact (min_eq_right (show value y ≤ value x from
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h) unit_pos.le)).symm

private theorem value_add (x y : ℕ) : value (x+y) = value x + value y := by
  simp [value,add_div]

def ordinaryPositiveWord : ℕ := fractionWord 4 15

def ordinaryNegativeWord : ℕ := fractionWord 4 3

theorem ordinary_lag_words :
    (4/15:ℝ) ≤ value ordinaryPositiveWord ∧ (4/3:ℝ) ≤ value ordinaryNegativeWord :=
  ⟨fractionWord_sound 4 15 (by decide),fractionWord_sound 4 3 (by decide)⟩

def primePositiveWord (j : ℕ) : ℕ :=
  min ordinaryPositiveWord (scaleWord (min unit (fractionWord 200 (69*j))) 385 1000)

def primeNegativeWord (j r : ℕ) : ℕ :=
  min ordinaryNegativeWord (r + fractionWord 1600 (207*j))

/-- Rounding the archived positive prime-axis lag coefficient. -/
theorem primePositiveWord_sound {j : ℕ} (hj : 0 < j) :
    (originalPositive j:ℝ) ≤ value (primePositiveWord j) := by
  have frac := fractionWord_sound 200 (69*j) (by positivity)
  have one : value unit = 1 := div_self unit_ne
  have count : min (1:ℝ) (200/(69*(j:ℝ))) ≤ value (min unit (fractionWord 200 (69*j))) := by
    rw [value_min,one]
    exact min_le_min le_rfl (by exact_mod_cast frac)
  unfold originalPositive primePositiveWord
  push_cast
  rw [value_min]
  apply min_le_min ordinary_lag_words.1
  exact (mul_le_mul_of_nonneg_left count (by norm_num : (0:ℝ) ≤ 385/1000)).trans
    (scaleWord_sound _ 385 1000 (by decide))

/-- Rounding the archived negative prime-axis lag coefficient. -/
theorem primeNegativeWord_sound {j r : ℕ} (hj : 0 < j)
    (check : PowerWord (-(j:ℤ)) 8 r) :
    min (4/3) ((2:ℝ)^(-(j:ℝ)/8) + 1600/(207*(j:ℝ))) ≤ value (primeNegativeWord j r) := by
  have pow := powerWord_sound (by decide : 0<8) check
  have frac := fractionWord_sound 1600 (207*j) (by positivity)
  unfold primeNegativeWord
  rw [value_min,value_add]
  apply min_le_min ordinary_lag_words.2
  exact add_le_add (by simpa [binaryPower] using pow) (by exact_mod_cast frac)

/-- The four power words used by the C++ rectangle estimate. -/
structure Powers where
  diagonal : ℕ
  positive : ℕ
  negative : ℕ
  lengthRatio : ℕ

/-- Check the three quarter-score powers and the short-axis length ratio. -/
def ValidPowers (p t j a : ℕ) (words : Powers) : Prop :=
  PowerWord (diagonalNumerator p t j a) 8 words.diagonal ∧
  PowerWord (positiveNumerator p t j a) 32 words.positive ∧
  PowerWord (negativeNumerator p t j a) 32 words.negative ∧
  PowerWord ((j:ℤ)-p) 1 words.lengthRatio

instance (p t j a : ℕ) (words : Powers) : Decidable (ValidPowers p t j a words) := by
  unfold ValidPowers
  infer_instance

/-- All fixed-point operations from the selected D7 candidate, after
verifying the input powers and enclosing the two lag budget coefficients. -/
def rectangleWord (words : Powers) (α β : ℕ) : ℕ :=
  let d0 := scaleWord words.diagonal 255 100
  let d1 := scaleWord (productWord (upperRoot (α*unit)) words.positive) 972 100
  let d2 := scaleWord (productWord (upperRoot (β*unit)) words.negative) 2620 100
  let l := upperRoot ((unit + words.lengthRatio)*unit)
  productWord l (upperRoot (d0^2+d1^2+d2^2))

/-- The checker for a proposed D7 rectangle word encloses the analytic
quarter-score bound in the same fixed-point units as the D9 replay. -/
theorem rectangleWord_sound {p t j a : ℕ} {words : Powers} {α β : ℝ} {αw βw : ℕ}
    (hcheck : ValidPowers p t j a words) (ha : α ≤ value αw) (hb : β ≤ value βw) :
    lengthFactor p j *
        Real.sqrt (diagonalPart p t j a ^ 2 + positivePart p t j a α ^ 2 + negativePart p t j a β ^ 2) ≤
      value (rectangleWord words αw βw) := by
  obtain ⟨h0,h1,h2,hL⟩ := hcheck
  let d0 := scaleWord words.diagonal 255 100
  let d1 := scaleWord (productWord (upperRoot (αw*unit)) words.positive) 972 100
  let d2 := scaleWord (productWord (upperRoot (βw*unit)) words.negative) 2620 100
  let l := upperRoot ((unit + words.lengthRatio)*unit)
  have part0 : diagonalPart p t j a ≤ value d0 := by
    have h := powerWord_sound (by decide : 0<8) h0
    unfold diagonalPart
    rw [show (2.55:ℝ) = (255:ℝ)/100 by norm_num]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (scaleWord_sound _ 255 100 (by decide))
  have part1 : positivePart p t j a α ≤ value d1 := by
    have hpow := powerWord_sound (by decide : 0<32) h1
    have hroot := (Real.sqrt_le_sqrt ha).trans (rootWord_sound αw)
    have h := (mul_le_mul hroot hpow (Real.rpow_nonneg (by norm_num) _) (value_nonneg _)).trans
      (productWord_sound _ _)
    unfold positivePart
    rw [mul_assoc,show (9.72:ℝ)=(972:ℝ)/100 by norm_num]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (scaleWord_sound _ 972 100 (by decide))
  have part2 : negativePart p t j a β ≤ value d2 := by
    have hpow := powerWord_sound (by decide : 0<32) h2
    have hroot := (Real.sqrt_le_sqrt hb).trans (rootWord_sound βw)
    have h := (mul_le_mul hroot hpow (Real.rpow_nonneg (by norm_num) _) (value_nonneg _)).trans
      (productWord_sound _ _)
    unfold negativePart
    rw [mul_assoc,show (26.20:ℝ)=(2620:ℝ)/100 by norm_num]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (scaleWord_sound _ 2620 100 (by decide))
  have length : lengthFactor p j ≤ value l := by
    have h := powerWord_sound (by decide : 0<1) hL
    push_cast at h
    rw [div_one] at h
    have hv : 1 + value words.lengthRatio = value (unit + words.lengthRatio) := by
      unfold value
      push_cast
      field_simp [unit_ne]
    unfold lengthFactor
    refine (Real.sqrt_le_sqrt (add_le_add_right h 1)).trans ?_
    rw [hv]
    exact rootWord_sound _
  have d0n : 0 ≤ diagonalPart p t j a := by
    unfold diagonalPart
    exact mul_nonneg (by norm_num) (binaryPower_pos _).le
  have d1n : 0 ≤ positivePart p t j a α := by
    unfold positivePart
    exact mul_nonneg (by positivity) (binaryPower_pos _).le
  have d2n : 0 ≤ negativePart p t j a β := by
    unfold negativePart
    exact mul_nonneg (by positivity) (binaryPower_pos _).le
  have terms := add_le_add (add_le_add
    (pow_le_pow_left₀ d0n part0 2) (pow_le_pow_left₀ d1n part1 2))
    (pow_le_pow_left₀ d2n part2 2)
  have joint := (Real.sqrt_le_sqrt terms).trans (jointWord_sound d0 d1 d2)
  exact (mul_le_mul length joint (Real.sqrt_nonneg _) (value_nonneg _)).trans
    (productWord_sound _ _)

/-- The contribution of an archived D7 rectangle for either actual half
tent, with key fields checked entirely by integer arithmetic. -/
theorem halfTent_D7_checked_word {n A p t j a : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hj : j ≤ p)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    {ρ τ α β : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mcount : (M.card:ℝ) ≤ τ*((2^t:ℕ):ℝ)) (bcount : (B.card:ℝ) ≤ ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ))
    {words : Powers} {αw βw : ℕ}
    (hcheck : ValidPowers p t j a words) (ha : α ≤ value αw) (hb : β ≤ value βw) :
    let X := (n:ℝ)^2+2*n
    |halfTentRectangle n A M B w c|/Real.sqrt X ≤ Real.sqrt (ρ*τ) * value (rectangleWord words αw βw) :=
  (halfTent_D7_quarter_score hn hA hj score M B w c mbox bbox mw bc hρ hτ hα hβ mcount bcount hpos hneg).trans
    (mul_le_mul_of_nonneg_left (rectangleWord_sound hcheck ha hb) (Real.sqrt_nonneg _))


/-- The extra density multiplication in the D7 branch of
`mark_rectangle`. The incoming density words bound the two actual axes. -/
def markedRectangleWord (words : Powers) (αw βw ρw τw : ℕ) : ℕ :=
  productWord (upperRoot (productWord ρw τw * unit)) (rectangleWord words αw βw)

/-- An archived marked D7 rectangle word bounds the actual normalized
half-tent discrepancy, including the rounded density prefactor. -/
theorem halfTent_D7_marked_word {n A p t j a : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hj : j ≤ p)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    {ρ τ α β : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (mcount : (M.card:ℝ) ≤ τ*((2^t:ℕ):ℝ)) (bcount : (B.card:ℝ) ≤ ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, positiveWeight ((2^j:ℕ):ℝ) d ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u ∈ B, ∑ d ∈ forwardLags B (2^j) u, negativeWeight ((2^j:ℕ):ℝ) d ≤ β*Real.sqrt ((2^j:ℕ):ℝ))
    {words : Powers} {αw βw ρw τw : ℕ}
    (hcheck : ValidPowers p t j a words) (ha : α ≤ value αw) (hb : β ≤ value βw)
    (hwρ : ρ ≤ value ρw) (hwτ : τ ≤ value τw) :
    let X := (n:ℝ)^2+2*n
    |halfTentRectangle n A M B w c|/Real.sqrt X ≤ value (markedRectangleWord words αw βw ρw τw) := by
  intro X
  have geom := halfTent_D7_checked_word hn hA hj score M B w c mbox bbox mw bc hρ hτ hα hβ
    mcount bcount hpos hneg hcheck ha hb
  have density := (mul_le_mul hwρ hwτ hτ (value_nonneg ρw)).trans (productWord_sound ρw τw)
  have outer := (Real.sqrt_le_sqrt density).trans (rootWord_sound (productWord ρw τw))
  exact geom.trans ((mul_le_mul_of_nonneg_right outer (value_nonneg _)).trans (productWord_sound _ _))


/-- An archived D7 word with the ordinary axis differenced (method 3). -/
theorem halfTent_D7_marked_ordinary_word {n A p t j a : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hj : j ≤ p)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (mcount : (M.card:ℝ) ≤ τ*((2^t:ℕ):ℝ)) (bcount : (B.card:ℝ) ≤ ρ*((2^p:ℕ):ℝ))
    {words : Powers} {ρw τw : ℕ} (hcheck : ValidPowers p t j a words)
    (hwρ : ρ ≤ value ρw) (hwτ : τ ≤ value τw) :
    let X := (n:ℝ)^2+2*n
    |halfTentRectangle n A M B w c|/Real.sqrt X ≤
      value (markedRectangleWord words ordinaryPositiveWord ordinaryNegativeWord ρw τw) := by
  have radius : 0 < (2:ℕ)^j := by positivity
  apply halfTent_D7_marked_word hn hA hj score M B w c mbox bbox mw bc hρ hτ
    (by norm_num : (0:ℝ)≤4/15) (by norm_num : (0:ℝ)≤4/3) mcount bcount
    (fun _ _ ↦ (ordinary_lag_budgets radius).1) (fun _ _ ↦ (ordinary_lag_budgets radius).2)
    hcheck ordinary_lag_words.1 ordinary_lag_words.2 hwρ hwτ

/-- An archived D7 word with the prime axis differenced (method 4). The
extra checked power is the one used in the negative lag coefficient. -/
theorem halfTent_D7_marked_prime_word {n A p t j a : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (hp : 2 ≤ p) (hj : 1 ≤ j) (hjp : j ≤ p) (hmax : j ≤ 4096)
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p)) (prime : ∀ q ∈ B,q.Prime)
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (mcount : (M.card:ℝ) ≤ τ*((2^t:ℕ):ℝ)) (bcount : (B.card:ℝ) ≤ ρ*((2^p:ℕ):ℝ))
    {words : Powers} {r ρw τw : ℕ} (hcheck : ValidPowers p t j a words)
    (lagPower : PowerWord (-(j:ℤ)) 8 r) (hwρ : ρ ≤ value ρw) (hwτ : τ ≤ value τw) :
    let X := (n:ℝ)^2+2*n
    |halfTentRectangle n A M B w c|/Real.sqrt X ≤
      value (markedRectangleWord words (primePositiveWord j) (primeNegativeWord j r) ρw τw) := by
  have αnn : (0:ℝ) ≤ (originalPositive j:ℝ) := by
    unfold originalPositive
    push_cast
    exact le_min (by norm_num) (mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity)))
  have βnn : (0:ℝ) ≤ min (4/3) ((2:ℝ)^(-(j:ℝ)/8) + 1600/(207*(j:ℝ))) :=
    le_min (by norm_num) (by positivity)
  apply halfTent_D7_marked_word hn hA hjp score M B w c mbox bbox mw bc hρ hτ αnn βnn mcount bcount
    (fun _ hu ↦ (prime_lag_budgets hp hj hjp hmax bbox prime hu).1)
    (fun _ hu ↦ (prime_lag_budgets hp hj hjp hmax bbox prime hu).2)
    hcheck (primePositiveWord_sound hj) (primeNegativeWord_sound hj lagPower) hwρ hwτ


/-- A method-4 rectangle at terminal height 1837 from
`numerical-verification/dyadic/choices/terminal.txt` and its level file.
The C++ half-window coefficient is 972/100. The shift is 289, the
short-axis exponent is 295, and the long-axis exponent is 741. -/
def terminal1837PrimePowers : Powers := ⟨65536,285871,1,137438953472⟩

/-- Check the archived grid powers and recover the exact emitted word,
using Lean's kernel for every integer comparison and rounding step. -/
theorem terminal1837_prime_word_certificate :
    ValidPowers 295 741 289 7348 terminal1837PrimePowers ∧
    PowerWord (-289) 8 118 ∧
    primePositiveWord 289 = 33965155345 ∧
    primeNegativeWord 289 118 = 235256487348 ∧
    markedRectangleWord terminal1837PrimePowers (primePositiveWord 289) (primeNegativeWord 289 118)
      (fractionWord 1001 (690*295)) (fractionWord 623 1000) = 13405 := by
  decide +kernel

/-- The concrete selected word for any supported rectangle at that
archive cell satisfying the listed prime and ordinary density bounds. -/
theorem terminal1837_prime_rectangle_le {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^7348 ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^741) (2*2^741)) (bbox : B ⊆ Ico (2^295) (2*2^295))
    (prime : ∀ q ∈ B,q.Prime) (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    (mcount : (M.card:ℝ) ≤ (623/1000:ℝ)*((2^741:ℕ):ℝ))
    (bcount : (B.card:ℝ) ≤ (1001/(690*295):ℝ)*((2^295:ℕ):ℝ)) :
    |halfTentRectangle n A M B w c|/Real.sqrt ((n:ℝ)^2+2*n) ≤ value 13405 := by
  obtain ⟨powers, lag, _, _, result⟩ := terminal1837_prime_word_certificate
  have density : (1001/(690*295):ℝ) ≤ value (fractionWord 1001 (690*295)) := by
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at ⊢
    exact_mod_cast fractionWord_sound 1001 (690*295) (by decide)
  have h := halfTent_D7_marked_prime_word hn hA
    (by decide : 2≤295) (by decide : 1≤289) (by decide : 289≤295) (by decide : 289≤4096)
    score M B w c mbox bbox prime mw bc (by norm_num) (by norm_num)
    mcount bcount powers lag density (fractionWord_sound 623 1000 (by decide))
  rw [result] at h
  exact h


end OppermannP2.BrunBudget
