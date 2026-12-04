import OppermannP2.Analytic.BrunBudget
import Mathlib.Algebra.Field.GeomSum

/-! The geometric modulus sum in a marked D9 row. -/

namespace OppermannP2.BrunLedger

open Finset BrunBudget BrunLag BrunRectangle
open scoped BigOperators

noncomputable section

private theorem binary_mul (x y : ℝ) : binaryPower (x+y) = binaryPower x*binaryPower y :=
  Real.rpow_add (by norm_num) _ _

private theorem binary_mono : Monotone binaryPower :=
  fun _ _ h ↦ Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem binary_natPow (x : ℝ) (n : ℕ) :
    binaryPower x ^ n = binaryPower (x*n) := by
  unfold binaryPower
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]

private theorem binary_zero : binaryPower 0 = 1 := Real.rpow_zero _

private theorem binary_decay {x y δ : ℝ} (h : x ≤ δ+y) :
    binaryPower x ≤ binaryPower δ * binaryPower y := by
  rw [← binary_mul]
  exact binary_mono h

/-- The D7 bound in units of `√(Xρτ)` for a marked-prime bit `i`
and modulus bit `r`. True differences the prime axis. -/
def price (onPrime : Bool) (i r b a : ℕ) (α β : ℝ) : ℝ :=
  let p := if onPrime then i else r
  let t := if onPrime then r else i
  lengthFactor p b *
    Real.sqrt (diagonalPart p t b a^2 + positivePart p t b a α^2 + negativePart p t b a β^2)

private theorem row_component_decay (onPrime : Bool) {i r last b a : ℕ} (hr : r ≤ last) (α β : ℝ) :
    let p := if onPrime then i else r
    let t := if onPrime then r else i
    let p' := if onPrime then i else last
    let t' := if onPrime then last else i
    let δ := (((r:ℝ)-last)/2)
    diagonalPart p t b a ≤ binaryPower δ * diagonalPart p' t' b a ∧
    positivePart p t b a α ≤ binaryPower δ * positivePart p' t' b a α ∧
    negativePart p t b a β ≤ binaryPower δ * negativePart p' t' b a β := by
  intros p t p' t' δ
  have hr' : (r:ℝ) ≤ last := Nat.cast_le.mpr hr
  have d0 : ((diagonalNumerator p t b a:ℤ):ℝ)/8 ≤
      δ + ((diagonalNumerator p' t' b a:ℤ):ℝ)/8 := by
    cases onPrime <;> dsimp [p,t,p',t',δ,diagonalNumerator] <;> push_cast <;> linarith
  have d1 : ((positiveNumerator p t b a:ℤ):ℝ)/32 ≤
      δ + ((positiveNumerator p' t' b a:ℤ):ℝ)/32 := by
    cases onPrime <;> dsimp [p,t,p',t',δ,positiveNumerator] <;> push_cast <;> linarith
  have d2 : ((negativeNumerator p t b a:ℤ):ℝ)/32 ≤
      δ + ((negativeNumerator p' t' b a:ℤ):ℝ)/32 := by
    cases onPrime <;> dsimp [p,t,p',t',δ,negativeNumerator] <;> push_cast <;> linarith
  unfold diagonalPart positivePart negativePart
  refine ⟨(mul_le_mul_of_nonneg_left (binary_decay d0) (by norm_num)).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left (binary_decay d1) (by positivity)).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left (binary_decay d2) (by positivity)).trans_eq (by ring)⟩

private theorem length_bound {p b : ℕ} (h : b ≤ p) : lengthFactor p b ≤ (3/2:ℝ) := by
  apply (Real.sqrt_le_left (by norm_num)).mpr
  have v : binaryPower ((b:ℝ)-p) ≤ 1 := by
    rw [← binary_zero]
    exact binary_mono (sub_nonpos.mpr (Nat.cast_le.mpr h))
  linarith

private theorem length_lower (p b : ℕ) : 1 ≤ lengthFactor p b := by
  unfold lengthFactor
  apply Real.one_le_sqrt.mpr
  linarith only [(binaryPower_pos ((b:ℝ)-p)).le]

/-- Moving the modulus bit down one step loses at most the common half-power.
The modulus-axis orientation also uses the length allowance `3/2`. -/
theorem price_decay (onPrime : Bool) {i r last b a : ℕ} (hr : r ≤ last)
    (admissible : onPrime = false → b ≤ r) (α β : ℝ) :
    price onPrime i r b a α β ≤
      (if onPrime then 1 else (3/2:ℝ)) * binaryPower (((r:ℝ)-last)/2) * price onPrime i last b a α β := by
  let p := if onPrime then i else r
  let t := if onPrime then r else i
  let p' := if onPrime then i else last
  let t' := if onPrime then last else i
  let g := binaryPower (((r:ℝ)-last)/2)
  let c := if onPrime then 1 else (3/2:ℝ)
  change lengthFactor p b * Real.sqrt (diagonalPart p t b a^2 + positivePart p t b a α^2 +
    negativePart p t b a β^2) ≤ c*g*(lengthFactor p' b *
      Real.sqrt (diagonalPart p' t' b a^2 + positivePart p' t' b a α^2 + negativePart p' t' b a β^2))
  have gp : 0 < g := binaryPower_pos _
  have cn : 0 ≤ c := by dsimp [c]; split <;> norm_num
  obtain ⟨d0,d1,d2⟩ := row_component_decay onPrime (i:=i) (b:=b) (a:=a) hr α β
  change diagonalPart p t b a ≤ g * diagonalPart p' t' b a at d0
  change positivePart p t b a α ≤ g * positivePart p' t' b a α at d1
  change negativePart p t b a β ≤ g * negativePart p' t' b a β at d2
  have d0n : 0 ≤ diagonalPart p t b a := by unfold diagonalPart; exact mul_nonneg (by norm_num) (binaryPower_pos _).le
  have d1n : 0 ≤ positivePart p t b a α := by unfold positivePart; exact mul_nonneg (by positivity) (binaryPower_pos _).le
  have d2n : 0 ≤ negativePart p t b a β := by unfold negativePart; exact mul_nonneg (by positivity) (binaryPower_pos _).le
  have norm := Real.sqrt_le_sqrt (add_le_add (add_le_add
    (pow_le_pow_left₀ d0n d0 2) (pow_le_pow_left₀ d1n d1 2)) (pow_le_pow_left₀ d2n d2 2))
  have norm' : Real.sqrt (diagonalPart p t b a^2 + positivePart p t b a α^2 + negativePart p t b a β^2) ≤
      g * Real.sqrt (diagonalPart p' t' b a^2 + positivePart p' t' b a α^2 + negativePart p' t' b a β^2) := by
    refine norm.trans_eq ?_
    simp only [mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq gp.le]
  have lf : lengthFactor p b ≤ c * lengthFactor p' b := by
    cases h : onPrime
    · have first : b ≤ r := admissible h
      simp only [p,p',c,h,Bool.false_eq_true,ite_false]
      exact (length_bound first).trans (le_mul_of_one_le_right (by norm_num) (length_lower last b))
    · simp [p,p',c,h]
  exact (mul_le_mul lf norm' (Real.sqrt_nonneg _) (mul_nonneg cn (Real.sqrt_nonneg _))).trans_eq (by ring)

/-- Uniform geometric bound for the final interval of modulus bits. -/
theorem geometric_modulus_sum_tight {first last : ℕ} (hl : first ≤ last) :
    (∑ r ∈ Icc first last, binaryPower (((r:ℝ)-last)/2)) ≤ (7:ℝ)/2 := by
  let q := binaryPower (-1/2)
  have qp : 0 < q := binaryPower_pos _
  have sq : q^2 = 1/2 := by
    dsimp only [q]
    rw [binary_natPow,show (-1/2:ℝ)*(2:ℕ) = -1 by norm_num]
    rw [binaryPower,Real.rpow_neg_one,one_div]
  have qb : q ≤ 5/7 := by nlinarith only [sq, qp.le, sq_nonneg (q-5/7)]
  have qlt : q < 1 := by linarith
  have he : (range (last+1-first)).image (fun r ↦ last-r) = Icc first last := by
    ext k
    simp only [mem_image, mem_range, mem_Icc]
    constructor
    · rintro ⟨r,hr,rfl⟩
      omega
    · intro hk
      exact ⟨last-k,by omega,by omega⟩
  calc
    _ = ∑ r ∈ range (last+1-first), q^r := by
      rw [←he, sum_image]
      · apply sum_congr rfl
        intro r hr
        rw [show q^r=binaryPower ((-1/2:ℝ)*(r:ℝ)) from binary_natPow _ _]
        congr 1
        have hr' := mem_range.mp hr
        rw [Nat.cast_sub (by omega : r ≤ last)]
        ring
      · intro r hr s hs hrs
        have hr' := mem_range.mp hr
        have hs' := mem_range.mp hs
        change last-r = last-s at hrs
        omega
    _ ≤ (7:ℝ)/2 := by
      rw [← Nat.Ico_zero_eq_range, geom_sum_Ico' qlt.ne (Nat.zero_le _),pow_zero]
      apply (div_le_iff₀ (sub_pos.mpr qlt)).mpr
      nlinarith only [pow_nonneg qp.le (last+1-first),qb]

theorem geometric_modulus_sum {first last : ℕ} (hl : first ≤ last) :
    (∑ r ∈ Icc first last, binaryPower (((r:ℝ)-last)/2)) ≤ 4 :=
  (geometric_modulus_sum_tight hl).trans (by norm_num)

/-- Transfer the fixed final-price bound to the entire high-modulus part of a
marked D9 row. The factors 4 and 6 are the archive's coefficients. -/
theorem later_moduli_sum {onPrime : Bool} {i first last b a : ℕ} (hl : first ≤ last)
    (shift : onPrime = false → b ≤ first) {α β D W : ℝ} (hD : 0 ≤ D)
    (f : ℕ → ℝ) (cell : ∀ r ∈ Icc first last, f r ≤ D * price onPrime i r b a α β)
    (endpoint : D*price onPrime i last b a α β ≤ W) (hW : 0 ≤ W) :
    ∑ r ∈ Icc first last, f r ≤ (if onPrime then (4:ℝ) else 6)*W := by
  let c := if onPrime then 1 else (3/2:ℝ)
  have cn : 0 ≤ c := by dsimp [c]; split <;> norm_num
  calc
    _ ≤ ∑ r ∈ Icc first last, c*W*binaryPower (((r:ℝ)-last)/2) := by
      apply sum_le_sum
      intro r hr
      have dec := price_decay onPrime (i:=i) (b:=b) (a:=a) (mem_Icc.mp hr).2
        (fun h ↦ (shift h).trans (mem_Icc.mp hr).1) α β
      have stage := (cell r hr).trans (mul_le_mul_of_nonneg_left dec hD)
      have endcap := mul_le_mul_of_nonneg_left endpoint
        (mul_nonneg cn (binaryPower_pos (((r:ℝ)-last)/2)).le)
      refine stage.trans ?_
      convert endcap using 1 <;> ring
    _ = c*W * (∑ r ∈ Icc first last, binaryPower (((r:ℝ)-last)/2)) := by rw [mul_sum]
    _ ≤ c*W*4 := mul_le_mul_of_nonneg_left (geometric_modulus_sum hl) (mul_nonneg cn hW)
    _ = _ := by cases onPrime <;> dsimp [c] <;> ring

/-- Partition a fixed marked-prime rectangle by the integer logarithms of
its cofactors. The bin range is the actual supplied support. -/
theorem modulus_partition (n A : ℕ) (M B : Finset ℕ) (I : Finset ℕ) (w c : ℕ → ℝ)
    (covered : ∀ m ∈ M, m.log2 ∈ I) :
    (∑ r ∈ I, halfTentRectangle n A (M.filter (fun m ↦ m.log2=r)) B w c) =
      halfTentRectangle n A M B w c := by
  unfold halfTentRectangle
  exact Finset.sum_fiberwise_of_maps_to covered _

/-- A common upper weight for the block multiplies both the rounded early
debit and the rounded high-modulus rectangle sum. This is the archived
`first*product(norm,1) + (4 or 6)*product(norm,word)` calculation. -/
theorem debit_word_sound {onPrime : Bool} {first norm word weight : ℕ}
    {low high normR weightR : ℝ}
    (hn : 0 ≤ normR) (hw : 0 ≤ weightR)
    (normBound : normR ≤ value norm) (weightBound : weightR ≤ value weight)
    (lowBound : low ≤ (first:ℝ)*value 1)
    (highBound : high ≤ (if onPrime then (4:ℝ) else 6)*value word) :
    weightR*normR*(low+high) ≤
      value (productWord weight (first*productWord norm 1 +
        (if onPrime then 4 else 6)*productWord norm word)) := by
  let k : ℕ := if onPrime then 4 else 6
  have kn : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have vp (i : ℕ) : 0 ≤ value i := by unfold value; positivity
  have hK : ((if onPrime then (4:ℝ) else 6)) = (k:ℝ) := by cases onPrime <;> rfl
  rw [hK] at highBound
  change _ ≤ value (productWord weight (first*productWord norm 1 + k*productWord norm word))
  have sumBound := add_le_add lowBound highBound
  have step : normR*(low+high) ≤
      (first:ℝ)*value (productWord norm 1) + (k:ℝ)*value (productWord norm word) := by
    refine (mul_le_mul_of_nonneg_left sumBound hn).trans ?_
    have aa := (mul_le_mul_of_nonneg_right normBound (vp 1)).trans (productWord_sound norm 1)
    have bb := (mul_le_mul_of_nonneg_right normBound (vp word)).trans (productWord_sound norm word)
    have ab := add_le_add (mul_le_mul_of_nonneg_left aa (Nat.cast_nonneg first))
      (mul_le_mul_of_nonneg_left bb kn)
    convert ab using 1 <;> ring
  let v := first*productWord norm 1 + k*productWord norm word
  have hvalue : value v = (first:ℝ)*value (productWord norm 1) +
      (k:ℝ)*value (productWord norm word) := by
    unfold value v
    push_cast
    ring
  rw [←hvalue] at step
  calc
    _ = weightR*(normR*(low+high)) := by ring
    _ ≤ weightR*value v := mul_le_mul_of_nonneg_left step hw
    _ ≤ value weight*value v := mul_le_mul_of_nonneg_right weightBound (vp v)
    _ ≤ _ := productWord_sound _ _

private theorem endpoint1837 :
    let ρ := (1001/(690*295):ℝ)
    let τ := (623/1000:ℝ)
    let α := (originalPositive 289:ℝ)
    let β := min (4/3:ℝ) ((2:ℝ)^(-(289:ℝ)/8)+1600/(207*289))
    Real.sqrt (ρ*τ)*price true 295 741 289 7348 α β ≤ value 13405 := by
  intros ρ τ α β
  let ρw := fractionWord 1001 (690*295)
  let τw := fractionWord 623 1000
  let w := rectangleWord terminal1837PrimePowers (primePositiveWord 289) (primeNegativeWord 289 118)
  obtain ⟨powers,lag,_,_,result⟩ := terminal1837_prime_word_certificate
  have hρ : ρ ≤ value ρw := by
    dsimp only [ρ,ρw]
    exact_mod_cast fractionWord_sound 1001 (690*295) (by decide)
  have hτ : τ ≤ value τw := fractionWord_sound 623 1000 (by decide)
  have dist := rectangleWord_sound powers (primePositiveWord_sound (by decide : 0<289))
    (primeNegativeWord_sound (by decide) lag)
  change price true 295 741 289 7348 α β ≤ value w at dist
  have nn (g : ℕ) : 0 ≤ value g := by unfold value; positivity
  have joint := (mul_le_mul hρ hτ (by dsimp [τ]; norm_num) (nn ρw)).trans (productWord_sound ρw τw)
  have outer := (Real.sqrt_le_sqrt joint).trans (rootWord_sound (productWord ρw τw))
  have h := (mul_le_mul outer dist (show 0≤price true 295 741 289 7348 α β from
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (nn _)).trans (productWord_sound _ w)
  change _ ≤ value (markedRectangleWord terminal1837PrimePowers
    (primePositiveWord 289) (primeNegativeWord 289 118) ρw τw) at h
  dsimp only [ρw,τw] at h
  rwa [result] at h

/-- The selected method-4 row at height 1837 and marked-prime bit 295 covers
all 140 high-modulus bits from 602 through 741 by the single word 13405. -/
theorem terminal1837_high_moduli_le {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^7348 ≤ (n^2+2*n)^4)
    (M : ℕ → Finset ℕ) (B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : ∀ r ∈ Icc 602 741, M r ⊆ Ico (2^r) (2*2^r))
    (bbox : B ⊆ Ico (2^295) (2*2^295))
    (prime : ∀ q ∈ B,q.Prime) (mw : ∀ r ∈ Icc 602 741, ∀ m ∈ M r, |w m| ≤ 1)
    (bc : ∀ d ∈ B, |c d| ≤ 1)
    (mcount : ∀ r ∈ Icc 602 741, ((M r).card:ℝ) ≤ (623/1000:ℝ)*((2^r:ℕ):ℝ))
    (bcount : (B.card:ℝ) ≤ (1001/(690*295):ℝ)*((2^295:ℕ):ℝ)) :
    (∑ r ∈ Icc 602 741,
      |halfTentRectangle n A (M r) B w c|/Real.sqrt ((n:ℝ)^2+2*n)) ≤ 4*value 13405 := by
  let ρ := (1001/(690*295):ℝ)
  let τ := (623/1000:ℝ)
  let α := (originalPositive 289:ℝ)
  let β := min (4/3:ℝ) ((2:ℝ)^(-(289:ℝ)/8)+1600/(207*289))
  have αnn : 0≤α := by dsimp [α,originalPositive]; norm_num
  have βnn : 0≤β := by dsimp [β]; exact le_min (by norm_num) (by positivity)
  apply later_moduli_sum (onPrime:=true) (i:=295) (b:=289) (a:=7348)
    (α:=α) (β:=β) (D:=Real.sqrt (ρ*τ)) (by decide)
    (by simp) (Real.sqrt_nonneg _) _ _ endpoint1837 (by unfold value; positivity)
  intro r hr
  have h := halfTent_D7_quarter_score hn hA (p:=295) (t:=r) (j:=289)
    (by decide) score (M r) B w c (mbox r hr) bbox (mw r hr) bc
    (show 0≤ρ by norm_num [ρ]) (show 0≤τ by norm_num [τ]) αnn βnn (mcount r hr) bcount
    (fun _ hu ↦ (prime_lag_budgets (by decide) (by decide) (by decide) (by decide) bbox prime hu).1)
    (fun _ hu ↦ (prime_lag_budgets (by decide) (by decide) (by decide) (by decide) bbox prime hu).2)
  exact h


/-- The first small-modulus bit cutoff of the archived marked row. -/
def firstModulusBit (height primeBit : ℕ) : ℕ :=
  height/2+1-(primeBit+22)

/-- The exact half-window error word of the marked-prime bit 295,
using sieve score 742, mark cutoff 3626 and rectangle word 13405. -/
theorem terminal1837_mark_error_word :
    let f := firstModulusBit 1837 295
    let norm := fractionWord (248*742) 400
    let weight := fractionWord (3626-max 742 (4*295)) 3626
    f = 602 ∧ productWord weight
      (f*productWord norm 1 + 4*productWord norm 13405) = 16827125 := by
  decide +kernel

/-- Apply the exact error word once the early-modulus contribution has
its (602/Q) bound. The high-modulus term is the one in
`terminal1837_high_moduli_le`. -/
theorem terminal1837_mark_error_le {low high normR weightR : ℝ}
    (hn : 0≤normR) (hw : 0≤weightR)
    (hnorm : normR≤(248*742/400:ℝ)) (hweight : weightR≤((3626-max 742 (4*295))/3626:ℝ))
    (hlo : low≤602*value 1) (hhi : high≤4*value 13405) :
    weightR*normR*(low+high) ≤ value 16827125 := by
  have nob := hnorm.trans (show (248*742/400:ℝ)≤value (fractionWord (248*742) 400) by
    exact_mod_cast fractionWord_sound (248*742) 400 (by decide))
  have wob := hweight.trans (show ((3626-max 742 (4*295))/3626:ℝ)≤
      value (fractionWord (3626-max 742 (4*295)) 3626) by
    calc
      _ = (2446:ℝ)/3626 := by norm_num
      _ ≤ _ := fractionWord_sound 2446 3626 (by decide))
  have word := debit_word_sound (onPrime:=true) (first:=602) hn hw nob wob hlo hhi
  simp only [if_true] at word
  have result := terminal1837_mark_error_word.2
  rw [terminal1837_mark_error_word.1] at result
  rwa [result] at word


/-- The direct quadratic D5 bound for the actual half-radius rectangle. -/
theorem halfTent_D5_quadratic {n A T P : ℕ} (hn : 2 ≤ n) (hT : 0 < T) (hP : 0 < P)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1) :
    |halfTentRectangle n A M B w c| ≤ (((T:ℝ)*P)^2)/(halfRadius n:ℝ) := by
  have radius : 0 < halfRadius n := by unfold halfRadius; omega
  have radiusR : (0:ℝ)<halfRadius n := Nat.cast_pos.mpr radius
  let cap := ((T:ℝ)*P)/(halfRadius n:ℝ)
  have capn : 0≤cap := by dsimp [cap]; positivity
  have bound (m : ℕ) (hm : m ∈ M) (d : ℕ) (hd : d ∈ B) :
      |w m*c d*halfTentDivisorDiscrepancy n A (m*d)| ≤ cap := by
    have hm' := mem_Ico.mp (mbox hm)
    have hd' := mem_Ico.mp (bbox hd)
    have positive : 0 < m*d := Nat.mul_pos (hT.trans_le hm'.1) (hP.trans_le hd'.1)
    have ht := (halfTent_discrepancy_bound (A:=A) hn positive).trans (min_le_right _ _)
    rw [abs_mul,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (mul_le_mul (mw m hm) (bc d hd)
      (abs_nonneg _) zero_le_one |>.trans_eq (one_mul _))).trans ?_
    apply ht.trans
    dsimp [cap]
    have prod : ((m*d:ℕ):ℝ) ≤ 4*((T:ℝ)*P) := by
      have ub : m*d ≤ (2*T)*(2*P) := Nat.mul_le_mul hm'.2.le hd'.2.le
      push_cast
      have r : (m:ℝ)*d ≤ (2*(T:ℝ))*(2*(P:ℝ)) := by exact_mod_cast ub
      linarith only [r]
    exact (div_le_div_of_nonneg_right prod (by positivity)).trans_eq
      (by field_simp [radiusR.ne'])
  have ac : (M.card:ℝ) ≤ T := by
    have c := Finset.card_le_card mbox
    rw [Nat.card_Ico,show 2*T-T=T by omega] at c
    exact_mod_cast c
  have bc' : (B.card:ℝ) ≤ P := by
    have c := Finset.card_le_card bbox
    rw [Nat.card_Ico,show 2*P-P=P by omega] at c
    exact_mod_cast c
  unfold halfTentRectangle
  calc
    _ ≤ ∑ m ∈ M, ∑ d ∈ B, |w m*c d*halfTentDivisorDiscrepancy n A (m*d)| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _m ∈ M, ∑ _d ∈ B, cap :=
      sum_le_sum (fun m hm ↦ sum_le_sum fun d hd ↦ bound m hm d hd)
    _ = (M.card:ℝ)*(B.card:ℝ)*cap := by simp [mul_assoc]
    _ ≤ ((T:ℝ)*P)*cap := mul_le_mul_of_nonneg_right
      (mul_le_mul ac bc' (Nat.cast_nonneg B.card) (Nat.cast_nonneg T)) capn
    _ = _ := by dsimp [cap]; ring

/-- The D5 bound charges an additional power of two if the exponent
exceeds the one-word threshold. -/
theorem early_modulus_cell_of_power {n A r i h e : ℕ} (hn : 1999 ≤ n)
    (exponents : 43+2*(r+i)+2 ≤ h+e) (score : (2:ℕ)^(4*h) ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^r) (2*2^r)) (bbox : B ⊆ Ico (2^i) (2*2^i))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1) :
    |halfTentRectangle n A M B w c|/Real.sqrt ((n:ℝ)^2+2*n) ≤ value (2^e) := by
  let X := (n:ℝ)^2+2*n
  let S := Real.sqrt X
  let radius : ℝ := halfRadius n
  have Xp : 0<X := by
    dsimp [X]
    have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    positivity
  have Sp : 0<S := Real.sqrt_pos.mpr Xp
  have hrS : S ≤ 4*radius := by
    have hs : S ≤ (n:ℝ)+1 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      dsimp [X]
      nlinarith
    have h : n+1 ≤ 4*halfRadius n := by unfold halfRadius; omega
    have hR : ((n+1:ℕ):ℝ) ≤ ((4*halfRadius n:ℕ):ℝ) := Nat.cast_le.mpr h
    push_cast at hR
    exact hs.trans hR
  have prog := halfTent_D5_quadratic (A:=A) (show 2≤n by omega) (by positivity : 0<(2:ℕ)^r)
    (by positivity : 0<(2:ℕ)^i) M B w c mbox bbox mw bc
  have low : (2:ℕ)^h ≤ n^2+2*n := by
    by_contra! hl
    have higher := pow_lt_pow_left₀ hl (Nat.zero_le _) (by decide : (4:ℕ)≠0)
    rw [←pow_mul,Nat.mul_comm h 4] at higher
    exact (not_le_of_gt higher) score
  have lowR : (2:ℝ)^h ≤ X := by
    have h' : (((2:ℕ)^h:ℕ):ℝ) ≤ ((n^2+2*n:ℕ):ℝ) := Nat.cast_le.mpr low
    push_cast at h'
    exact h' 
  let prod := (((2^r:ℕ):ℝ)*((2^i:ℕ):ℝ))^2
  change |halfTentRectangle n A M B w c| ≤ prod/radius at prog
  change |halfTentRectangle n A M B w c|/S ≤ value (2^e)
  have Rp : 0<radius := by dsimp [radius,halfRadius]; exact Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ (prod/radius)/S := div_le_div_of_nonneg_right prog Sp.le
    _ ≤ 4*prod/X := by
      rw [div_div]
      have den : X/4 ≤ radius*S := by
        rw [div_le_iff₀ (by norm_num)]
        have hh := mul_le_mul_of_nonneg_right hrS Sp.le
        have sq : S^2 = X := Real.sq_sqrt Xp.le
        nlinarith only [hh,sq]
      have h := div_le_div_of_nonneg_left (show 0≤prod by dsimp [prod]; positivity)
        (show 0<X/4 by positivity) den
      exact h.trans_eq (by rw [div_div_eq_mul_div]; ring)
    _ ≤ _ := by
      have eq : 4*prod*(2:ℝ)^43 = (2:ℝ)^(43+2*(r+i)+2) := by
        dsimp only [prod]
        push_cast
        rw [show (4:ℝ)=2^(2:ℕ) by norm_num,←pow_add,←pow_mul,←pow_add,←pow_add]
        congr 1
        omega
      simp only [value,Nat.cast_pow,Nat.cast_ofNat]
      rw [div_le_div_iff₀ Xp (by positivity),eq]
      calc
        _ ≤ (2:ℝ)^(h+e) := pow_le_pow_right₀ (by norm_num) exponents
        _ = (2:ℝ)^e*(2:ℝ)^h := by rw [Nat.add_comm h e,pow_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left lowR (by positivity)

/-- A low modulus bit costs one fixed-point unit at the D5 cutoff. -/
theorem early_modulus_cell {n A r i h : ℕ} (hn : 1999 ≤ n)
    (exponents : 43+2*(r+i)+2 ≤ h) (score : (2:ℕ)^(4*h) ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^r) (2*2^r)) (bbox : B ⊆ Ico (2^i) (2*2^i))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1) :
    |halfTentRectangle n A M B w c|/Real.sqrt ((n:ℝ)^2+2*n) ≤ value 1 :=
  early_modulus_cell_of_power (e:=0) hn exponents score M B w c mbox bbox mw bc

private theorem terminal_low_exponent {r : ℕ} (hr : r < 602) :
    43+2*(r+295)+2 ≤ 1837 := by omega

/-- The whole error sum for the selected marked-prime bit 295. This
uses D5 for the first 602 moduli, D7 for the remaining 140, and
the half-radius fixed-point debit word (16827125). -/
theorem terminal1837_full_modulus_error_word {n A : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^7348 ≤ (n^2+2*n)^4)
    (M : ℕ → Finset ℕ) (B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : ∀ r≤741, M r ⊆ Ico (2^r) (2*2^r))
    (bbox : B ⊆ Ico (2^295) (2*2^295))
    (prime : ∀ q ∈ B,q.Prime) (mw : ∀ r≤741, ∀ m ∈ M r, |w m| ≤ 1)
    (bc : ∀ d ∈ B, |c d| ≤ 1)
    (mcount : ∀ r ∈ Icc 602 741, ((M r).card:ℝ) ≤ (623/1000:ℝ)*((2^r:ℕ):ℝ))
    (bcount : (B.card:ℝ) ≤ (1001/(690*295):ℝ)*((2^295:ℕ):ℝ))
    {normR weightR : ℝ} (hnorm0 : 0≤normR) (hweight0 : 0≤weightR)
    (hnorm : normR≤(248*742/400:ℝ)) (hweight : weightR≤((3626-max 742 (4*295))/3626:ℝ)) :
    weightR*normR*(∑ r ∈ range 742,
      |halfTentRectangle n A (M r) B w c|/Real.sqrt ((n:ℝ)^2+2*n)) ≤ value 16827125 := by
  let f (r : ℕ) := |halfTentRectangle n A (M r) B w c|/Real.sqrt ((n:ℝ)^2+2*n)
  change weightR*normR*(∑ r ∈ range 742, f r) ≤ value 16827125
  have high : (∑ r ∈ Icc 602 741, f r) ≤ 4*value 13405 :=
    terminal1837_high_moduli_le hn hA score M B w c
      (fun r hr ↦ mbox r (mem_Icc.mp hr).2) bbox prime
      (fun r hr ↦ mw r (mem_Icc.mp hr).2) bc mcount bcount
  have sc : (2:ℕ)^(4*1837) ≤ (n^2+2*n)^4 := by
    rw [show (4:ℕ)*1837=7348 by decide]
    exact score
  have low : (∑ r ∈ range 602, f r) ≤ 602*value 1 := by
    calc
      _ ≤ ∑ _r ∈ range 602, value 1 := sum_le_sum (fun r hr ↦ by
        have hr' := mem_range.mp hr
        have upper : r ≤ 741 := hr'.le.trans (by decide : 602≤741)
        exact early_modulus_cell (h:=1837) hn (terminal_low_exponent hr') sc (M r) B w c
          (mbox r upper) bbox (mw r upper) bc)
      _ = _ := by simp
  have split : Ico 602 742 = Icc 602 741 := by ext r; simp only [mem_Ico,mem_Icc]; omega
  rw [← sum_range_add_sum_Ico f (by decide : 602≤742),split]
  exact terminal1837_mark_error_le hnorm0 hweight0 hnorm hweight low high


end

end OppermannP2.BrunLedger
