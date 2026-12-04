import OppermannP2.Analytic.BrunBudget
import LegendreP2.DyadicProfileReadout
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Common bound for the spatial prices in a consecutive run of modulus bits. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real
open BrunBudget

private theorem halfDecay : (2:ℝ)^(-(1/2:ℝ)) ≤ 177/250 := by
  rw [rpow_neg (by norm_num), ←sqrt_eq_rpow]
  have root : (250/177:ℝ) ≤ sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [inv_eq_one_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [root])

/-- The exponent drops by at least one half per bit. A single rational
ratio gives a directed bound for every point in the run. -/
theorem power_le_run_end {current last : ℝ} {distance : ℕ}
    (drop : current ≤ last-(distance:ℝ)/2) :
    (2:ℝ)^current ≤ (2:ℝ)^last*(177/250:ℝ)^distance := by
  calc
    _ ≤ (2:ℝ)^(last-(distance:ℝ)/2) := rpow_le_rpow_of_exponent_le (by norm_num) drop
    _ = (2:ℝ)^last*((2:ℝ)^(-(1/2:ℝ)))^distance := by
      rw [show last-(distance:ℝ)/2=last+(-(1/2:ℝ))*(distance:ℝ) by ring,
        rpow_add (by norm_num),rpow_mul_natCast (by norm_num)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) halfDecay _) (by positivity)

/-- Sum a run using a single directed endpoint price and a uniform
allowance per word. -/
theorem run_sum_le {cost : ℕ → ℝ} {width : ℕ} {right allowance ratio : ℝ}
    (nonunit : ratio≠1) (atDistance : ∀ k<width, cost k ≤ right*ratio^k+allowance) :
    (∑ k∈range width, cost k) ≤ right*((1-ratio^width)/(1-ratio))+(width:ℝ)*allowance := by
  calc
    _ ≤ ∑ k∈range width, (right*ratio^k+allowance) :=
      sum_le_sum (fun k hk => atDistance k (mem_range.mp hk))
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,geom_sum_eq nonunit,sum_const,card_range,nsmul_eq_mul]
      congr 2
      have below : 1-ratio≠0 := sub_ne_zero.mpr nonunit.symm
      have above : ratio-1≠0 := sub_ne_zero.mpr nonunit
      field_simp
      ring

/-- D6 and D7 use the same directed decay for their three powers. The
axis that carries the shift may grow, and the shift grows at most as fast. -/
theorem brun_powers_le_run_end {p t j P T J a distance : ℕ}
    (pMono : p≤P) (tMono : t≤T) (jMono : j≤J) (shift : J+p≤j+P)
    (room : distance+p+t≤P+T) :
    let q := (177/250:ℝ)^distance
    binaryPower ((diagonalNumerator p t j a:ℝ)/8) ≤
        binaryPower ((diagonalNumerator P T J a:ℝ)/8)*q ∧
      binaryPower ((positiveNumerator p t j a:ℝ)/32) ≤
        binaryPower ((positiveNumerator P T J a:ℝ)/32)*q ∧
      binaryPower ((negativeNumerator p t j a:ℝ)/32) ≤
        binaryPower ((negativeNumerator P T J a:ℝ)/32)*q := by
  have pp : (p:ℝ)≤P := by exact_mod_cast pMono
  have tt : (t:ℝ)≤T := by exact_mod_cast tMono
  have jj : (j:ℝ)≤J := by exact_mod_cast jMono
  have sl : (J:ℝ)+p≤(j:ℝ)+P := by exact_mod_cast shift
  have span : (distance:ℝ)+p+t≤(P:ℝ)+T := by exact_mod_cast room
  dsimp only [binaryPower]
  refine ⟨power_le_run_end ?_,power_le_run_end ?_,power_le_run_end ?_⟩
  · unfold diagonalNumerator
    push_cast
    linarith only [tt,sl,span]
  · unfold positiveNumerator
    push_cast
    linarith only [pp,jj,span]
  · unfold negativeNumerator
    push_cast
    linarith only [sl,span,Nat.cast_nonneg (α:=ℝ) distance]

theorem lengthFactor_le_run_start {p j P J : ℕ} (shift : J+p≤j+P) :
    lengthFactor P J ≤ lengthFactor p j := by
  have sl : (J:ℝ)+p≤(j:ℝ)+P := by exact_mod_cast shift
  apply sqrt_le_sqrt
  apply add_le_add_right _ 1
  exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [sl])

private theorem rescale_power {first last q weight : ℝ} (nonneg : 0≤weight)
    (h : binaryPower first≤binaryPower last*q) :
    weight*binaryPower first≤q*(weight*binaryPower last) := by
  convert mul_le_mul_of_nonneg_left h nonneg using 1
  ring

/-- The weighted linear combination for D6 retains the same decay. -/
theorem d6_run_le_endpoint {p t P T a distance : ℕ} {rho : ℝ} (rhoPos : 0≤rho)
    (pMono : p≤P) (tMono : t≤T) (room : distance+p+t≤P+T) :
    let fees := fun (x y : ℕ) => 2.55*binaryPower ((diagonalNumerator x y x a:ℝ)/8)+
      6.60*sqrt rho*binaryPower ((positiveNumerator x y x a:ℝ)/32)+
      27.82*rho^(1/4:ℝ)*binaryPower ((negativeNumerator x y x a:ℝ)/32)
    fees p t ≤ (177/250:ℝ)^distance*fees P T := by
  obtain ⟨dia,pos,neg⟩ := brun_powers_le_run_end pMono tMono pMono (by omega) room (a:=a)
  have d := rescale_power (by norm_num : (0:ℝ)≤2.55) dia
  have e := rescale_power (by positivity : 0≤(6.60:ℝ)*sqrt rho) pos
  have f := rescale_power (by positivity : 0≤(27.82:ℝ)*rho^(1/4:ℝ)) neg
  dsimp only at d e f ⊢
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add d e) f

/-- The D7 quadratic combination retains the same relative factor as its
three constituents. -/
theorem sqrt_three_squares_le_scaled {a b c A B C q : ℝ}
    (aPos : 0≤a) (bPos : 0≤b) (cPos : 0≤c) (qPos : 0≤q)
    (first : a≤q*A) (second : b≤q*B) (third : c≤q*C) :
    sqrt (a^2+b^2+c^2) ≤ q*sqrt (A^2+B^2+C^2) := by
  calc
    _ ≤ sqrt ((q*A)^2+(q*B)^2+(q*C)^2) :=
      sqrt_le_sqrt (add_le_add (add_le_add (pow_le_pow_left₀ aPos first 2)
        (pow_le_pow_left₀ bPos second 2)) (pow_le_pow_left₀ cPos third 2))
    _ = sqrt (q^2*(A^2+B^2+C^2)) := by
      congr 1
      ring
    _ = _ := by rw [sqrt_mul (sq_nonneg q),sqrt_sq qPos]

/-- A D7 run keeps its two lag coefficients. Hold the length factor at
the left endpoint and quote the other three factors at the right endpoint. -/
theorem d7_run_le_endpoint {p t j P T J a distance : ℕ} {α β L : ℝ}
    (pMono : p≤P) (tMono : t≤T) (jMono : j≤J) (shift : J+p≤j+P)
    (room : distance+p+t≤P+T) (length : lengthFactor p j≤L) :
    let q := (177/250:ℝ)^distance
    lengthFactor p j * sqrt (diagonalPart p t j a^2+positivePart p t j a α^2+negativePart p t j a β^2) ≤
      q * (L * sqrt (diagonalPart P T J a^2+positivePart P T J a α^2+negativePart P T J a β^2)) := by
  dsimp only
  let q := (177/250:ℝ)^distance
  have qPos : 0≤q := by dsimp [q]; positivity
  have ⟨dia,pos,neg⟩ := brun_powers_le_run_end pMono tMono jMono shift room (a:=a)
  have d := rescale_power (by norm_num : (0:ℝ)≤2.55) dia
  have e := rescale_power (by positivity : 0≤(9.72:ℝ)*sqrt α) pos
  have f := rescale_power (by positivity : 0≤(26.20:ℝ)*sqrt β) neg
  have n₀ : 0≤diagonalPart p t j a := by
    unfold diagonalPart
    exact mul_nonneg (by norm_num) (binaryPower_pos _).le
  have n₁ : 0≤positivePart p t j a α := by
    unfold positivePart
    exact mul_nonneg (by positivity) (binaryPower_pos _).le
  have n₂ : 0≤negativePart p t j a β := by
    unfold negativePart
    exact mul_nonneg (by positivity) (binaryPower_pos _).le
  let endpoint := sqrt (diagonalPart P T J a^2+positivePart P T J a α^2+negativePart P T J a β^2)
  have joint : sqrt (diagonalPart p t j a^2+positivePart p t j a α^2+negativePart p t j a β^2) ≤ q*endpoint :=
    sqrt_three_squares_le_scaled n₀ n₁ n₂ qPos d e f
  have LPos : 0≤L := (sqrt_nonneg _ : 0≤lengthFactor p j).trans length
  change _ ≤ q*(L*endpoint)
  exact (mul_le_mul length joint (sqrt_nonneg _) LPos).trans_eq (by ring)

/-- A run may use its existing right-end integer D7 word. The length
correction accounts for the possibly larger factor at the left endpoint. -/
theorem d7_run_le_word {p t j P T J a distance : ℕ} {α β L : ℝ}
    (pMono : p≤P) (tMono : t≤T) (jMono : j≤J) (shift : J+p≤j+P)
    (room : distance+p+t≤P+T) (length : lengthFactor p j≤L)
    {words : Powers} {αw βw : ℕ} (endpointFitted : ValidPowers P T J a words)
    (ha : α≤value αw) (hb : β≤value βw) :
    let q := (177/250:ℝ)^distance
    lengthFactor p j * sqrt (diagonalPart p t j a^2+positivePart p t j a α^2+negativePart p t j a β^2) ≤
      q*(L/lengthFactor P J)*value (rectangleWord words αw βw) := by
  dsimp only
  let q := (177/250:ℝ)^distance
  let D := sqrt (diagonalPart P T J a^2+positivePart P T J a α^2+negativePart P T J a β^2)
  have LPos : 0≤L := (sqrt_nonneg _ : 0≤lengthFactor p j).trans length
  have endPos : 0<lengthFactor P J := by
    unfold lengthFactor
    exact sqrt_pos.mpr (add_pos zero_lt_one (binaryPower_pos _))
  have endpoint : lengthFactor P J*D ≤ value (rectangleWord words αw βw) :=
    rectangleWord_sound endpointFitted ha hb
  calc
    _ ≤ q*(L*D) := d7_run_le_endpoint pMono tMono jMono shift room length
    _ = (q*(L/lengthFactor P J))*(lengthFactor P J*D) := by
      field_simp [endPos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left endpoint (by positivity)

/-- The actual rectangle in either half window may be quoted by the
integer word at the common right endpoint of its D7 run. -/
theorem halfTent_D7_run_word {n A p t j P T J a distance : ℕ} (hn : 1999≤n)
    (hA : A=n^2 ∨ A=n*(n+1)) (shortAxis : j≤p) (score : (2:ℕ)^a≤(n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ→ℝ)
    (mbox : M⊆Ico (2^t) (2*2^t)) (bbox : B⊆Ico (2^p) (2*2^p))
    (mw : ∀ m∈M, |w m|≤1) (bc : ∀ d∈B, |c d|≤1)
    {ρ τ α β L : ℝ} (hρ : 0≤ρ) (hτ : 0≤τ) (hα : 0≤α) (hβ : 0≤β)
    (mcount : (M.card:ℝ)≤τ*((2^t:ℕ):ℝ)) (bcount : (B.card:ℝ)≤ρ*((2^p:ℕ):ℝ))
    (hpos : ∀ u∈B, ∑ d∈BrunRectangle.forwardLags B (2^j) u, BrunLag.positiveWeight ((2^j:ℕ):ℝ) d
      ≤ α*((2^j:ℕ):ℝ))
    (hneg : ∀ u∈B, ∑ d∈BrunRectangle.forwardLags B (2^j) u, BrunLag.negativeWeight ((2^j:ℕ):ℝ) d
      ≤ β*sqrt ((2^j:ℕ):ℝ))
    (pMono : p≤P) (tMono : t≤T) (jMono : j≤J) (shift : J+p≤j+P)
    (room : distance+p+t≤P+T) (length : lengthFactor p j≤L)
    {words : Powers} {αw βw : ℕ} (endpointFitted : ValidPowers P T J a words)
    (ha : α≤value αw) (hb : β≤value βw) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤
      sqrt (ρ*τ)*((177/250:ℝ)^distance*(L/lengthFactor P J)*value (rectangleWord words αw βw)) :=
  (halfTent_D7_quarter_score hn hA shortAxis score M B w c mbox bbox mw bc hρ hτ hα hβ
    mcount bcount hpos hneg).trans (mul_le_mul_of_nonneg_left
    (d7_run_le_word pMono tMono jMono shift room length endpointFitted ha hb) (sqrt_nonneg _))

open LegendreP2.DyadicBlockMachine.PriceWords in
/-- Between the small-modulus range and the thirteen tail support columns,
all modulus bits use the same density word. -/
theorem supportWord_middle (profile : ℕ→ℕ→ℕ) {q j r : ℕ} (floor : 15≤r) (room : r+15<q) :
    supportWord profile q j r = rational 623000 1000000 := by
  have outside : ¬q-r≤15 := by omega
  simp [supportWord,outside,squarefreeWord,LegendreP2.DyadicAxisDensity.squarefreePPM,floor]

#print axioms power_le_run_end
#print axioms run_sum_le
#print axioms brun_powers_le_run_end
#print axioms lengthFactor_le_run_start
#print axioms d6_run_le_endpoint
#print axioms sqrt_three_squares_le_scaled
#print axioms d7_run_le_endpoint
#print axioms d7_run_le_word
#print axioms halfTent_D7_run_word
#print axioms supportWord_middle

end OppermannP2.D9CoarseProfile
