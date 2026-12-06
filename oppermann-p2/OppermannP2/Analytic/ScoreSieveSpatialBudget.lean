import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport the spatial budget of the score sieve from one lower
height to the entire upper ray. This concerns the scalar upper bound
after the spatial estimate. -/

namespace OppermannP2.ScoreSieveSpatialBudget

open Real Finset
open scoped BigOperators

noncomputable section

def comparison (L : ℝ) : ℝ := 1.02 + 0.32 * log (1104 * L)

def crossed (j : ℝ) : ℝ :=
  4 * (2*j+1) * (j+1) * (0.896*j^2 + 0.74*j^3) +
    2 * (j+1) * (0.896*j + 0.74*j^2) + 2 * (0.896 + 0.74*j)

def below (j : ℝ) : ℝ := 0.896 + 0.74 * j

private def diagonalDecay : ℝ := 1/2 - 4811/10000
private def positiveDecay : ℝ := 1/2 - 216287/450000

def envelopeWith (crossPositive lowPositive L : ℝ) : ℝ :=
  let j := comparison L
  (0.124 / (0.4851 * 0.56)) *
    (37 * (L * crossed j) * exp (-diagonalDecay*L) +
     crossPositive * (L * crossed j) * exp (-positiveDecay*L) +
     lowPositive * (L * below j) * exp (-positiveDecay*L) +
     (L * below j * (9*L+1)) * exp (-L/58) +
     (2*0.38*0.70 * L^3) * exp (-0.218*L))

abbrev envelope := envelopeWith 264 562
abbrev taperedEnvelope := envelopeWith 180 175

private theorem comparison_pos {a : ℝ} (ha : 1 ≤ a) : 0 < comparison a := by
  have h := log_nonneg (show (1:ℝ) ≤ 1104*a by linarith)
  unfold comparison
  linarith only [h]

private theorem comparison_ratio {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    comparison b ≤ comparison a * (b/a) := by
  have ap : 0 < a := by linarith
  have bp := ap.trans_le hab
  have ratio_pos := div_pos bp ap
  have ratio : 1 ≤ b/a := (one_le_div ap).mpr hab
  have lower : (0.32:ℝ) ≤ comparison a := by
    have h := log_nonneg (show (1:ℝ) ≤ 1104*a by linarith)
    unfold comparison
    linarith only [h]
  have log_id : log (1104*b) = log (1104*a) + log (b/a) := by
    rw [← log_mul (by positivity) ratio_pos.ne']
    congr 1
    field_simp
  have estimate := log_le_sub_one_of_pos ratio_pos
  have product := mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr ratio)
  unfold comparison at product ⊢
  rw [log_id]
  nlinarith only [estimate, product]

private def crossedCoefficient : ℕ → ℝ
  | 0 => 2*0.896
  | 1 => 2*0.896+2*0.74
  | 2 => 6*0.896+2*0.74
  | 3 => 12*0.896+6*0.74
  | 4 => 8*0.896+12*0.74
  | _ => 8*0.74

private theorem crossed_eq_sum (j : ℝ) :
    crossed j = ∑ i ∈ range 6, crossedCoefficient i * j^i := by
  norm_num [crossed, crossedCoefficient, sum_range_succ]
  ring

private theorem crossedCoefficient_nonneg {i : ℕ} (bound : i < 6) :
    0 ≤ crossedCoefficient i := by
  interval_cases i <;> norm_num [crossedCoefficient]

private theorem crossed_growth {x y factor : ℝ} (xn : 0 ≤ x) (yn : 0 ≤ y)
    (fe : 1 ≤ factor) (xy : x ≤ y*factor) :
    crossed x ≤ crossed y * factor^5 := by
  rw [crossed_eq_sum, crossed_eq_sum, sum_mul]
  apply sum_le_sum
  intro i hi
  have bound := mem_range.mp hi
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xn xy i)
    (crossedCoefficient_nonneg bound))
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ fe (by omega))
    (mul_nonneg (crossedCoefficient_nonneg bound) (pow_nonneg yn _))

private theorem below_growth {x y factor : ℝ} (fe : 1 ≤ factor) (xy : x ≤ y*factor) :
    below x ≤ below y * factor := by
  have affine := mul_le_mul_of_nonneg_left xy (by norm_num : (0:ℝ) ≤ 0.74)
  unfold below
  nlinarith only [fe, affine]

private theorem transport {a b c d rate : ℝ} {degree : ℕ} (ap : 0 < a)
    (order : a ≤ b) (nonneg : 0 ≤ c) (grow : d ≤ c*(b/a)^degree)
    (decline : (degree:ℝ)/a ≤ rate) :
    d*exp (-rate*b) ≤ c*exp (-rate*a) := by
  have ratio : b/a ≤ exp ((b-a)/a) := by
    have e := add_one_le_exp ((b-a)/a)
    rwa [show (b-a)/a+1=b/a by field_simp; ring] at e
  have raised := pow_le_pow_left₀ (div_nonneg (ap.le.trans order) ap.le) ratio degree
  rw [← exp_nat_mul] at raised
  calc
    _ ≤ c*exp ((degree:ℝ)*((b-a)/a))*exp (-rate*b) :=
      mul_le_mul_of_nonneg_right (grow.trans (mul_le_mul_of_nonneg_left raised nonneg)) (exp_pos _).le
    _ = c*exp ((degree:ℝ)*((b-a)/a) - rate*b) := by
      rw [show (degree:ℝ)*((b-a)/a) - rate*b =
        (degree:ℝ)*((b-a)/a) + (-rate*b) by ring, exp_add, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ nonneg
      apply exp_le_exp.mpr
      have e := mul_le_mul_of_nonneg_right decline (sub_nonneg.mpr order)
      calc
        _ = (degree/a)*(b-a)-rate*b := by ring
        _ ≤ _ := by nlinarith only [e]

theorem envelopeWith_antitone {crossPositive lowPositive : ℝ}
    (crossPos : 0 ≤ crossPositive) (lowPos : 0 ≤ lowPositive) :
    AntitoneOn (envelopeWith crossPositive lowPositive) (Set.Ici 1430) := by
  intro a ha b _ hab
  change 1430 ≤ a at ha
  have ap : 0 < a := by linarith
  have bp := ap.trans_le hab
  let x := b/a
  have xe : 1 ≤ x := (one_le_div ap).mpr hab
  have bx : b = a*x := by
    dsimp only [x]
    field_simp
  have ja := comparison_pos (by linarith : 1 ≤ a)
  have jb := comparison_pos (by linarith : 1 ≤ b)
  have comp := comparison_ratio (by linarith : 1 ≤ a) hab
  change comparison b ≤ comparison a*x at comp
  have crossed_a : 0 ≤ crossed (comparison a) := by
    unfold crossed
    positivity
  have below_a : 0 ≤ below (comparison a) := by
    unfold below
    positivity
  have crossed_x := crossed_growth jb.le ja.le xe comp
  have below_x := below_growth xe comp
  have crossed_total : b*crossed (comparison b) ≤ a*crossed (comparison a)*x^6 := by
    calc
      _ ≤ b*(crossed (comparison a)*x^5) := mul_le_mul_of_nonneg_left crossed_x bp.le
      _ = _ := by rw [bx]; ring
  have below_total : b*below (comparison b) ≤ a*below (comparison a)*x^2 := by
    calc
      _ ≤ b*(below (comparison a)*x) := mul_le_mul_of_nonneg_left below_x bp.le
      _ = _ := by rw [bx]; ring
  have extra : 9*b+1 ≤ (9*a+1)*x := by nlinarith only [bx, xe]
  have below_extra : b*below (comparison b)*(9*b+1) ≤ a*below (comparison a)*(9*a+1)*x^3 := by
    have forward := mul_le_mul below_total extra (by linarith) (by positivity)
    calc
      _ ≤ _ := forward
      _ = _ := by ring
  have trivial : 2*0.38*0.70*b^3 = (2*0.38*0.70*a^3)*x^3 := by rw [bx]; ring
  have rate (k : ℕ) (r : ℝ) (h : (k:ℝ) ≤ 1430*r) (rpos : 0 ≤ r) : (k:ℝ)/a ≤ r := by
    have scale : (1430:ℝ)*r ≤ r*a := by
      rw [mul_comm r a]
      exact mul_le_mul_of_nonneg_right ha rpos
    exact (div_le_iff₀ ap).mpr (h.trans scale)
  have first := transport ap hab (mul_nonneg ap.le crossed_a) crossed_total
    (rate 6 diagonalDecay (by norm_num [diagonalDecay]) (by norm_num [diagonalDecay]))
  have second := transport ap hab (mul_nonneg ap.le crossed_a) crossed_total
    (rate 6 positiveDecay (by norm_num [positiveDecay]) (by norm_num [positiveDecay]))
  have third := transport ap hab (mul_nonneg ap.le below_a) below_total
    (rate 2 positiveDecay (by norm_num [positiveDecay]) (by norm_num [positiveDecay]))
  have fourth := transport ap hab (by positivity : 0 ≤ a*below (comparison a)*(9*a+1)) below_extra
    (rate 3 (1/58) (by norm_num) (by norm_num))
  have fifth := transport ap hab (by positivity : 0 ≤ 2*0.38*0.70*a^3) trivial.le
    (rate 3 0.218 (by norm_num) (by norm_num))
  unfold envelopeWith
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show -b/58 = -(1/58:ℝ)*b by ring, show -a/58 = -(1/58:ℝ)*a by ring]
  have first_scaled := mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ) ≤ 37)
  have second_scaled := mul_le_mul_of_nonneg_left second crossPos
  have third_scaled := mul_le_mul_of_nonneg_left third lowPos
  nlinarith only [first_scaled, second_scaled, third_scaled, fourth, fifth]

theorem envelope_antitone : AntitoneOn envelope (Set.Ici 1450) :=
  (envelopeWith_antitone (by norm_num) (by norm_num)).mono
    (fun _ a => (by norm_num : (1430:ℝ) ≤ 1450).trans a)

private theorem exp_lower_power {x word : ℝ} (pos : 0 < word)
    (h : word ≤ exp (x/64)) : exp (-x) ≤ 1/word^64 := by
  have power := pow_le_pow_left₀ pos.le h 64
  rw [← exp_nat_mul, show (64:ℕ)*(x/64)=x by push_cast; ring] at power
  rw [exp_neg, one_div]
  exact inv_anti₀ (by positivity) power

private theorem start_comparison : comparison 1450.75 ≤ 5.592 := by
  let x : ℝ := 14.2875/32
  have base : (1.56280:ℝ) ≤ exp x := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (x:=x) (by norm_num [x]) 12)
    norm_num [x, sum_range_succ, Nat.factorial_succ]
  have power := pow_le_pow_left₀ (by norm_num : 0 ≤ (1.56280:ℝ)) base 32
  rw [← exp_nat_mul, show (32:ℕ)*x = (14.2875:ℝ) by norm_num [x]] at power
  have magnitude : (1104:ℝ)*1450.75 ≤ exp 14.2875 :=
    (by norm_num : (1104:ℝ)*1450.75 ≤ (1.56280:ℝ)^32).trans power
  have log_bound := (log_le_iff_le_exp (by norm_num)).mpr magnitude
  unfold comparison
  linarith only [log_bound]

private theorem start_envelope : envelope 1450.75 < 0.00778 := by
  let a : ℝ := 1450.75
  have comparison_a : 0 < comparison a := comparison_pos (by norm_num [a])
  have rank : comparison a ≤ 5.592 := start_comparison
  have diagonal : exp (-diagonalDecay*a) ≤ 1/(1.5348376:ℝ)^64 := by
    rw [neg_mul]
    apply exp_lower_power (by norm_num : (0:ℝ) < 1.5348376)
    refine le_trans ?_ (sum_le_exp_of_nonneg (x:=diagonalDecay*a/64) (by norm_num [diagonalDecay, a]) 12)
    norm_num [diagonalDecay, a, sum_range_succ, Nat.factorial_succ]
  have positiveMode : exp (-positiveDecay*a) ≤ 1/(1.5510036:ℝ)^64 := by
    rw [neg_mul]
    apply exp_lower_power (by norm_num : (0:ℝ) < 1.5510036)
    refine le_trans ?_ (sum_le_exp_of_nonneg (x:=positiveDecay*a/64) (by norm_num [positiveDecay, a]) 12)
    norm_num [positiveDecay, a, sum_range_succ, Nat.factorial_succ]
  have belowMode : exp (-a/58) ≤ 1/(1.4782028:ℝ)^64 := by
    rw [neg_div]
    apply exp_lower_power (by norm_num : (0:ℝ) < 1.4782028)
    refine le_trans ?_ (sum_le_exp_of_nonneg (x:=a/58/64) (by norm_num [a]) 12)
    norm_num [a, sum_range_succ, Nat.factorial_succ]
  have trivial : exp (-0.218*a) ≤ 1/(2:ℝ)^64 := by
    rw [neg_mul]
    apply exp_lower_power (by norm_num : (0:ℝ) < 2)
    have small : (2:ℝ) ≤ exp 1 := by
      have estimate := add_one_le_exp (1:ℝ)
      norm_num at estimate
      exact estimate
    exact small.trans (exp_le_exp.mpr (by norm_num [a]))
  have c : crossed (comparison a) ≤ crossed 5.592 := by
    simpa using crossed_growth comparison_a.le (by norm_num : (0:ℝ) ≤ 5.592)
      (show (1:ℝ) ≤ 1 from le_rfl) (by simpa using rank)
  have l : below (comparison a) ≤ below 5.592 := by unfold below; gcongr
  have cross_nonneg : 0 ≤ crossed (comparison a) := by unfold crossed; positivity
  have below_nonneg : 0 ≤ below (comparison a) := by unfold below; positivity
  change envelope a < _
  apply lt_of_le_of_lt ?_ (show (0.124 / (0.4851 * 0.56)) *
    (37 * (a*crossed 5.592)/(1.5348376:ℝ)^64 +
     264 * (a*crossed 5.592)/(1.5510036:ℝ)^64 +
     562 * (a*below 5.592)/(1.5510036:ℝ)^64 +
     (a*below 5.592*(9*a+1))/(1.4782028:ℝ)^64 +
     (2*0.38*0.70*a^3)/(2:ℝ)^64) < 0.00778 by norm_num [a, crossed, below])
  unfold envelope envelopeWith
  simp only [div_eq_mul_inv, one_mul] at diagonal positiveMode belowMode trivial ⊢
  gcongr <;> norm_num [a, crossed, below]

/-- One checked scalar evaluation certifies the spatial budget at
every binary height from 2093 onwards. -/
theorem envelope_lt {L : ℝ} (height : 2093 * log 2 ≤ L) : envelope L < 0.00778 := by
  have base : (1450.75:ℝ) ≤ 2093 * log 2 := by linarith only [log_two_gt_d9]
  exact (envelope_antitone (by norm_num) (le_trans (by norm_num) (base.trans height))
    (base.trans height)).trans_lt start_envelope

private theorem tapered_start : taperedEnvelope 1430.64 < 0.00861 := by
  let a : ℝ := 1430.64
  have cmp := comparison_pos (show 1 ≤ a by norm_num [a])
  have rank : comparison a ≤ 5.5873 := by
    let x : ℝ := 14.2728/32
    have base : (1.56209:ℝ) ≤ exp x := by
      refine le_trans ?_ (sum_le_exp_of_nonneg (x:=x) (by norm_num [x]) 12)
      norm_num [x,sum_range_succ,Nat.factorial_succ]
    have power := pow_le_pow_left₀ (by norm_num : 0 ≤ (1.56209:ℝ)) base 32
    rw [← exp_nat_mul, show (32:ℕ)*x = (14.2728:ℝ) by norm_num [x]] at power
    have log_bound := (log_le_iff_le_exp (by norm_num [a] : 0 < 1104*a)).mpr
      ((by norm_num [a] : 1104*a ≤ (1.56209:ℝ)^32).trans power)
    unfold comparison
    linarith only [log_bound]
  have diagonal : exp (-diagonalDecay*a) ≤ 1/(1.5257496:ℝ)^64 := by
    rw [neg_mul]
    apply exp_lower_power (by norm_num : (0:ℝ) < 1.5257496)
    refine le_trans ?_ (sum_le_exp_of_nonneg (x:=diagonalDecay*a/64) (by norm_num [diagonalDecay,a]) 12)
    norm_num [diagonalDecay,a,sum_range_succ,Nat.factorial_succ]
  have positiveMode : exp (-positiveDecay*a) ≤ 1/(1.5415960:ℝ)^64 := by
    rw [neg_mul]
    apply exp_lower_power (by norm_num : (0:ℝ) < 1.5415960)
    refine le_trans ?_ (sum_le_exp_of_nonneg (x:=positiveDecay*a/64) (by norm_num [positiveDecay,a]) 12)
    norm_num [positiveDecay,a,sum_range_succ,Nat.factorial_succ]
  have belowMode : exp (-a/58) ≤ 1/(1.4702162:ℝ)^64 := by
    rw [neg_div]
    apply exp_lower_power (by norm_num : (0:ℝ) < 1.4702162)
    refine le_trans ?_ (sum_le_exp_of_nonneg (x:=a/58/64) (by norm_num [a]) 12)
    norm_num [a,sum_range_succ,Nat.factorial_succ]
  have trivial : exp (-0.218*a) ≤ 1/(2:ℝ)^64 := by
    rw [neg_mul]
    apply exp_lower_power (by norm_num : (0:ℝ) < 2)
    have small : (2:ℝ) ≤ exp 1 := by
      have estimate := add_one_le_exp (1:ℝ)
      norm_num at estimate
      exact estimate
    exact small.trans (exp_le_exp.mpr (by norm_num [a]))
  have c : crossed (comparison a) ≤ crossed 5.5873 := by
    simpa using crossed_growth cmp.le (by norm_num : (0:ℝ) ≤ 5.5873)
      (show (1:ℝ) ≤ 1 from le_rfl) (by simpa using rank)
  have l : below (comparison a) ≤ below 5.5873 := by unfold below; gcongr
  have cross_nonneg : 0 ≤ crossed (comparison a) := by unfold crossed; positivity
  have below_nonneg : 0 ≤ below (comparison a) := by unfold below; positivity
  change taperedEnvelope a < _
  apply lt_of_le_of_lt ?_ (show (0.124 / (0.4851 * 0.56)) *
    (37 * (a*crossed 5.5873)/(1.5257496:ℝ)^64 +
     180 * (a*crossed 5.5873)/(1.5415960:ℝ)^64 +
     175 * (a*below 5.5873)/(1.5415960:ℝ)^64 +
     (a*below 5.5873*(9*a+1))/(1.4702162:ℝ)^64 +
     (2*0.38*0.70*a^3)/(2:ℝ)^64) < 0.00861 by norm_num [a,crossed,below])
  unfold taperedEnvelope envelopeWith
  simp only [div_eq_mul_inv,one_mul] at diagonal positiveMode belowMode trivial ⊢
  gcongr <;> norm_num [a,crossed,below]

theorem tapered_envelope_lt {L : ℝ} (height : 2064 * log 2 ≤ L) :
    taperedEnvelope L < 0.00861 := by
  have base : (1430.64:ℝ) ≤ 2064 * log 2 := by linarith only [log_two_gt_d9]
  exact (envelopeWith_antitone (by norm_num) (by norm_num) (by norm_num)
    ((by norm_num : (1430:ℝ) ≤ 1430.64).trans (base.trans height)) (base.trans height)).trans_lt tapered_start

#print axioms envelope_antitone
#print axioms envelope_lt
#print axioms tapered_envelope_lt

end
end OppermannP2.ScoreSieveSpatialBudget
