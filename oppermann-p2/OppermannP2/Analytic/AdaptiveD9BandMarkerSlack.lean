import OppermannP2.Analytic.AdaptiveD9BandPriceMonotone

/-! A uniform rounding allowance for each D5–D7 marked rectangle, using
only bounds on the two axis densities and the selected D7 length ratio. -/

namespace OppermannP2.BrunBudget

open LegendreP2
open WeightedMarkedRectangle (primeWord modulusWord)
open WeightedMarkedCell (Method)
open AdaptiveD9RepricedCells (Valid)
open private root_le productWord_mono from OppermannP2.Analytic.AdaptiveD9BandPriceMonotone

set_option Elab.async false
set_option maxHeartbeats 0

private theorem prime_density_cap {i : ℕ} (lo : 48 ≤ i) : primeWord i ≤ unit/32 := by
  unfold primeWord fractionWord
  apply (ceilDiv_le_iff_le_mul (show 0 < 690*i by omega)).mpr
  calc
    _ ≤ (unit/32)*(690*48) := by decide
    _ ≤ (unit/32)*(690*i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lo)
    _ = (690*i)*(unit/32) := Nat.mul_comm ..

private theorem modulus_density_cap (r : ℕ) {ρ : ℕ} (cap : ρ ≤ unit) : modulusWord r ρ ≤ unit := by
  unfold modulusWord
  split
  · exact (min_le_left ..).trans cap
  · exact cap

private theorem outer_cap {left right : ℕ} (a : left ≤ unit) (b : right ≤ unit/32) :
    upperRoot (productWord left right*unit) ≤ 3*(unit/16) := by
  apply root_le
  calc
    _ ≤ productWord unit (unit/32)*unit := Nat.mul_le_mul_right _ (productWord_mono a b)
    _ ≤ _ := by decide

private theorem root_le_one {w : ℕ} (h : w ≤ unit) : upperRoot (w*unit) ≤ unit :=
  root_le ((Nat.mul_le_mul_right _ h).trans_eq (by ring))

private theorem real_root_cap {x b : ℕ} (h : upperRoot x ≤ b) :
    (upperRoot x:ℝ)/unit ≤ (b:ℝ)/unit :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

private theorem mul_upper {a b A B : ℝ} (ha : a ≤ A) (hb : b ≤ B) (bp : 0≤b) (Ap : 0≤A) : a*b ≤ A*B :=
  mul_le_mul ha hb bp Ap

private theorem d7_length_cap {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {j p : ℕ} (jp : j≤p) : power (((j:ℤ)-p)*32) ≤ unit := by
  exact powerWord_le_of_least (by omega : ((j:ℤ)-p)*32 ≤ 0) (least _) (by decide)

private theorem d6_slack_cap {d l r : ℕ} (density : d ≤ unit)
    (outer : upperRoot (productWord l r*unit) ≤ 3*(unit/16)) : weightedD6Slack d l r 1 1 1 ≤ 12 := by
  let O := (upperRoot (productWord l r*unit):ℝ)/unit
  let R := (upperRoot (d*unit):ℝ)/unit
  let S := (upperRoot (upperRoot (d*unit)*unit):ℝ)/unit
  let E := (1*(255/100)+1)+((1*(66/10)+1)*R+1)+((1*(2782/100)+1)*S+1)
  have op : 0 ≤ O := by unfold O; positivity
  have ob : O ≤ 1/4 := (real_root_cap outer).trans (by norm_num [unit])
  have rb : R ≤ 1 := (real_root_cap (root_le_one density)).trans (by norm_num [unit])
  have sb : S ≤ 1 := (real_root_cap (root_le_one (root_le_one density))).trans (by norm_num [unit])
  have eb : E ≤ 43 := by dsimp [E]; linarith only [rb,sb]
  have prod := mul_upper eb ob op (by norm_num : (0:ℝ)≤43)
  change (E*O+1)*(80/100)+1 ≤ 12
  linarith only [prod]

private theorem d7_slack_cap {length pos neg l r : ℕ} (capL : length ≤ unit)
    (capP : pos ≤ ordinaryPositiveWord) (capN : neg ≤ ordinaryNegativeWord)
    (outer : upperRoot (productWord l r*unit) ≤ 3*(unit/16)) : weightedD7Slack length pos neg l r 1 1 1 ≤ 19 := by
  let L := (upperRoot ((unit+length)*unit):ℝ)/unit
  let O := (upperRoot (productWord l r*unit):ℝ)/unit
  let R := (upperRoot (pos*unit):ℝ)/unit
  let S := (upperRoot (neg*unit):ℝ)/unit
  let E := (1*(255/100)+1)+((1*R+1)*(972/100)+1)+((1*S+1)*(2620/100)+1)+1
  have lp : 0 ≤ L := by unfold L; positivity
  have op : 0 ≤ O := by unfold O; positivity
  have ob : O ≤ 3/16 := (real_root_cap outer).trans (by norm_num [unit])
  have lc : upperRoot ((unit+length)*unit) ≤ 23*(unit/16) := by
    apply root_le
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left capL _)).trans (by decide)
  have lb : L ≤ 23/16 := (real_root_cap lc).trans (by norm_num [unit])
  have rc : upperRoot (pos*unit) ≤ 9*(unit/16) := root_le
    ((Nat.mul_le_mul_right _ capP).trans (by decide))
  have sc : upperRoot (neg*unit) ≤ 19*(unit/16) := root_le
    ((Nat.mul_le_mul_right _ capN).trans (by decide))
  have rb : R ≤ 9/16 := (real_root_cap rc).trans (by norm_num [unit])
  have sb : S ≤ 19/16 := (real_root_cap sc).trans (by norm_num [unit])
  have eb : E ≤ 80 := by dsimp [E]; linarith only [rb,sb]
  have step := mul_upper eb lb lp (by norm_num : (0:ℝ)≤80)
  have el : E*L+1 ≤ 116 := by linarith only [step]
  have prod := mul_upper el ob op (by norm_num : (0:ℝ)≤116)
  change (((E*L+1)*O+1)*(77/100)+1) ≤ 19
  linarith only [prod]

theorem markedCellSlack_tight {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {a i r density : ℕ} (lo : 48 ≤ i) (cap : density ≤ unit) {shape : Method} (valid : Valid a i r shape) :
    markedCellSlack power i r density shape ≤ 19 := by
  have qp := prime_density_cap lo
  have dp := modulus_density_cap r cap
  have prime : primeWord i ≤ unit := qp.trans (by decide)
  have outer := outer_cap dp qp
  have outer' : upperRoot (productWord (primeWord i) (modulusWord r density)*unit) ≤ 3*(unit/16) := by
    rw [show productWord (primeWord i) (modulusWord r density)=productWord (modulusWord r density) (primeWord i) by
      unfold productWord; rw [Nat.mul_comm]]
    exact outer
  cases shape with
  | early => simp [markedCellSlack]
  | direct l q =>
    have small : productWord (primeWord i) density ≤ unit :=
      (productWord_mono prime cap).trans (by decide)
    have non : (productWord (primeWord i) density:ℝ)/unit ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      exact_mod_cast small
    unfold markedCellSlack
    linarith only [non]
  | completeModulus w => exact (d6_slack_cap cap outer').trans (by norm_num)
  | completePrime w => exact (d6_slack_cap prime outer).trans (by norm_num)
  | truncateModulus j w => exact d7_slack_cap (d7_length_cap least valid.1) le_rfl le_rfl outer
  | truncatePrime j lag w => exact d7_slack_cap (d7_length_cap least valid.2.1) (min_le_left ..) (min_le_left ..) outer'

theorem markedCellSlack_cap {power : ℤ→ℕ} (least : ∀ m, ¬ PowerWord m 32 (power m-1))
    {a i r density : ℕ} (lo : 48 ≤ i) (cap : density ≤ unit) {shape : Method} (valid : Valid a i r shape) :
    markedCellSlack power i r density shape ≤ 33 :=
  (markedCellSlack_tight least lo cap valid).trans (by norm_num)

#print axioms markedCellSlack_tight
#print axioms markedCellSlack_cap

end OppermannP2.BrunBudget
