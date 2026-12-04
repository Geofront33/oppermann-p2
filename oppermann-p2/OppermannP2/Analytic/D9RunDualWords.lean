import OppermannP2.Analytic.D9RunWordCheck
import OppermannP2.Analytic.D9DualComponentDecay

/-! Fast shares of the padded endpoint words already checked by a run receipt. -/

namespace OppermannP2.D9CoarseProfile

open Real BrunBudget
open private upperRoot_le value_le_value from OppermannP2.Analytic.D9RunWordCheck

def d6Diagonal (w : Powers) : ℕ := scaleWord w.diagonal 255 100

def d6Positive (w : Powers) (r : RootBounds) : ℕ :=
  productWord r.positive (scaleWord w.positive 66 10)

def d6Negative (w : Powers) (r : RootBounds) : ℕ :=
  productWord r.negative (scaleWord w.negative 2782 100)

def d7Positive (w : Powers) (r : RootBounds) : ℕ :=
  scaleWord (productWord r.positive w.positive) 972 100

def d7Negative (w : Powers) (r : RootBounds) : ℕ :=
  scaleWord (productWord r.negative w.negative) 2620 100

def d6FastWord (w : Powers) (r : RootBounds) : ℕ :=
  r.density*(d6Diagonal w+d6Negative w r)/(2*unit)

def d7FastWord (w : Powers) (r : RootBounds) : ℕ :=
  r.density*r.length*((d6Diagonal w)^2+(d7Negative w r)^2)/(2*unit^2*r.norm)

def Method.runFastWord (m : Method) (r : RootBounds) : ℕ :=
  match m with
  | .d6 _ w => d6FastWord w r
  | .ordinary _ w | .prime _ w _ => d7FastWord w r
  | _ => 0

private theorem nn (w : ℕ) : 0 ≤ value w := by unfold value; positivity

private theorem value_add (x y : ℕ) : value (x+y) = value x+value y := by simp [value,add_div]

private theorem root_of_square {w c : ℕ} (check : w*unit ≤ c^2) : sqrt (value w) ≤ value c :=
  (rootWord_sound w).trans (value_le_value (upperRoot_le check))

private theorem divided_word_bound (a b : ℕ) : value (a/b) ≤ (a:ℝ)/(b:ℝ)/unit := by
  rcases Nat.eq_zero_or_pos b with rfl | pos
  · simp [value]
  · unfold value
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (le_div_iff₀ (Nat.cast_pos.mpr pos)).2
    exact_mod_cast Nat.div_mul_le_self a b

noncomputable def d6Mass (w : Powers) (r : RootBounds) : ℝ :=
  value r.density*(value (d6Diagonal w)+value (d6Positive w r)+value (d6Negative w r))

noncomputable def d6Share (w : Powers) (r : RootBounds) : ℝ :=
  value r.density*((value (d6Diagonal w)+value (d6Negative w r))/2)

noncomputable def d7Mass (r : RootBounds) : ℝ :=
  value r.density*(value r.length*value r.norm)

noncomputable def d7Share (w : Powers) (r : RootBounds) : ℝ :=
  value r.density*(value r.length*
    ((value (d6Diagonal w)^2+value (d7Negative w r)^2)/(2*value r.norm)))

theorem d6FastWord_le_share (w : Powers) (r : RootBounds) : value (d6FastWord w r) ≤ d6Share w r := by
  unfold d6FastWord
  apply (divided_word_bound _ _).trans_eq
  unfold d6Share value
  push_cast
  ring

theorem d7FastWord_le_share (w : Powers) (r : RootBounds) : value (d7FastWord w r) ≤ d7Share w r := by
  by_cases hz : r.norm=0
  · simp [d7FastWord,d7Share,hz,value]
  · have h : (r.norm:ℝ) ≠ 0 := by exact_mod_cast hz
    unfold d7FastWord
    apply (divided_word_bound _ _).trans_eq
    unfold d7Share value
    push_cast
    field_simp [h]

theorem d6Mass_le_word {w : Powers} {r : RootBounds} {rho tau quote : ℕ}
    (check : d6WordCheck w rho tau quote r) : d6Mass w r ≤ value quote := by
  unfold d6Mass
  rw [←value_add,←value_add]
  exact (productWord_sound _ _).trans (value_le_value check.2.2.2)

theorem d7Mass_le_word {w : Powers} {r : RootBounds} {alpha beta rho tau quote : ℕ}
    (check : d7WordCheck w alpha beta rho tau quote r) : d7Mass r ≤ value quote := by
  unfold d7Mass
  exact ((mul_le_mul_of_nonneg_left (productWord_sound _ _) (nn _)).trans
    (productWord_sound _ _)).trans (value_le_value check.2.2.2.2.2)

theorem d6Share_le_mass (w : Powers) (r : RootBounds) : d6Share w r ≤ d6Mass w r := by
  unfold d6Share d6Mass
  apply mul_le_mul_of_nonneg_left _ (nn _)
  linarith only [nn (d6Diagonal w),nn (d6Positive w r),nn (d6Negative w r)]

private theorem d7NormBound {w : Powers} {r : RootBounds} {alpha beta rho tau quote : ℕ}
    (check : d7WordCheck w alpha beta rho tau quote r) :
    value (d6Diagonal w)^2+value (d7Positive w r)^2+value (d7Negative w r)^2 ≤ value r.norm^2 := by
  have h : ((d6Diagonal w:ℕ):ℝ)^2+((d7Positive w r:ℕ):ℝ)^2+
      ((d7Negative w r:ℕ):ℝ)^2 ≤ (r.norm:ℝ)^2 := by exact_mod_cast check.2.2.2.2.1
  unfold value
  simp only [div_pow,←add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem d7Share_le_mass {w : Powers} {r : RootBounds} {alpha beta rho tau quote : ℕ}
    (check : d7WordCheck w alpha beta rho tau quote r) : d7Share w r ≤ d7Mass r := by
  by_cases zero : r.norm=0
  · simp [d7Share,d7Mass,value,zero]
  have normPos : 0 < value r.norm := by unfold value; positivity
  unfold d7Share d7Mass
  apply mul_le_mul_of_nonneg_left _ (nn _)
  apply mul_le_mul_of_nonneg_left _ (nn _)
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [d7NormBound check,sq_nonneg (value (d7Positive w r)),sq_nonneg (value r.norm)]

/-- Transfer the two exact height factors through a certified run multiplier. -/
theorem quote_dual_run {s t mass share fast quote debit factor : ℝ}
    (slowNonnegative : 0 ≤ s) (ordered : t ≤ s) (factorOne : 1 ≤ factor)
    (fastNonnegative : 0 ≤ fast) (fastLower : fast ≤ share)
    (shareBound : share ≤ mass) (massUpper : mass ≤ quote) (debitBound : quote*factor ≤ debit) :
    fast ≤ debit ∧
      (s*(mass-share)+t*share)*factor ≤ s*(debit-fast)+t*fast := by
  have fn : 0 ≤ factor := zero_le_one.trans factorOne
  have total := (mul_le_mul_of_nonneg_right massUpper fn).trans debitBound
  have portion : fast ≤ share*factor := by
    calc
      fast ≤ share := fastLower
      _ = share*1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left factorOne (fastNonnegative.trans fastLower)
  refine ⟨portion.trans ((mul_le_mul_of_nonneg_right shareBound fn).trans total),?_⟩
  have bound := dual_decay_of_bounds slowNonnegative ordered total portion
  convert bound using 1 <;> ring

theorem Method.one_le_runFactor (method : Method) {last count : ℕ}
    (positive : 0<count) (fitted : method.shiftFits last count) : 1 ≤ method.runFactor last count := by
  have geometric : (1:ℝ) ≤ (1-(177/250:ℝ)^count)/(1-177/250) := by
    apply (le_div_iff₀ (by norm_num : 0<(1:ℝ)-177/250)).2
    have power : (177/250:ℝ)^count ≤ (177/250:ℝ)^1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) positive
    simpa using sub_le_sub_left power (1:ℝ)
  cases method with
  | early =>
    change (1:ℝ) ≤ (count:ℝ)
    exact_mod_cast positive
  | ordinary shift w =>
    change 1 ≤ (lengthFactor (last+1-count) shift/lengthFactor last shift)*_
    have ratio : 1 ≤ lengthFactor (last+1-count) shift/lengthFactor last shift := by
      have hlen : 0 < lengthFactor last shift := sqrt_pos.mpr (add_pos zero_lt_one (binaryPower_pos _))
      apply (le_div_iff₀ hlen).2
      simpa only [one_mul] using lengthFactor_le_run_start
        (by omega : shift+(last+1-count) ≤ shift+last)
    exact one_le_mul_of_one_le_of_one_le ratio geometric
  | direct | d6 | prime => exact geometric

private theorem d6Parts {p t a : ℕ} {rho tau quote : ℕ} {w : Powers} {r : RootBounds}
    (powers : ValidPowers p t p a w) (check : d6WordCheck w rho tau quote r) :
    sqrt (value rho*value tau) ≤ value r.density ∧
      2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) ≤ value (d6Diagonal w) ∧
      6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a:ℝ)/32) ≤ value (d6Positive w r) ∧
      27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤ value (d6Negative w r) := by
  obtain ⟨outer,positive,negative,_⟩ := check
  have hr := root_of_square positive
  have hq : (value rho)^(1/4:ℝ) ≤ value r.negative := by
    rw [show (value rho)^(1/4:ℝ)=sqrt (sqrt (value rho)) by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul (nn _)]; norm_num]
    exact (sqrt_le_sqrt hr).trans (root_of_square negative)
  have hd := (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) powers.1) (by norm_num : (0:ℝ) ≤ 2.55)).trans
    (show (2.55:ℝ)*value w.diagonal ≤ value (d6Diagonal w) from by
      rw [show (2.55:ℝ)=255/100 by norm_num]; exact scaleWord_sound _ _ _ (by decide))
  have hp := (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) powers.2.1) (by norm_num : (0:ℝ) ≤ 6.60)).trans
    (show (6.60:ℝ)*value w.positive ≤ value (scaleWord w.positive 66 10) from by
      rw [show (6.60:ℝ)=66/10 by norm_num]; exact scaleWord_sound _ _ _ (by decide))
  have hneg := (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) powers.2.2.1) (by norm_num : (0:ℝ) ≤ 27.82)).trans
    (show (27.82:ℝ)*value w.negative ≤ value (scaleWord w.negative 2782 100) from by
      rw [show (27.82:ℝ)=2782/100 by norm_num]; exact scaleWord_sound _ _ _ (by decide))
  refine ⟨(sqrt_le_sqrt (productWord_sound rho tau)).trans (root_of_square outer),hd,?_,?_⟩
  · rw [mul_assoc,mul_left_comm (6.60:ℝ)]
    exact (mul_le_mul hr hp (by unfold binaryPower; positivity) (nn _)).trans (productWord_sound _ _)
  · rw [mul_assoc,mul_left_comm (27.82:ℝ)]
    exact (mul_le_mul hq hneg (by unfold binaryPower; positivity) (nn _)).trans (productWord_sound _ _)

theorem d6Price_le_dual {p t L H rho tau quote : ℕ} {w : Powers} {r : RootBounds}
    (height : L ≤ H) (powers : ValidPowers p t p (4*L) w)
    (check : d6WordCheck w rho tau quote r) :
    let s := binaryPower (-3*(H-L:ℕ)/8)
    let f := binaryPower (-5*(H-L:ℕ)/8)
    BrunD6Budget.price p t (4*H) (value rho) (value tau) ≤ 
      s*(d6Mass w r-d6Share w r)+f*d6Share w r := by
  dsimp only
  let d : ℝ := (H-L:ℕ)
  let s := binaryPower (-3*d/8)
  let m := binaryPower (-d/2)
  let f := binaryPower (-5*d/8)
  have hd : (4*H:ℕ) - (4*L:ℕ) = 4*(H-L) := (Nat.mul_sub _ _ _).symm
  have difference : ((4*H:ℕ):ℝ)-((4*L:ℕ):ℝ)=4*d := by
    rw [←Nat.cast_sub (Nat.mul_le_mul_left _ height),hd]
    simp [d]
  obtain ⟨g0,g1,g2⟩ := component_powers_height p t p (4*L) (4*H)
  rw [difference,show -(4*d)/8 = -d/2 by ring] at g0
  rw [difference,show -3*(4*d)/32 = -3*d/8 by ring] at g1
  rw [difference,show -5*(4*d)/32 = -5*d/8 by ring] at g2
  obtain ⟨outer,x,y,z⟩ := d6Parts powers check
  have mn : 0 ≤ m := (binaryPower_pos _).le
  have sn : 0 ≤ s := (binaryPower_pos _).le
  have fn : 0 ≤ f := (binaryPower_pos _).le
  obtain ⟨_,mean⟩ := height_component_factors (show 0 ≤ d by positivity)
  have term (k u v R : ℝ) (w : ℕ) (hr : 0 ≤ R) (e : u=R*v) (bound : k*v ≤ value w) :
      k*u ≤ R*value w := by
    rw [e,show k*(R*v)=R*(k*v) by ring]
    exact mul_le_mul_of_nonneg_left bound hr
  have x' := term _ _ _ m _ mn g0 x
  have y' := term _ _ _ s _ sn g1 y
  have z' : 27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p (4*H):ℝ)/32) ≤ 
      m*value (d6Negative w r) := by
    have hz := term _ _ _ f _ fn g2 z
    have mid : f ≤ m := by
      unfold f m binaryPower
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [show (0:ℝ) ≤ d by positivity])
    exact hz.trans (mul_le_mul_of_nonneg_right mid (nn _))
  have tri := add_le_add (add_le_add x' y') z'
  have nonnegative : 0 ≤ 2.55*binaryPower ((diagonalNumerator p t p (4*H):ℝ)/8)+
      6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p (4*H):ℝ)/32)+
      27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p (4*H):ℝ)/32) := by
    unfold binaryPower value
    positivity
  have split := linear_components_decay (y:=value (d6Positive w r)) sn mn fn mean (add_nonneg (nn (d6Diagonal w)) (nn (d6Negative w r)))
  unfold BrunD6Budget.price
  calc
    _ ≤ value r.density*(m*value (d6Diagonal w)+s*value (d6Positive w r)+m*value (d6Negative w r)) :=
      mul_le_mul outer tri nonnegative (nn _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left split (nn _)).trans_eq (by
      change _ = s*(d6Mass w r-d6Share w r)+f*d6Share w r
      unfold d6Mass d6Share
      ring)


private theorem d7Parts {p t j a : ℕ} {alpha beta rho tau quote : ℕ} {w : Powers} {r : RootBounds}
    {α β : ℝ} (ha : α ≤ value alpha) (hb : β ≤ value beta)
    (powers : ValidPowers p t j a w) (check : d7WordCheck w alpha beta rho tau quote r) :
    sqrt (value rho*value tau) ≤ value r.density ∧ lengthFactor p j ≤ value r.length ∧
      diagonalPart p t j a ≤ value (d6Diagonal w) ∧
      positivePart p t j a α ≤ value (d7Positive w r) ∧
      negativePart p t j a β ≤ value (d7Negative w r) := by
  obtain ⟨outer,positive,negative,length,_,_⟩ := check
  have hlen := powerWord_sound (by decide) powers.2.2.2
  push_cast at hlen
  rw [div_one] at hlen
  have hlen' : lengthFactor p j ≤ value r.length := by
    apply (sqrt_le_sqrt (add_le_add (le_rfl : (1:ℝ) ≤ 1) hlen)).trans
    rw [show 1+value w.lengthRatio=value (unit+w.lengthRatio) by
      rw [value_add]; norm_num [value,unit]]
    exact root_of_square length
  have x := (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) powers.1) (by norm_num : (0:ℝ) ≤ 2.55)).trans
    (show (2.55:ℝ)*value w.diagonal ≤ value (d6Diagonal w) from by
      rw [show (2.55:ℝ)=255/100 by norm_num]; exact scaleWord_sound _ _ _ (by decide))
  have y := (mul_le_mul (sqrt_le_sqrt ha |>.trans (root_of_square positive))
    (powerWord_sound (by decide) powers.2.1) (by unfold binaryPower; positivity) (nn _)).trans
    (productWord_sound _ _)
  have z := (mul_le_mul (sqrt_le_sqrt hb |>.trans (root_of_square negative))
    (powerWord_sound (by decide) powers.2.2.1) (by unfold binaryPower; positivity) (nn _)).trans
    (productWord_sound _ _)
  refine ⟨(sqrt_le_sqrt (productWord_sound rho tau)).trans (root_of_square outer),hlen',x,?_,?_⟩
  · unfold positivePart
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 9.72)).trans
    rw [show (9.72:ℝ)=972/100 by norm_num]
    exact scaleWord_sound _ _ _ (by decide)
  · unfold negativePart
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ) ≤ 26.20)).trans
    rw [show (26.20:ℝ)=2620/100 by norm_num]
    exact scaleWord_sound _ _ _ (by decide)

theorem d7Price_le_dual {p t j L H alpha beta rho tau quote : ℕ} {w : Powers} {r : RootBounds}
    {α β : ℝ} (height : L ≤ H) (ha : α ≤ value alpha) (hb : β ≤ value beta)
    (powers : ValidPowers p t j (4*L) w) (check : d7WordCheck w alpha beta rho tau quote r) :
    let s := binaryPower (-3*(H-L:ℕ)/8)
    let f := binaryPower (-5*(H-L:ℕ)/8)
    sqrt (value rho*value tau)*lengthFactor p j *
      sqrt (diagonalPart p t j (4*H)^2+positivePart p t j (4*H) α^2+negativePart p t j (4*H) β^2) ≤ 
        s*(d7Mass r-d7Share w r)+f*d7Share w r := by
  dsimp only
  let d : ℝ := (H-L:ℕ)
  let s := binaryPower (-3*d/8)
  let m := binaryPower (-d/2)
  let f := binaryPower (-5*d/8)
  have difference : ((4*H:ℕ):ℝ)-((4*L:ℕ):ℝ)=4*d := by
    rw [←Nat.cast_sub (Nat.mul_le_mul_left _ height),←Nat.mul_sub]
    simp [d]
  obtain ⟨g0,g1,g2⟩ := component_powers_height p t j (4*L) (4*H)
  rw [difference,show -(4*d)/8 = -d/2 by ring] at g0
  rw [difference,show -3*(4*d)/32 = -3*d/8 by ring] at g1
  rw [difference,show -5*(4*d)/32 = -5*d/8 by ring] at g2
  obtain ⟨outer,length,x,y,z⟩ := d7Parts ha hb powers check
  have mn : 0 ≤ m := (binaryPower_pos _).le
  have sp : 0 < s := binaryPower_pos _
  have fn : 0 ≤ f := (binaryPower_pos _).le
  have mid : f ≤ m := by
    unfold f m binaryPower
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [show (0:ℝ) ≤ d by positivity])
  obtain ⟨_,mean⟩ := height_component_factors (show 0 ≤ d by positivity)
  have x' : diagonalPart p t j (4*H) ≤ m*value (d6Diagonal w) := by
    unfold diagonalPart at x ⊢
    rw [g0,mul_left_comm]
    exact mul_le_mul_of_nonneg_left x mn
  have y' : positivePart p t j (4*H) α ≤ s*value (d7Positive w r) := by
    unfold positivePart at y ⊢
    rw [g1]
    convert mul_le_mul_of_nonneg_left y sp.le using 1 <;> ring
  have z' : negativePart p t j (4*H) β ≤ m*value (d7Negative w r) := by
    unfold negativePart at z ⊢
    rw [g2]
    convert (mul_le_mul_of_nonneg_left z fn).trans (mul_le_mul_of_nonneg_right mid (nn _)) using 1 <;> ring
  have ax : 0 ≤ diagonalPart p t j (4*H) := by unfold diagonalPart binaryPower; positivity
  have ay : 0 ≤ positivePart p t j (4*H) α := by unfold positivePart binaryPower; positivity
  have az : 0 ≤ negativePart p t j (4*H) β := by unfold negativePart binaryPower; positivity
  have normBound := d7NormBound check
  have checkedPos : 0 < value r.norm := by
    have xPos : 0 < value (d6Diagonal w) :=
      (show 0 < diagonalPart p t j (4*L) by unfold diagonalPart binaryPower; positivity).trans_le x
    by_contra! h
    have eq : value r.norm=0 := le_antisymm h (nn _)
    rw [eq] at normBound
    nlinarith only [normBound,sq_nonneg (value (d7Positive w r)),sq_nonneg (value (d7Negative w r)),
      mul_pos xPos xPos]
  have square := sqrt_le_sqrt (add_le_add (add_le_add (pow_le_pow_left₀ ax x' 2)
    (pow_le_pow_left₀ ay y' 2)) (pow_le_pow_left₀ az z' 2))
  have normFee := square.trans (quadratic_components_decay sp checkedPos mean normBound)
  have factor := mul_le_mul outer length (sqrt_nonneg _) (nn r.density)
  calc
    _ ≤ (value r.density*value r.length) *
        sqrt (diagonalPart p t j (4*H)^2+positivePart p t j (4*H) α^2+negativePart p t j (4*H) β^2) :=
      mul_le_mul_of_nonneg_right factor (sqrt_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left normFee (mul_nonneg (nn _) (nn _))).trans_eq (by
      change _ = s*(d7Mass r-d7Share w r)+f*d7Share w r
      unfold d7Mass d7Share
      ring)

#print axioms d6Price_le_dual
#print axioms d7Price_le_dual

end OppermannP2.D9CoarseProfile
