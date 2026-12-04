import OppermannP2.Analytic.D9RunDualWords

/-! Transport the same padded D6 and D7 prices at the actual quarter score. -/

namespace OppermannP2.D9CoarseProfile

open Real BrunBudget BrunFourier
open Finset
open private power_le_scaled from OppermannP2.Analytic.BrunHeightDecay
open private nn d6Parts d7Parts d7NormBound from OppermannP2.Analytic.D9RunDualWords

noncomputable def quarterSlow (L a : ℕ) : ℝ := binaryPower (-3*(((a-4*L:ℕ):ℝ)/4)/8)
noncomputable def quarterFast (L a : ℕ) : ℝ := binaryPower (-5*(((a-4*L:ℕ):ℝ)/4)/8)

theorem quarterSlow_eq {L a : ℕ} (ordered : 4*L ≤ a) :
    quarterSlow L a = heightDecay (4*L) a := by
  unfold quarterSlow heightDecay
  rw [Nat.cast_sub ordered]
  congr 1
  ring

theorem d6Price_le_dual_quarter {p t L a rho tau quote : ℕ} {w : Powers} {r : RootBounds}
    (height : 4*L ≤ a) (powers : ValidPowers p t p (4*L) w)
    (check : d6WordCheck w rho tau quote r) :
    let s := quarterSlow L a
    let f := quarterFast L a
    BrunD6Budget.price p t a (value rho) (value tau) ≤ 
      s*(d6Mass w r-d6Share w r)+f*d6Share w r := by
  dsimp only
  let d : ℝ := ((a-4*L:ℕ):ℝ)/4
  let s := binaryPower (-3*d/8)
  let m := binaryPower (-d/2)
  let f := binaryPower (-5*d/8)
  have difference : (a:ℝ)-((4*L:ℕ):ℝ)=4*d := by
    rw [←Nat.cast_sub height]
    dsimp [d]
    ring
  obtain ⟨g0,g1,g2⟩ := component_powers_height p t p (4*L) a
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
  have z' : 27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤ 
      m*value (d6Negative w r) := by
    have hz := term _ _ _ f _ fn g2 z
    have mid : f ≤ m := by
      unfold f m binaryPower
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [show (0:ℝ) ≤ d by positivity])
    exact hz.trans (mul_le_mul_of_nonneg_right mid (nn _))
  have tri := add_le_add (add_le_add x' y') z'
  have nonnegative : 0 ≤ 2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8)+
      6.60*sqrt (value rho)*binaryPower ((positiveNumerator p t p a:ℝ)/32)+
      27.82*(value rho)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32) := by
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


theorem d7Price_le_dual_quarter {p t j L a alpha beta rho tau quote : ℕ} {w : Powers} {r : RootBounds}
    {α β : ℝ} (height : 4*L ≤ a) (ha : α ≤ value alpha) (hb : β ≤ value beta)
    (powers : ValidPowers p t j (4*L) w) (check : d7WordCheck w alpha beta rho tau quote r) :
    let s := quarterSlow L a
    let f := quarterFast L a
    sqrt (value rho*value tau)*lengthFactor p j *
      sqrt (diagonalPart p t j a^2+positivePart p t j a α^2+negativePart p t j a β^2) ≤ 
        s*(d7Mass r-d7Share w r)+f*d7Share w r := by
  dsimp only
  let d : ℝ := ((a-4*L:ℕ):ℝ)/4
  let s := binaryPower (-3*d/8)
  let m := binaryPower (-d/2)
  let f := binaryPower (-5*d/8)
  have difference : (a:ℝ)-((4*L:ℕ):ℝ)=4*d := by
    rw [←Nat.cast_sub height]
    dsimp [d]
    ring
  obtain ⟨g0,g1,g2⟩ := component_powers_height p t j (4*L) a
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
  have x' : diagonalPart p t j a ≤ m*value (d6Diagonal w) := by
    unfold diagonalPart at x ⊢
    rw [g0,mul_left_comm]
    exact mul_le_mul_of_nonneg_left x mn
  have y' : positivePart p t j a α ≤ s*value (d7Positive w r) := by
    unfold positivePart at y ⊢
    rw [g1]
    convert mul_le_mul_of_nonneg_left y sp.le using 1 <;> ring
  have z' : negativePart p t j a β ≤ m*value (d7Negative w r) := by
    unfold negativePart at z ⊢
    rw [g2]
    convert (mul_le_mul_of_nonneg_left z fn).trans (mul_le_mul_of_nonneg_right mid (nn _)) using 1 <;> ring
  have ax : 0 ≤ diagonalPart p t j a := by unfold diagonalPart binaryPower; positivity
  have ay : 0 ≤ positivePart p t j a α := by unfold positivePart binaryPower; positivity
  have az : 0 ≤ negativePart p t j a β := by unfold negativePart binaryPower; positivity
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
        sqrt (diagonalPart p t j a^2+positivePart p t j a α^2+negativePart p t j a β^2) :=
      mul_le_mul_of_nonneg_right factor (sqrt_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left normFee (mul_nonneg (nn _) (nn _))).trans_eq (by
      change _ = s*(d7Mass r-d7Share w r)+f*d7Share w r
      unfold d7Mass d7Share
      ring)

theorem early_modulus_cell_quarter {n A r i H₀ a : ℕ} (hn : 1999 ≤ n) (hh : 4*H₀ ≤ a)
    (exponents : 43+2*(r+i)+2 ≤ H₀) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^r) (2*2^r)) (bbox : B ⊆ Ico (2^i) (2*2^i))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1) :
    |halfTentRectangle n A M B w c|/Real.sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay (4*H₀) a*value 1 := by
  let X := (n:ℝ)^2+2*n
  let S := Real.sqrt X
  let R : ℝ := halfRadius n
  let prod := (((2^r:ℕ):ℝ)*((2^i:ℕ):ℝ))^2
  have Xp : 0<X := by
    dsimp [X]
    have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    positivity
  have Sp : 0<S := Real.sqrt_pos.mpr Xp
  have hrS : S ≤ 4*R := by
    have hs : S ≤ (n:ℝ)+1 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      dsimp [X]
      nlinarith
    have h : n+1 ≤ 4*halfRadius n := by unfold halfRadius; omega
    have hR : ((n+1:ℕ):ℝ) ≤ ((4*halfRadius n:ℕ):ℝ) := Nat.cast_le.mpr h
    push_cast at hR
    exact hs.trans hR
  have low : binaryPower ((a:ℝ)/4) ≤ X := by
    have given : (2:ℝ)^a ≤ X^4 := by unfold X; exact_mod_cast score
    have powered := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (2:ℝ)^a) given (by norm_num : (0:ℝ) ≤ 1/4)
    rw [←Real.rpow_natCast (2:ℝ) a,←Real.rpow_natCast X 4,
      ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_mul Xp.le] at powered
    norm_num [binaryPower,div_eq_mul_inv] at powered ⊢
    exact powered
  have raw := BrunLedger.halfTent_D5_quadratic (A:=A) (show 2≤n by omega) (by positivity : 0<(2:ℕ)^r)
    (by positivity : 0<(2:ℕ)^i) M B w c mbox bbox mw bc
  change |halfTentRectangle n A M B w c| ≤ prod/R at raw
  have estimate : |halfTentRectangle n A M B w c|/S ≤ 4*prod/X := by
    refine (div_le_div_of_nonneg_right raw Sp.le).trans ?_
    rw [div_div]
    have den : X/4 ≤ R*S := by
      have sq : S^2 = X := Real.sq_sqrt Xp.le
      nlinarith only [mul_le_mul_of_nonneg_right hrS Sp.le,sq]
    have h := div_le_div_of_nonneg_left (show 0≤prod by unfold prod; positivity)
      (show 0<X/4 by positivity) den
    exact h.trans_eq (by rw [div_div_eq_mul_div]; ring)
  have conv (k : ℕ) : ((2^k:ℕ):ℝ) = (2:ℝ)^k := by push_cast; rfl
  have eq : 4*prod / binaryPower ((a:ℝ)/4) = binaryPower (2+2*((r:ℝ)+i)-(a:ℝ)/4) := by
    unfold prod binaryPower
    rw [conv,conv,←pow_add,←pow_mul,show (4:ℝ)=2^(2:ℕ) by norm_num,←pow_add]
    rw [← Real.rpow_natCast,
      ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    congr 1
    push_cast
    ring
  have bend : binaryPower (2+2*((r:ℝ)+i)-(a:ℝ)/4) ≤ heightDecay (4*H₀) a*binaryPower (-43) := by
    unfold heightDecay
    apply power_le_scaled
    have h₁ : ((4*H₀:ℕ):ℝ) ≤ a := Nat.cast_le.mpr hh
    have h₂ : (43:ℝ)+2*(r+i)+2 ≤ H₀ := by exact_mod_cast exponents
    push_cast at h₁ ⊢
    linarith only [h₁,h₂]
  have unit_eq : binaryPower (-43) = value 1 := by
    rw [show (-43:ℝ)=-(43:ℕ) by norm_num,binaryPower,
      Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    norm_num [value,unit]
  change _ / S ≤ _
  calc
    _ ≤ 4*prod/X := estimate
    _ ≤ 4*prod/binaryPower ((a:ℝ)/4) := div_le_div_of_nonneg_left (by unfold prod; positivity) (binaryPower_pos _) low
    _ = _ := eq
    _ ≤ _ := by rwa [←unit_eq]

#print axioms early_modulus_cell_quarter
#print axioms d6Price_le_dual_quarter
#print axioms d7Price_le_dual_quarter

end OppermannP2.D9CoarseProfile
