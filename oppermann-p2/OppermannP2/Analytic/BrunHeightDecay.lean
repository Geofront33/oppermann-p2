import OppermannP2.Analytic.BrunLedger
import OppermannP2.Analytic.BrunD6Budget

/-! Bring a rectangle bound at a lower quarter score forward to a higher score. -/

namespace OppermannP2.BrunBudget

open Finset

noncomputable section

/-- The slowest of the three D6 and D7 powers as the quarter score rises. -/
def heightDecay (a₀ a : ℕ) : ℝ := binaryPower (-3*((a:ℝ)-a₀)/32)

theorem heightDecay_pos (a₀ a : ℕ) : 0 < heightDecay a₀ a := binaryPower_pos _

private theorem power_le_scaled {x y z : ℝ} (h : x ≤ y+z) :
    binaryPower x ≤ binaryPower y*binaryPower z := by
  unfold binaryPower
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem height_powers {p t b a₀ a : ℕ} (ha : a₀ ≤ a) :
    binaryPower ((diagonalNumerator p t b a:ℝ)/8) ≤
      heightDecay a₀ a*binaryPower ((diagonalNumerator p t b a₀:ℝ)/8) ∧
    binaryPower ((positiveNumerator p t b a:ℝ)/32) ≤
      heightDecay a₀ a*binaryPower ((positiveNumerator p t b a₀:ℝ)/32) ∧
    binaryPower ((negativeNumerator p t b a:ℝ)/32) ≤
      heightDecay a₀ a*binaryPower ((negativeNumerator p t b a₀:ℝ)/32) := by
  have h : (a₀:ℝ) ≤ a := Nat.cast_le.mpr ha
  unfold heightDecay
  refine ⟨power_le_scaled ?_,power_le_scaled ?_,power_le_scaled ?_⟩
  all_goals
    simp only [diagonalNumerator,positiveNumerator,negativeNumerator]
    push_cast
    linarith only [h]

/-- Check an outward fixed-point word for the height factor by integer powers. -/
theorem heightDecay_word {a₀ a w : ℕ} (check : PowerWord (-3*((a:ℤ)-a₀)) 32 w) :
    heightDecay a₀ a ≤ value w := by
  have h := powerWord_sound (by decide) check
  push_cast at h
  exact h

/-- Push a height factor and an endpoint word through one directed multiplication. -/
theorem heightDecay_mul_word {a₀ a w W : ℕ} {x : ℝ} (endpoint : x ≤ value W)
    (check : PowerWord (-3*((a:ℤ)-a₀)) 32 w) :
    heightDecay a₀ a*x ≤ value (productWord w W) := by
  have hW : 0 ≤ value W := by unfold value; positivity
  exact ((mul_le_mul_of_nonneg_left endpoint (heightDecay_pos a₀ a).le).trans
    (mul_le_mul_of_nonneg_right (heightDecay_word check) hW)).trans (productWord_sound w W)

private theorem sqrt_three_decay {g x y z X Y Z : ℝ} (hg : 0 ≤ g)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (dx : x ≤ g*X) (dy : y ≤ g*Y) (dz : z ≤ g*Z) :
    Real.sqrt (x^2+y^2+z^2) ≤ g*Real.sqrt (X^2+Y^2+Z^2) := by
  have hs := Real.sqrt_le_sqrt (add_le_add (add_le_add
    (pow_le_pow_left₀ hx dx 2) (pow_le_pow_left₀ hy dy 2)) (pow_le_pow_left₀ hz dz 2))
  simpa only [mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg g),Real.sqrt_sq hg] using hs

end
end OppermannP2.BrunBudget

namespace OppermannP2.BrunLedger

open Finset BrunBudget

noncomputable section

/-- D7 with either differencing axis and one common height loss. -/
theorem price_height_decay (onPrime : Bool) {i r b a₀ a : ℕ} (ha : a₀ ≤ a) (α β : ℝ) :
    price onPrime i r b a α β ≤ heightDecay a₀ a*price onPrime i r b a₀ α β := by
  let p := if onPrime then i else r
  let t := if onPrime then r else i
  let g := heightDecay a₀ a
  obtain ⟨d0,d1,d2⟩ := height_powers (p:=p) (t:=t) (b:=b) ha
  have c0 : diagonalPart p t b a ≤ g*diagonalPart p t b a₀ := by
    unfold diagonalPart
    exact (mul_le_mul_of_nonneg_left d0 (by norm_num)).trans_eq (by ring)
  have c1 : positivePart p t b a α ≤ g*positivePart p t b a₀ α := by
    unfold positivePart
    exact (mul_le_mul_of_nonneg_left d1 (by positivity)).trans_eq (by ring)
  have c2 : negativePart p t b a β ≤ g*negativePart p t b a₀ β := by
    unfold negativePart
    exact (mul_le_mul_of_nonneg_left d2 (by positivity)).trans_eq (by ring)
  have d0n : 0 ≤ diagonalPart p t b a := by unfold diagonalPart binaryPower; positivity
  have d1n : 0 ≤ positivePart p t b a α := by unfold positivePart binaryPower; positivity
  have d2n : 0 ≤ negativePart p t b a β := by unfold negativePart binaryPower; positivity
  have core := sqrt_three_decay (heightDecay_pos a₀ a).le d0n d1n d2n c0 c1 c2
  have length : 0 ≤ lengthFactor p b := Real.sqrt_nonneg _
  unfold price
  exact (mul_le_mul_of_nonneg_left core length).trans_eq (by ring)

/-- The high-modulus contribution with an endpoint bound at a lower score. -/
theorem later_moduli_sum_height {onPrime : Bool} {i first last b a₀ a : ℕ} (hl : first ≤ last)
    (ha : a₀ ≤ a) (shift : onPrime = false → b ≤ first) {α β D W : ℝ} (hD : 0 ≤ D)
    (f : ℕ → ℝ) (cell : ∀ r ∈ Icc first last, f r ≤ D*price onPrime i r b a α β)
    (endpoint : D*price onPrime i last b a₀ α β ≤ W) (hW : 0 ≤ W) :
    ∑ r ∈ Icc first last, f r ≤ (if onPrime then (4:ℝ) else 6)* (heightDecay a₀ a*W) := by
  have gp := (heightDecay_pos a₀ a).le
  have hi : D*price onPrime i last b a α β ≤ heightDecay a₀ a*W := calc
    _ ≤ D*(heightDecay a₀ a*price onPrime i last b a₀ α β) :=
      mul_le_mul_of_nonneg_left (price_height_decay onPrime ha α β) hD
    _ = heightDecay a₀ a*(D*price onPrime i last b a₀ α β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left endpoint gp
  exact later_moduli_sum hl shift hD f cell hi (mul_nonneg gp hW)

/-- A height certificate may be combined with the archived rounded endpoint before summing. -/
theorem later_moduli_sum_height_word {onPrime : Bool} {i first last b a₀ a w W : ℕ}
    (hl : first ≤ last) (ha : a₀ ≤ a) (shift : onPrime = false → b ≤ first) {α β D : ℝ}
    (hD : 0 ≤ D) (f : ℕ → ℝ)
    (cell : ∀ r ∈ Icc first last, f r ≤ D*price onPrime i r b a α β)
    (endpoint : D*price onPrime i last b a₀ α β ≤ value W)
    (check : PowerWord (-3*((a:ℤ)-a₀)) 32 w) :
    ∑ r ∈ Icc first last, f r ≤ (if onPrime then (4:ℝ) else 6)*value (productWord w W) := by
  apply (later_moduli_sum_height hl ha shift hD f cell endpoint (by unfold value; positivity)).trans
  exact mul_le_mul_of_nonneg_left (heightDecay_mul_word le_rfl check) (by split <;> norm_num)

/-- A checked D7 endpoint word also encloses the unrounded price. -/
theorem price_endpoint_word (onPrime : Bool) {i r b a ρw τw αw βw : ℕ}
    {α β : ℝ} {powers : Powers}
    (checked : ValidPowers (if onPrime then i else r) (if onPrime then r else i) b a powers)
    (ap : α ≤ value αw) (bp : β ≤ value βw) :
    Real.sqrt (value ρw*value τw)*price onPrime i r b a α β ≤
      value (markedRectangleWord powers αw βw ρw τw) := by
  have hp : price onPrime i r b a α β ≤ value (rectangleWord powers αw βw) :=
    rectangleWord_sound checked ap bp
  have nn (w : ℕ) : 0 ≤ value w := by unfold value; positivity
  have outer := (Real.sqrt_le_sqrt (productWord_sound ρw τw)).trans
    (rootWord_sound (productWord ρw τw))
  exact (mul_le_mul outer hp (show 0 ≤ price onPrime i r b a α β from
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (nn _)).trans (productWord_sound _ _)

/-- A D5 low-modulus bit retains the same height decay as the harder rectangles. -/
theorem early_modulus_cell_height {n A r i H₀ H : ℕ} (hn : 1999 ≤ n) (hh : H₀ ≤ H)
    (exponents : 43+2*(r+i)+2 ≤ H₀) (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^r) (2*2^r)) (bbox : B ⊆ Ico (2^i) (2*2^i))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1) :
    |halfTentRectangle n A M B w c|/Real.sqrt ((n:ℝ)^2+2*n) ≤
      heightDecay (4*H₀) (4*H)*value 1 := by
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
  have hn' : (2:ℕ)^H ≤ n^2+2*n := by
    by_contra! h
    have q := pow_lt_pow_left₀ h (Nat.zero_le _) (by decide : (4:ℕ)≠0)
    rw [← pow_mul,Nat.mul_comm H 4] at q
    exact (not_le_of_gt q) score
  have low : (2:ℝ)^H ≤ X := by unfold X; exact_mod_cast hn'
  have raw := halfTent_D5_quadratic (A:=A) (show 2≤n by omega) (by positivity : 0<(2:ℕ)^r)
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
  have eq : 4*prod / (2:ℝ)^H = binaryPower (2+2*((r:ℝ)+i)-H) := by
    unfold prod binaryPower
    rw [conv,conv,←pow_add,←pow_mul,show (4:ℝ)=2^(2:ℕ) by norm_num,←pow_add]
    rw [← Real.rpow_natCast (2:ℝ) H,← Real.rpow_natCast,
      ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
    congr 1
    push_cast
    ring
  have bend : binaryPower (2+2*((r:ℝ)+i)-H) ≤ heightDecay (4*H₀) (4*H)*binaryPower (-43) := by
    unfold heightDecay
    apply power_le_scaled
    have h₁ : (H₀:ℝ) ≤ H := Nat.cast_le.mpr hh
    have h₂ : (43:ℝ)+2*(r+i)+2 ≤ H₀ := by exact_mod_cast exponents
    push_cast
    linarith only [h₁,h₂]
  have unit_eq : binaryPower (-43) = value 1 := by
    rw [show (-43:ℝ)=-(43:ℕ) by norm_num,binaryPower,
      Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    norm_num [value,unit]
  change _ / S ≤ _
  calc
    _ ≤ 4*prod/X := estimate
    _ ≤ 4*prod/(2:ℝ)^H := div_le_div_of_nonneg_left (by unfold prod; positivity) (by positivity) low
    _ = _ := eq
    _ ≤ _ := by rwa [←unit_eq]

#print axioms price_height_decay
#print axioms later_moduli_sum_height_word

end
end OppermannP2.BrunLedger

namespace OppermannP2.BrunD6Budget

open Finset BrunBudget

noncomputable section

/-- The right-hand side of the normalized D6 rectangle bound. -/
def price (p t a : ℕ) (ρ τ : ℝ) : ℝ :=
  Real.sqrt (ρ*τ)*(
    2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) +
    6.60*Real.sqrt ρ*binaryPower ((positiveNumerator p t p a:ℝ)/32) +
    27.82*ρ^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32))

private theorem price_change {p t P T a a₀ : ℕ} {ρ τ g : ℝ} (hρ : 0 ≤ ρ)
    (d : binaryPower ((diagonalNumerator p t p a:ℝ)/8) ≤
      g*binaryPower ((diagonalNumerator P T P a₀:ℝ)/8))
    (q : binaryPower ((positiveNumerator p t p a:ℝ)/32) ≤
      g*binaryPower ((positiveNumerator P T P a₀:ℝ)/32))
    (u : binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤
      g*binaryPower ((negativeNumerator P T P a₀:ℝ)/32)) :
    price p t a ρ τ ≤ g*price P T a₀ ρ τ := by
  have scale (c : ℝ) (hc : 0 ≤ c) {x y : ℝ} (h : x ≤ g*y) : c*x ≤ g*(c*y) :=
    (mul_le_mul_of_nonneg_left h hc).trans_eq (by ring)
  have hd := scale 2.55 (by norm_num) d
  have hq := scale (6.60*Real.sqrt ρ) (by positivity) q
  have hu := scale (27.82*ρ^(1/4:ℝ)) (by positivity) u
  have bound := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hd hq) hu) (Real.sqrt_nonneg (ρ*τ))
  unfold price
  convert bound using 1
  ring

theorem price_height_decay {p t a₀ a : ℕ} (ha : a₀ ≤ a) {ρ τ : ℝ} (hρ : 0 ≤ ρ) :
    price p t a ρ τ ≤ heightDecay a₀ a*price p t a₀ ρ τ := by
  obtain ⟨d,q,u⟩ := height_powers (p:=p) (t:=t) (b:=p) ha
  exact price_change hρ d q u

/-- The same D6 formula with the marked and modulus axes chosen by the archive. -/
def axisPrice (onPrime : Bool) (i r a : ℕ) (ρ τ : ℝ) : ℝ :=
  price (if onPrime then i else r) (if onPrime then r else i) a ρ τ

theorem axisPrice_height_decay (onPrime : Bool) {i r a₀ a : ℕ} (ha : a₀ ≤ a)
    {ρ τ : ℝ} (hρ : 0 ≤ ρ) :
    axisPrice onPrime i r a ρ τ ≤ heightDecay a₀ a*axisPrice onPrime i r a₀ ρ τ :=
  price_height_decay ha hρ

theorem axisPrice_modulus_decay (onPrime : Bool) {i r last a : ℕ} (hr : r ≤ last)
    {ρ τ : ℝ} (hρ : 0 ≤ ρ) :
    axisPrice onPrime i r a ρ τ ≤ binaryPower (((r:ℝ)-last)/2)*axisPrice onPrime i last a ρ τ := by
  have hre : (r:ℝ) ≤ last := Nat.cast_le.mpr hr
  unfold axisPrice
  apply price_change hρ <;> apply power_le_scaled <;> cases onPrime <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,diagonalNumerator,positiveNumerator,
      negativeNumerator] <;> push_cast <;> linarith only [hre]

/-- Sum the D6 high-modulus cells using one independently certified endpoint word. -/
theorem later_moduli_sum_height_word {onPrime : Bool} {i first last a₀ a w W : ℕ}
    (hl : first ≤ last) (ha : a₀ ≤ a) {ρ τ : ℝ} (hρ : 0 ≤ ρ)
    (f : ℕ → ℝ) (cell : ∀ r ∈ Icc first last, f r ≤ axisPrice onPrime i r a ρ τ)
    (endpoint : axisPrice onPrime i last a₀ ρ τ ≤ value W)
    (check : PowerWord (-3*((a:ℤ)-a₀)) 32 w) :
    ∑ r ∈ Icc first last, f r ≤ 4*value (productWord w W) := by
  have hi := (axisPrice_height_decay onPrime (i:=i) (r:=last) ha hρ).trans
    (heightDecay_mul_word endpoint check)
  let K := value (productWord w W)
  have hK : 0 ≤ K := by unfold K value; positivity
  calc
    _ ≤ ∑ r ∈ Icc first last, K*binaryPower (((r:ℝ)-last)/2) := by
      apply sum_le_sum
      intro r hr
      refine (cell r hr).trans ((axisPrice_modulus_decay onPrime (mem_Icc.mp hr).2 hρ).trans ?_)
      exact (mul_le_mul_of_nonneg_left hi (binaryPower_pos _).le).trans_eq (mul_comm _ _)
    _ = K*(∑ r ∈ Icc first last, binaryPower (((r:ℝ)-last)/2)) := by rw [mul_sum]
    _ ≤ K*4 := mul_le_mul_of_nonneg_left (BrunLedger.geometric_modulus_sum hl) hK
    _ = _ := mul_comm _ _

/-- The fixed-point D6 calculation encloses the real endpoint price. -/
theorem price_endpoint_word {p t a ρ τ : ℕ} {powers : Powers}
    (checked : ValidPowers p t p a powers) :
    price p t a (value ρ) (value τ) ≤ value (word powers ρ τ) := by
  let d := scaleWord powers.diagonal 255 100
  let e := scaleWord powers.positive 66 10
  let f := scaleWord powers.negative 2782 100
  let R := upperRoot (ρ*unit)
  let R' := upperRoot (R*unit)
  let U := upperRoot (productWord ρ τ*unit)
  have nn (w : ℕ) : 0 ≤ value w := by unfold value; positivity
  have hd : 2.55*binaryPower ((diagonalNumerator p t p a:ℝ)/8) ≤ value d :=
    (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) checked.1) (by norm_num)).trans
      (by
        rw [show (2.55:ℝ)=255/100 by norm_num]
        exact scaleWord_sound powers.diagonal 255 100 (by decide))
  have he : 6.60*binaryPower ((positiveNumerator p t p a:ℝ)/32) ≤ value e :=
    (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) checked.2.1) (by norm_num)).trans
      (by
        rw [show (6.60:ℝ)=66/10 by norm_num]
        exact scaleWord_sound powers.positive 66 10 (by decide))
  have hf : 27.82*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤ value f :=
    (mul_le_mul_of_nonneg_left (powerWord_sound (by decide) checked.2.2.1) (by norm_num)).trans
      (by
        rw [show (27.82:ℝ)=2782/100 by norm_num]
        exact scaleWord_sound powers.negative 2782 100 (by decide))
  have hr : Real.sqrt (value ρ) ≤ value R := rootWord_sound _
  have hq : (value ρ)^(1/4:ℝ) ≤ value R' := by
    rw [show (value ρ)^(1/4:ℝ)=Real.sqrt (Real.sqrt (value ρ)) by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,←Real.rpow_mul (nn _)]; norm_num]
    exact (Real.sqrt_le_sqrt hr).trans (rootWord_sound _)
  have hu : Real.sqrt (value ρ*value τ) ≤ value U :=
    (Real.sqrt_le_sqrt (productWord_sound ρ τ)).trans (rootWord_sound _)
  have pe : 6.60*Real.sqrt (value ρ)*binaryPower ((positiveNumerator p t p a:ℝ)/32) ≤
      value (productWord R e) := by
    rw [mul_assoc,mul_left_comm (6.60:ℝ)]
    exact (mul_le_mul hr he (by unfold binaryPower; positivity) (nn _)).trans (productWord_sound _ _)
  have pf : 27.82*(value ρ)^(1/4:ℝ)*binaryPower ((negativeNumerator p t p a:ℝ)/32) ≤
      value (productWord R' f) := by
    rw [mul_assoc,mul_left_comm (27.82:ℝ)]
    exact (mul_le_mul hq hf (by unfold binaryPower; positivity) (nn _)).trans (productWord_sound _ _)
  have add_value (x y : ℕ) : value (x+y) = value x+value y := by simp [value,add_div]
  unfold price word
  apply le_trans _ (productWord_sound U (d+productWord R e+productWord R' f))
  rw [add_value,add_value]
  apply mul_le_mul hu (add_le_add (add_le_add hd pe) pf) _ (nn U)
  have hn := nn ρ
  unfold binaryPower
  positivity

/-- Sum the D6 high-modulus cells before rounding the height factor. -/
theorem later_moduli_sum_height {onPrime : Bool} {i first last a₀ a : ℕ}
    (hl : first ≤ last) (ha : a₀ ≤ a) {ρ τ W : ℝ} (hρ : 0 ≤ ρ)
    (f : ℕ → ℝ) (cell : ∀ r ∈ Icc first last, f r ≤ axisPrice onPrime i r a ρ τ)
    (endpoint : axisPrice onPrime i last a₀ ρ τ ≤ W) (hW : 0 ≤ W) :
    ∑ r ∈ Icc first last, f r ≤ 4*(heightDecay a₀ a*W) := by
  have gp := (heightDecay_pos a₀ a).le
  have hi := (axisPrice_height_decay onPrime (i:=i) (r:=last) ha hρ).trans
    (mul_le_mul_of_nonneg_left endpoint gp)
  let K := heightDecay a₀ a*W
  calc
    _ ≤ ∑ r ∈ Icc first last, K*binaryPower (((r:ℝ)-last)/2) := by
      apply sum_le_sum
      intro r hr
      refine (cell r hr).trans ((axisPrice_modulus_decay onPrime (mem_Icc.mp hr).2 hρ).trans ?_)
      exact (mul_le_mul_of_nonneg_left hi (binaryPower_pos _).le).trans_eq (mul_comm _ _)
    _ = K*(∑ r ∈ Icc first last, binaryPower (((r:ℝ)-last)/2)) := by rw [mul_sum]
    _ ≤ K*4 := mul_le_mul_of_nonneg_left (BrunLedger.geometric_modulus_sum hl) (mul_nonneg gp hW)
    _ = _ := mul_comm _ _

#print axioms price_height_decay
#print axioms axisPrice_modulus_decay
#print axioms later_moduli_sum_height_word

end
end OppermannP2.BrunD6Budget
