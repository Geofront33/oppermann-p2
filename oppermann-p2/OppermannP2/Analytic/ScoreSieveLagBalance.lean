import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A tapered D7 lag gives a smaller positive-frequency cost without a
sparse-row estimate. The same crossing exponents still apply. -/

namespace OppermannP2.ScoreSieveLagBalance

open Real

private theorem principal_root {B C : ℝ} (bPos : 0 < B) (cNonneg : 0 ≤ C)
    (balance : (9/8:ℝ)*C ≤ B) :
    sqrt ((2.57:ℝ)^2*B^2 + 18*C^3/B) ≤ 2.57*B + (4.94-2.57*(9/8))*C := by
  let a : ℝ := 2.57
  let b : ℝ := 4.94
  let t : ℝ := 9/8
  let c := b-a*t
  have cp : 0 ≤ c := by norm_num [c,b,a,t]
  have lead : 18*C^3/B ≤ (18/t)*C^2 := by
    apply (div_le_iff₀ bPos).mpr
    have step := mul_le_mul_of_nonneg_left balance (show 0 ≤ (18/t)*C^2 by dsimp [t]; positivity)
    dsimp only [t] at step ⊢
    linarith only [step]
  apply (sqrt_le_left (by positivity : 0 ≤ a*B+c*C)).mpr
  have nonlinear := mul_le_mul_of_nonneg_left balance (show 0 ≤ 2*a*c*C by
    exact mul_nonneg (mul_nonneg (by norm_num [a]) cp) cNonneg)
  have coeff : 18/t ≤ 2*a*c*t+c^2 := by norm_num [a,b,t,c]
  have scalar := mul_le_mul_of_nonneg_right coeff (sq_nonneg C)
  change a^2*B^2+18*C^3/B ≤ (a*B+c*C)^2
  dsimp only [a,b,t,c] at nonlinear lead scalar ⊢
  nlinarith only [lead, nonlinear, scalar]

private theorem support_chord {y : ℝ} (nonneg : 0 ≤ y) (leOne : y ≤ 1) :
    sqrt (1+y^2) ≤ 1+0.415*y := by
  apply (sqrt_le_left (by positivity : 0 ≤ 1+0.415*y)).mpr
  have cap := mul_le_mul_of_nonneg_left leOne nonneg
  nlinarith only [cap,nonneg]

/-- The diagonal and positive-frequency terms before the reciprocal
phase term is added. All three possible choices of the lag scale use
one bound. -/
theorem joint_principal {B₁ C B₃ : ℝ} (oneNN : 0 ≤ B₁) (cNN : 0 ≤ C) (threeNN : 0 ≤ B₃)
    (positive : 0 < max B₁ (max ((9/8:ℝ)*C) B₃)) :
    let B := max B₁ (max ((9/8:ℝ)*C) B₃)
    sqrt (1+(B₁/B)^2) * sqrt ((2.57:ℝ)^2*B^2 + 18*C^3/B) ≤
      3.64*(B₁+B₃)+4.94*C := by
  intro B
  have bp : 0 < B := positive
  have left : B₁ ≤ B := le_max_left _ _
  have mixed : (9/8:ℝ)*C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have right : B₃ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have ratio : B₁/B ≤ 1 := (div_le_one bp).mpr left
  have bound := principal_root bp cNN mixed
  have support := support_chord (div_nonneg oneNN bp.le) ratio
  have normal : sqrt (1+(B₁/B)^2) ≤ 1.415 := support.trans (by linarith only [ratio])
  have nonneg : 0 ≤ 2.57*B+(4.94-2.57*(9/8))*C := by positivity
  have uniform := mul_le_mul normal bound (sqrt_nonneg _) (by norm_num)
  rcases max_cases B₁ (max ((9/8:ℝ)*C) B₃) with ⟨dom, _⟩ | ⟨dom, _⟩
  · change B = B₁ at dom
    apply uniform.trans
    rw [dom]
    nlinarith only [oneNN,cNN,threeNN]
  · change B = max ((9/8:ℝ)*C) B₃ at dom
    rcases max_cases ((9/8:ℝ)*C) B₃ with ⟨cross, _⟩ | ⟨third, _⟩
    · have eq := dom.trans cross
      have bTerm : sqrt ((2.57:ℝ)^2*B^2 + 18*C^3/B) ≤ 4.94*C := by
        apply bound.trans_eq
        rw [eq]
        ring
      apply (mul_le_mul support bTerm (sqrt_nonneg _) (by positivity)).trans
      have prod : (B₁/B)*C = B₁/(9/8:ℝ) := by
        have cPos : 0 < C := by linarith only [bp,eq]
        rw [eq]
        field_simp
      calc
        _ = 4.94*C + (0.415*4.94/(9/8:ℝ))*B₁ := by
          calc
            _ = 4.94*C + (0.415*4.94)*((B₁/B)*C) := by ring
            _ = _ := by rw [prod]; ring
        _ ≤ _ := by nlinarith only [oneNN,threeNN]
    · apply uniform.trans
      rw [dom.trans third]
      nlinarith only [oneNN,cNN,threeNN]

/-- The positive-frequency D7 scale follows by squaring. The tapered
lag constant survives the choice of the tent bandwidth. -/
theorem positive_scale {T P R X r B C : ℝ} (tp : 0 < T) (pp : 0 < P) (rp : 0 < r)
    (xp : 0 < X) (bPos : 0 < B) (rNN : 0 ≤ R) (cNN : 0 ≤ C)
    (lag : R*B^2 ≤ (T*P)^2) (bandwidth : X*(T*P)^4*P ≤ r*C^6) :
    (9.72:ℝ)^2*((4/15:ℝ)*T*P^2*sqrt (R/P))*sqrt (X/(2*r)) ≤ 18*C^3/B := by
  rw [le_div_iff₀ bPos]
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  have constants : ((9.72:ℝ)^2*(4/15))^2 ≤ 2*18^2 := by norm_num
  have rSq : (sqrt (R/P))^2 = R/P := sq_sqrt (by positivity)
  have xSq : (sqrt (X/(2*r)))^2 = X/(2*r) := sq_sqrt (by positivity)
  simp only [mul_pow,rSq,xSq]
  calc
    _ = ((9.72:ℝ)^2*(4/15))^2 * (R*B^2)*(X*T^2*P^3/(2*r)) := by
      field_simp [pp.ne',rp.ne']
    _ ≤ (2*(18:ℝ)^2)*(R*B^2)*(X*T^2*P^3/(2*r)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right constants (by positivity))
        (by positivity)
    _ ≤ (2*(18:ℝ)^2)*(T*P)^2*(X*T^2*P^3/(2*r)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lag (by positivity)) (by positivity)
    _ = (18:ℝ)^2*(X*(T*P)^4*P/r) := by field_simp
    _ ≤ (18:ℝ)^2*C^6 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ rp).mpr (bandwidth.trans_eq (mul_comm r _))) (by norm_num)
    _ = _ := by ring

/-- The same lag choice controls the diagonal and the translated lattice
support. Neither bound needs a density estimate for the row. -/
theorem diagonal_and_support {T P R B B₁ : ℝ} (pp : 0 < P) (rp : 0 < R) (bp : 0 < B)
    (diag : T*P*T ≤ B₁^2) (lagUpper : R*B^2 ≤ (T*P)^2)
    (lagLower : (T*P)^2 ≤ (101/100:ℝ)*R*B^2) :
    (2.55:ℝ)^2*((T*P)^2/R) ≤ (2.57:ℝ)^2*B^2 ∧
      1+R/P ≤ 1+(B₁/B)^2 := by
  constructor
  · have b : (T*P)^2/R ≤ (101/100:ℝ)*B^2 := (div_le_iff₀ rp).mpr
      (lagLower.trans_eq (by ring))
    have c := mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2.55^2)
    nlinarith only [c, sq_nonneg B]
  · apply add_le_add_right
    rw [div_pow, div_le_div_iff₀ pp (sq_pos_of_pos bp)]
    exact lagUpper.trans (by
      have b := mul_le_mul_of_nonneg_right diag pp.le
      linarith only [b])

/-- The same floor rule gives the two different rounding factors for
the ordinary and folded rectangles. -/
theorem choose_lag {T P N : ℕ} {B : ℝ} (tPos : 0 < T) (pPos : 0 < P)
    (nPos : 0 < N) (bPos : 0 < B) (dimension : (T:ℝ)*P*T ≤ B^2)
    (large : (N:ℝ)*B^2 ≤ ((T:ℝ)*P)^2) :
    ∃ R : ℕ, N ≤ R ∧ R ≤ P ∧
      (R:ℝ)*B^2 ≤ ((T:ℝ)*P)^2 ∧
      ((T:ℝ)*P)^2 ≤ (1+(N:ℝ)⁻¹)*(R:ℝ)*B^2 := by
  let q : ℝ := ((T:ℝ)*P)^2/B^2
  let R := ⌊q⌋₊
  have qNN : 0 ≤ q := by dsimp [q]; positivity
  have qLow : (N:ℝ) ≤ q := (le_div_iff₀ (sq_pos_of_pos bPos)).mpr large
  have RLow : N ≤ R := Nat.le_floor qLow
  have RHigh : (R:ℝ) ≤ q := Nat.floor_le qNN
  have qHigh : q ≤ P := by
    apply (div_le_iff₀ (sq_pos_of_pos bPos)).mpr
    have bound := mul_le_mul_of_nonneg_right dimension (Nat.cast_nonneg (α:=ℝ) P)
    nlinarith only [bound]
  have rBounds : (R:ℝ)*B^2 ≤ ((T:ℝ)*P)^2 :=
    (le_div_iff₀ (sq_pos_of_pos bPos)).mp RHigh
  refine ⟨R,RLow,by exact_mod_cast RHigh.trans qHigh,rBounds,?_⟩
  have np : (0:ℝ) < N := by exact_mod_cast nPos
  have hlt : q < (R:ℝ)+1 := Nat.lt_floor_add_one q
  have one : 1 ≤ (R:ℝ)/(N:ℝ) := (one_le_div np).mpr (by exact_mod_cast RLow)
  have adjusted : q ≤ (1+(N:ℝ)⁻¹)*R := by
    have h : (1+(N:ℝ)⁻¹)*R = (R:ℝ)+(R:ℝ)/N := by ring
    linarith only [hlt,one,h]
  exact (div_le_iff₀ (sq_pos_of_pos bPos)).mp adjusted

/-- The looser folded price absorbs its floor factor with room to spare. -/
theorem folded_principal {B₁ C B₃ : ℝ} (oneNN : 0 ≤ B₁) (cNN : 0 ≤ C) (threeNN : 0 ≤ B₃)
    (positive : 0 < max B₁ (max ((9/8:ℝ)*C) B₃)) :
    let B := max B₁ (max ((9/8:ℝ)*C) B₃)
    sqrt 2 * sqrt ((2.63:ℝ)^2*B^2+18*C^3/B) ≤ 4*(B₁+B₃)+16*C := by
  intro B
  have bp : 0 < B := positive
  have cLe : (9/8:ℝ)*C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have bLe : B ≤ B₁+(9/8:ℝ)*C+B₃ := by
    exact max_le (by linarith only [cNN,threeNN])
      (max_le (by linarith only [oneNN,threeNN]) (by linarith only [oneNN,cNN]))
  have cubic : 18*C^3/B ≤ 16*C^2 := by
    apply (div_le_iff₀ bp).mpr
    have h := mul_le_mul_of_nonneg_left cLe (show 0 ≤ 16*C^2 by positivity)
    linarith only [h]
  have root : sqrt ((2.63:ℝ)^2*B^2+18*C^3/B) ≤ 2.63*B+4*C := by
    apply (sqrt_le_left (by positivity : 0 ≤ 2.63*B+4*C)).mpr
    nlinarith only [cubic, mul_nonneg bp.le cNN]
  have sqrt₂ : sqrt (2:ℝ) ≤ 1.415 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
  calc
    _ ≤ 1.415*(2.63*B+4*C) := mul_le_mul sqrt₂ root (sqrt_nonneg _) (by norm_num)
    _ ≤ _ := by linarith only [bLe,oneNN,cNN,threeNN]

/-- The reciprocal part uses the first nonzero frequency, so the fold
cost is put into the reciprocal scale rather than the tent bandwidth. -/
theorem reciprocal_cost {D P R X fold B B₃ : ℝ}
    (dp : 0 < D) (pp : 0 < P) (rp : 0 < R) (xp : 0 < X) (fp : 0 < fold)
    (bp : 0 < B) (bn : 0 ≤ B₃) (short : R ≤ P)
    (lag : D^2 ≤ 2*R*B^2) (scale : fold*D^3*P ≤ X*B₃^2) :
    sqrt (1+R/P)*2.55 *
      sqrt ((128/3:ℝ)*((4/3:ℝ)*D^2*sqrt (P/R))*sqrt (4*fold*D/X)) ≤
        50*sqrt (B*B₃) := by
  have length : 1+R/P ≤ 2 := by
    have h := (div_le_one pp).mpr short
    linarith only [h]
  have lagRoot : D/sqrt R ≤ 1.5*B := by
    apply (div_le_iff₀ (sqrt_pos.mpr rp)).mpr
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow, mul_pow, sq_sqrt rp.le]
    nlinarith only [lag,mul_nonneg rp.le (sq_nonneg B)]
  have scaleRoot : sqrt (fold*D^3*P/X) ≤ B₃ :=
    (sqrt_le_left bn).mpr ((div_le_iff₀ xp).mpr (scale.trans_eq (by ring)))
  have identity : D^2*sqrt (P/R)*sqrt (4*fold*D/X) =
      2*(D/sqrt R)*sqrt (fold*D^3*P/X) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow,
      sq_sqrt (by positivity : 0 ≤ P/R), sq_sqrt (by positivity : 0 ≤ 4*fold*D/X),
      sq_sqrt rp.le, sq_sqrt (by positivity : 0 ≤ fold*D^3*P/X)]
    field_simp
    norm_num
  have bound : D^2*sqrt (P/R)*sqrt (4*fold*D/X) ≤ 3*B*B₃ := by
    rw [identity]
    have h := mul_le_mul lagRoot scaleRoot (sqrt_nonneg _) (by positivity)
    linarith only [h]
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  have rel : (128/3:ℝ)*(4/3*D^2*sqrt (P/R))*sqrt (4*fold*D/X) ≤
      (512/9:ℝ)*(3*B*B₃) := by
    calc
      _ = (512/9:ℝ)*(D^2*sqrt (P/R)*sqrt (4*fold*D/X)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (by norm_num)
  simp only [mul_pow, sq_sqrt (by positivity : 0 ≤ 1+R/P),
    sq_sqrt (by positivity : 0 ≤ (128/3:ℝ)*(4/3*D^2*sqrt (P/R))*sqrt (4*fold*D/X)),
    sq_sqrt (by positivity : 0 ≤ B*B₃)]
  calc
    _ ≤ 2*(2.55:ℝ)^2*((512/9)*(3*B*B₃)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right length (by norm_num)) rel (by positivity) (by norm_num)
    _ ≤ _ := by nlinarith only [mul_nonneg bp.le bn]

#print axioms joint_principal
#print axioms positive_scale
#print axioms diagonal_and_support
#print axioms choose_lag
#print axioms folded_principal
#print axioms reciprocal_cost

end OppermannP2.ScoreSieveLagBalance
