import OppermannP2.Analytic.WeightedD6Mode

/-! Retain both endpoint factors in the reciprocal phase estimate. -/

namespace OppermannP2.AdaptivePairReciprocal

open Real Finset LegendreP2.Bilinear
open LegendreP2.TruncatedDifference (sqrt_sqrt_quarter)
open private WeightedBrunRanks.K from OppermannP2.Analytic.WeightedBrunRanks

noncomputable section

/-- The precise endpoint factors in the positive and negative moments. -/
theorem pair_bound {T P u v : ℕ} (hT : 0 < T) (hP : 0 < P)
    (hu : P ≤ u) (hv : v ≤ 2*P) (lt : u < v) {t : ℝ} (ht : t ≠ 0) :
    let F := |t|/((T:ℝ)*P)
    let d := (v:ℝ)-u
    let Z := |t| * d/((u:ℝ)*v*T)
    (8/3:ℝ)*((3/2:ℝ)*sqrt Z + 4*T/sqrt Z) ≤
      4*sqrt F*sqrt ((P:ℝ)/u)*sqrt ((P:ℝ)/v) +
      ((64/3:ℝ)*T*sqrt P/sqrt F)/sqrt d *
        sqrt ((u:ℝ)/(2*P))*sqrt ((v:ℝ)/(2*P)) := by
  intro F d Z
  have tp : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  have pp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  have up : 0 < (u:ℝ) := pp.trans_le (Nat.cast_le.mpr hu)
  have vp : 0 < (v:ℝ) := up.trans (Nat.cast_lt.mpr lt)
  have dp : 0 < d := sub_pos.mpr (Nat.cast_lt.mpr lt)
  have fp : 0 < F := div_pos (abs_pos.mpr ht) (mul_pos tp pp)
  have zp : 0 < Z := by dsimp only [Z]; positivity
  have zline : Z = F*(d/P)*((P:ℝ)/u)*((P:ℝ)/v) := by
    dsimp [F,Z]
    field_simp
  have sl : sqrt Z = sqrt F * sqrt (d/P) * sqrt ((P:ℝ)/u) * sqrt ((P:ℝ)/v) := by
    rw [zline, sqrt_mul (by positivity : 0 ≤ F*(d/P)*((P:ℝ)/u)),
      sqrt_mul (by positivity : 0 ≤ F*(d/P)), sqrt_mul fp.le]
  have iz : Z⁻¹ = (4:ℝ) * ((P:ℝ)/F/d) * ((u:ℝ)/(2*P)) * ((v:ℝ)/(2*P)) := by
    dsimp [Z,F]
    field_simp
    ring
  have isq : (sqrt Z)⁻¹ = 2 * (sqrt P/sqrt F/sqrt d) *
      sqrt ((u:ℝ)/(2*P))*sqrt ((v:ℝ)/(2*P)) := by
    rw [← sqrt_inv, iz, sqrt_mul (by positivity : 0 ≤ 4*((P:ℝ)/F/d)*((u:ℝ)/(2*P))),
      sqrt_mul (by positivity : 0 ≤ 4*((P:ℝ)/F/d)), sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      sqrt_div (by positivity : 0 ≤ (P:ℝ)/F), sqrt_div pp.le]
    norm_num
  have short : d ≤ P := by
    dsimp [d]
    have a : (P:ℝ) ≤ u := Nat.cast_le.mpr hu
    have b : (v:ℝ) ≤ (2*P:ℕ) := Nat.cast_le.mpr hv
    push_cast at b
    linarith only [a,b]
  have tiny : sqrt (d/P) ≤ 1 := by
    exact (sqrt_le_left zero_le_one).mpr (by simpa only [one_pow] using (div_le_one pp).mpr short)
  have gain : sqrt Z ≤ sqrt F * sqrt ((P:ℝ)/u) * sqrt ((P:ℝ)/v) := by
    rw [sl]
    calc
      _ ≤ (sqrt F*1)*sqrt ((P:ℝ)/u)*sqrt ((P:ℝ)/v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left tiny (sqrt_nonneg _)) (sqrt_nonneg _)) (sqrt_nonneg _)
      _ = _ := by rw [mul_one]
  calc
    _ = 4*sqrt Z + ((32/3:ℝ)*T)*(sqrt Z)⁻¹ := by ring
    _ ≤ 4*(sqrt F*sqrt ((P:ℝ)/u)*sqrt ((P:ℝ)/v)) + ((32/3:ℝ)*T)*(sqrt Z)⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left gain (by norm_num)) le_rfl
    _ = _ := by rw [isq]; ring

def positiveCoeff (P : ℕ) (b : ℕ → ℂ) (u : ℕ) : ℝ := ‖b u‖*sqrt ((P:ℝ)/u)
def negativeCoeff (P : ℕ) (b : ℕ → ℂ) (u : ℕ) : ℝ := ‖b u‖*sqrt ((u:ℝ)/(2*P))

/-- A complete D6 phase rectangle with a separate squared norm for each
of its three moments. -/
theorem square_bound {T P : ℕ} (hT : 0 < T) (hP : 0 < P) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2*T)) (bsub : B ⊆ Ico P (2*P))
    (a b : ℕ → ℂ) {t : ℝ} (ht : t ≠ 0) :
    let F := |t|/((T:ℝ)*P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖^2 ≤
      (∑ m ∈ A, ‖a m‖^2)*(
        (T:ℝ)*(∑ u ∈ B, ‖b u‖^2) +
        4*sqrt F*B.card*(∑ u ∈ B, (positiveCoeff P b u)^2) +
        ((128/3:ℝ)*T*sqrt P/sqrt F)*sqrt (2*(B.card:ℝ))*
          (∑ u ∈ B, (negativeCoeff P b u)^2)) := by
  intro F
  let L := (64/3:ℝ)*T*sqrt P/sqrt F
  let pp := positiveCoeff P b
  let nn := negativeCoeff P b
  let Z (u v : ℕ) := |t| * ((v:ℝ)-u)/((u:ℝ)*v*T)
  let cost (u v : ℕ) :=
    ‖b u‖*‖b v‖*((8/3:ℝ)*((3/2:ℝ)*sqrt (Z u v)+4*T/sqrt (Z u v)))
  have bpos (u : ℕ) (hu : u ∈ B) : 0 < u := hP.trans_le (mem_Ico.mp (bsub hu)).1
  have basic := reciprocal_rectangle_square hT A B asub bpos a b ht
  change _ ≤ _*((T:ℝ)*(∑ u ∈ B, ‖b u‖^2) + 2*∑ u ∈ B, ∑ v ∈ B.filter (u<·), cost u v) at basic
  have pair (u v : ℕ) (hu : u ∈ B) (hv : v ∈ B.filter (u<·)) :
      cost u v ≤ 4*sqrt F*(pp u*pp v)+L*(nn u*nn v*WeightedBrunRanks.K (v-u)) := by
    obtain ⟨inB,lt⟩ := mem_filter.mp hv
    have price := pair_bound hT hP (mem_Ico.mp (bsub hu)).1 (mem_Ico.mp (bsub inB)).2.le lt ht
    dsimp only at price
    have paid := mul_le_mul_of_nonneg_left price (by positivity : 0 ≤ ‖b u‖*‖b v‖)
    refine paid.trans_eq ?_
    dsimp [pp, nn, positiveCoeff, negativeCoeff, WeightedBrunRanks.K, L, F]
    rw [Nat.cast_sub lt.le]
    ring
  have total := sum_le_sum fun u hu => sum_le_sum fun v hv => pair u v hu hv
  let positive := ∑ u ∈ B, ∑ v ∈ B.filter (u<·), pp u*pp v
  let negative := ∑ u ∈ B, ∑ v ∈ B.filter (u<·), nn u*nn v*WeightedBrunRanks.K (v-u)
  have separated : (∑ u ∈ B, ∑ v ∈ B.filter (u<·), cost u v) ≤ 4*sqrt F*positive+L*negative := by
    apply total.trans_eq
    dsimp only [positive,negative]
    simp only [sum_add_distrib, mul_sum]
  have pbound := (WeightedBrunRanks.full B bsub pp).1
  have nbound := (WeightedBrunRanks.full B bsub nn).2
  have mass : 2*(∑ u ∈ B, ∑ v ∈ B.filter (u<·), cost u v) ≤
      4*sqrt F*B.card*(∑ u ∈ B, (pp u)^2) +
      ((128/3:ℝ)*T*sqrt P/sqrt F)*sqrt (2*(B.card:ℝ))*(∑ u ∈ B, (nn u)^2) := by
    calc
      _ ≤ 2*(4*sqrt F*positive+L*negative) := mul_le_mul_of_nonneg_left separated (by norm_num)
      _ = 4*sqrt F*(2*positive)+L*(2*negative) := by ring
      _ ≤ 4*sqrt F*((B.card:ℝ)*(∑ u ∈ B, (pp u)^2)) +
          L*(2*sqrt (2*(B.card:ℝ))*(∑ u ∈ B, (nn u)^2)) :=
        add_le_add (mul_le_mul_of_nonneg_left pbound (by positivity))
          (mul_le_mul_of_nonneg_left nbound (by dsimp [L]; positivity))
      _ = _ := by dsimp [L]; ring
  exact basic.trans (mul_le_mul_of_nonneg_left
    (by linarith only [mass]) (sum_nonneg fun _ _ => sq_nonneg _))

/-- Bound each mode using its own coefficient norm. The sharpened
constants are picked only after the three squared contributions are separated. -/
theorem frequency {T P : ℕ} (hT : 0 < T) (hP : 0 < P) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2*T)) (bsub : B ⊆ Ico P (2*P)) (a b : ℕ → ℂ)
    {t ρ τ η₀ η₁ η₂ : ℝ} (ht : t ≠ 0) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (h₀ : 0 ≤ η₀) (h₁ : 0 ≤ η₁) (h₂ : 0 ≤ η₂)
    (pop : (B.card:ℝ) ≤ ρ*P) (am : (∑ m ∈ A, ‖a m‖^2) ≤ τ*T)
    (bd : (∑ u ∈ B, ‖b u‖^2) ≤ η₀*P)
    (bp : (∑ u ∈ B, (positiveCoeff P b u)^2) ≤ η₁*P)
    (bn : (∑ u ∈ B, (negativeCoeff P b u)^2) ≤ η₂*P) :
    let F := |t|/((T:ℝ)*P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖ ≤
      sqrt (η₀*τ)*((P:ℝ)*T/sqrt P) +
      sqrt (η₁*τ)*(2*sqrt ρ*P*sqrt T*sqrt (sqrt F)) +
      (sqrt (η₂*τ)*WeightedD6Mode.penalty)*
        (sqrt (512/9:ℝ)*ρ^(1/4:ℝ)*P*T/sqrt (sqrt F)) := by
  intro F
  have pp : 0 < (P:ℝ) := Nat.cast_pos.mpr hP
  have tp : 0 < (T:ℝ) := Nat.cast_pos.mpr hT
  have fp : 0 < F := div_pos (abs_pos.mpr ht) (mul_pos tp pp)
  let diag := sqrt (η₀*τ)*((P:ℝ)*T/sqrt P)
  let hi := sqrt (η₁*τ)*(2*sqrt ρ*P*sqrt T*sqrt (sqrt F))
  let lo := sqrt (η₂*τ)*(sqrt ((128/3:ℝ)*sqrt 2)*sqrt (sqrt ρ)*P*T/sqrt (sqrt F))
  have basic := square_bound hT hP A B asub bsub a b ht
  change _ ≤ _*((T:ℝ)*_+4*sqrt F*B.card*_+
    ((128/3:ℝ)*T*sqrt P/sqrt F)*sqrt (2*(B.card:ℝ))*_) at basic
  have numeric : ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖^2 ≤
      (τ*T)*(T*(η₀*P)+4*sqrt F*(ρ*P)*(η₁*P)+
        ((128/3:ℝ)*T*sqrt P/sqrt F)*sqrt (2*(ρ*P))*(η₂*P)) := by
    exact basic.trans (by gcongr)
  have d : diag^2 = (τ*T)*(T*(η₀*P)) := by
    unfold diag
    rw [mul_pow,sq_sqrt (mul_nonneg h₀ hτ),div_pow,sq_sqrt pp.le]
    field_simp
  have u : hi^2 = (τ*T)*(4*sqrt F*(ρ*P)*(η₁*P)) := by
    unfold hi
    simp only [mul_pow,sq_sqrt (mul_nonneg h₁ hτ),sq_sqrt hρ,sq_sqrt tp.le,
      sq_sqrt (sqrt_nonneg F)]
    ring
  have l : lo^2 = (τ*T)*(((128/3:ℝ)*T*sqrt P/sqrt F)*sqrt (2*(ρ*P))*(η₂*P)) := by
    unfold lo
    simp only [mul_pow,div_pow,sq_sqrt (mul_nonneg h₂ hτ),sq_sqrt (by positivity : 0≤(128/3:ℝ)*sqrt 2),
      sq_sqrt (sqrt_nonneg ρ),sq_sqrt (sqrt_nonneg F),sqrt_mul (show (0:ℝ)≤2 by norm_num),sqrt_mul hρ]
    field_simp
    ring_nf
    simp only [sq_sqrt pp.le]
  have nd : 0≤diag := by dsimp [diag]; positivity
  have nu : 0≤hi := by dsimp [hi]; positivity
  have nl : 0≤lo := by dsimp [lo]; positivity
  have all : ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖ ≤ diag+hi+lo := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_add] at numeric
    have bound : ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖^2 ≤ diag^2+hi^2+lo^2 := by
      rw [d,u,l]
      exact numeric
    nlinarith only [bound,mul_nonneg nd nu,mul_nonneg nd nl,mul_nonneg nu nl]
  have connect : sqrt ((128/3:ℝ)*sqrt 2) = WeightedD6Mode.penalty*sqrt (512/9:ℝ) := by
    unfold WeightedD6Mode.penalty
    rw [←sqrt_mul (by positivity : 0≤(3/4:ℝ)*sqrt 2)]
    congr 1
    ring
  refine all.trans_eq ?_
  unfold diag hi lo
  rw [connect,sqrt_sqrt_quarter hρ]
  ring

end

end OppermannP2.AdaptivePairReciprocal
