import OppermannP2.Analytic.WeightedBrunRanks

/-! Complete reciprocal differencing with the actual squared coefficient
norms on both axes. -/

namespace OppermannP2.WeightedD6Mode

open Finset Real LegendreP2.Bilinear
open LegendreP2.TruncatedDifference (sqrt_sqrt_quarter)
open private WeightedBrunRanks.K from OppermannP2.Analytic.WeightedBrunRanks

noncomputable section

/-- A common upward factor when the negative reciprocal weight is paid by
the two endpoints' squared norms. -/
def penalty : ℝ := sqrt ((3/4:ℝ)*sqrt 2)

theorem penalty_nonneg : 0 ≤ penalty := sqrt_nonneg _

theorem one_le_penalty : 1 ≤ penalty := by
  apply (one_le_sqrt).mpr
  have h : (4/3:ℝ) ≤ sqrt 2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

private theorem square_bound {T P : ℕ} (hT : 0 < T) (hP : 0 < P) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2*T)) (bsub : B ⊆ Ico P (2*P)) (a b : ℕ → ℂ) {t : ℝ} (ht : t≠0) :
    let F := |t|/((T:ℝ)*P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖^2 ≤
      (∑ m ∈ A, ‖a m‖^2) * (∑ u ∈ B, ‖b u‖^2) *
        ((T:ℝ) + 4*sqrt F*B.card +
          ((128/3:ℝ)*sqrt 2)*T*sqrt P/sqrt F*sqrt (B.card:ℝ)) := by
  intro F
  let L := (64/3:ℝ)*T*sqrt P/sqrt F
  let bpos (u : ℕ) (hu : u ∈ B) : 0 < u := hP.trans_le (mem_Ico.mp (bsub hu)).1
  have square := reciprocal_rectangle_square hT A B asub bpos a b ht
  let Z (u v : ℕ) := |t| * ((v:ℝ)-u)/((u:ℝ)*v*T)
  let cost (u v : ℕ) := ‖b u‖*‖b v‖*((8/3:ℝ)*((3/2:ℝ)*sqrt (Z u v)+4*T/sqrt (Z u v)))
  change _ ≤ (∑ m ∈ A, ‖a m‖^2)*((T:ℝ)*(∑ u ∈ B, ‖b u‖^2)+
    2*∑ u ∈ B, ∑ v ∈ B.filter (u<·), cost u v) at square
  have pair (u v : ℕ) (hu : u ∈ B) (hv : v ∈ B.filter (u<·)) :
      cost u v ≤ 4*sqrt F*(‖b u‖*‖b v‖)+L*(‖b u‖*‖b v‖*WeightedBrunRanks.K (v-u)) := by
    obtain ⟨inB,lt⟩ := mem_filter.mp hv
    obtain ⟨lo,_⟩ := mem_Ico.mp (bsub hu)
    obtain ⟨_,hi⟩ := mem_Ico.mp (bsub inB)
    have env := dyadic_reciprocal_pair_envelope (t := t) hT hP lo hi.le lt ht
    have distance : ((v-u:ℕ):ℝ)≤P := Nat.cast_le.mpr (by omega)
    have root : sqrt (((v-u:ℕ):ℝ)/P) ≤ 1 := (sqrt_le_left (by norm_num)).mpr
      (by norm_num; exact (div_le_one (Nat.cast_pos.mpr hP)).mpr distance)
    dsimp only at env
    rw [← Nat.cast_sub lt.le] at env
    change _ ≤ 4*sqrt F*sqrt (((v-u:ℕ):ℝ)/P)+L/sqrt (((v-u:ℕ):ℝ)) at env
    have price := env.trans (add_le_add
      (mul_le_of_le_one_right (by positivity : 0 ≤ 4*sqrt F) root) le_rfl)
    have expanded : ‖b u‖*‖b v‖*(4*sqrt F+L/sqrt (((v-u:ℕ):ℝ))) =
        4*sqrt F*(‖b u‖*‖b v‖)+L*(‖b u‖*‖b v‖*WeightedBrunRanks.K (v-u)) := by
      unfold WeightedBrunRanks.K
      ring
    simpa only [cost,Z,Nat.cast_sub lt.le] using
      (mul_le_mul_of_nonneg_left price (by positivity : 0≤ ‖b u‖*‖b v‖)).trans_eq expanded
  have total := sum_le_sum fun u hu => sum_le_sum fun v hv => pair u v hu hv
  have summed : (∑u∈B,∑v∈B.filter (u<·), cost u v) ≤
      4*sqrt F*(∑u∈B,∑v∈B.filter (u<·), ‖b u‖*‖b v‖) +
        L*(∑u∈B,∑v∈B.filter (u<·), ‖b u‖*‖b v‖*WeightedBrunRanks.K (v-u)) := by
    apply total.trans_eq
    simp only [sum_add_distrib]
    congr 1 <;> rw [mul_sum] <;> apply sum_congr rfl <;> intro u hu <;> rw [mul_sum]
  obtain ⟨p,n⟩ := WeightedBrunRanks.full B bsub (fun u => ‖b u‖)
  let normB := ∑u∈B, ‖b u‖^2
  have lag : 2*(∑u∈B,∑v∈B.filter (u<·), cost u v) ≤
      4*sqrt F*((B.card:ℝ)*normB)+L*((2*sqrt (2*(B.card:ℝ)))*normB) := by
    calc
      _ ≤ 2*(4*sqrt F*(∑u∈B,∑v∈B.filter (u<·), ‖b u‖*‖b v‖) +
          L*(∑u∈B,∑v∈B.filter (u<·), ‖b u‖*‖b v‖*WeightedBrunRanks.K (v-u))) :=
        mul_le_mul_of_nonneg_left summed (by norm_num)
      _ = _ := by
        rw [mul_add]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left p (by positivity))
        (mul_le_mul_of_nonneg_left n (by dsimp [L]; positivity))
  apply square.trans
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl lag) (by positivity)).trans_eq ?_
  rw [sqrt_mul (by norm_num : (0:ℝ)≤2)]
  dsimp only [L,normB]
  ring

/-- The separated D6 budget at a nonzero frequency. The raw population
density enters only the positive and negative powers of the differenced axis. -/
theorem frequency {T P : ℕ} (hT : 0 < T) (hP : 0 < P) (A B : Finset ℕ)
    (asub : A ⊆ Ico T (2*T)) (bsub : B ⊆ Ico P (2*P)) (a b : ℕ → ℂ)
    {t ρ τ η : ℝ} (ht : t≠0) (hρ : 0≤ρ) (hτ : 0≤τ) (hη : 0≤η)
    (hA : (∑ m ∈ A, ‖a m‖^2) ≤ τ*T) (hB : (∑ u ∈ B, ‖b u‖^2) ≤ η*P)
    (pop : (B.card:ℝ) ≤ ρ*P) :
    let F := |t|/((T:ℝ)*P)
    ‖∑ m ∈ A, a m * ∑ u ∈ B, shortRow t b m u‖ ≤
      (sqrt (η*τ)*penalty)*((P:ℝ)*T/sqrt P +
        2*sqrt ρ*P*sqrt T*sqrt (sqrt F) +
        sqrt (512/9:ℝ)*ρ^(1/4:ℝ)*P*T/sqrt (sqrt F)) := by
  intro F
  have p : (0:ℝ)<P := Nat.cast_pos.mpr hP
  have tp : (0:ℝ)<T := Nat.cast_pos.mpr hT
  have f : 0 < F := div_pos (abs_pos.mpr ht) (mul_pos tp p)
  let density := sqrt (η*τ)
  let diag := density*((P:ℝ)*T/sqrt P)
  let hi := density*(2*sqrt ρ*P*sqrt T*sqrt (sqrt F))
  let lo := density*(sqrt ((128/3:ℝ)*sqrt 2)*sqrt (sqrt ρ)*P*T/sqrt (sqrt F))
  have dense := square_bound hT hP A B asub bsub a b ht
  change _ ≤ _*_ * ((T:ℝ)+4*sqrt F*B.card+
    ((128/3:ℝ)*sqrt 2)*T*sqrt P/sqrt F*sqrt (B.card:ℝ)) at dense
  have numeric : ‖∑m∈A,a m*∑u∈B,shortRow t b m u‖^2 ≤
      (τ*T)*(η*P) * ((T:ℝ)+4*sqrt F*(ρ*P)+
        ((128/3:ℝ)*sqrt 2)*T*sqrt P/sqrt F*sqrt (ρ*P)) := by
    exact dense.trans (by gcongr)
  have ds : density^2=η*τ := sq_sqrt (mul_nonneg hη hτ)
  have dd : diag^2 = (τ*T)*(η*P)*T := by
    unfold diag
    rw [mul_pow,ds,div_pow,sq_sqrt p.le]
    field_simp
  have hh : hi^2 = (τ*T)*(η*P)*(4*sqrt F*(ρ*P)) := by
    unfold hi
    simp only [mul_pow,ds,sq_sqrt hρ,sq_sqrt tp.le,sq_sqrt (sqrt_nonneg F)]
    ring
  have ll : lo^2 = (τ*T)*(η*P)*(((128/3:ℝ)*sqrt 2)*T*sqrt P/sqrt F*sqrt (ρ*P)) := by
    unfold lo
    simp only [mul_pow,div_pow,ds,sq_sqrt (by positivity : 0≤(128/3:ℝ)*sqrt 2),
      sq_sqrt (sqrt_nonneg ρ),sq_sqrt (sqrt_nonneg F),sqrt_mul hρ]
    field_simp
    ring_nf
    simp only [sq_sqrt p.le]
  have nD : 0≤diag := by dsimp [diag,density]; positivity
  have nH : 0≤hi := by dsimp [hi,density]; positivity
  have nL : 0≤lo := by dsimp [lo,density]; positivity
  have all : ‖∑m∈A,a m*∑u∈B,shortRow t b m u‖ ≤ diag+hi+lo := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_add] at numeric
    rw [← dd,← hh,← ll] at numeric
    nlinarith only [numeric,mul_nonneg nD nH,mul_nonneg nD nL,mul_nonneg nH nL]
  have eq : sqrt ((128/3:ℝ)*sqrt 2) = penalty*sqrt (512/9:ℝ) := by
    unfold penalty
    rw [←sqrt_mul (by positivity : 0≤(3/4:ℝ)*sqrt 2)]
    congr 1
    ring
  have nA : 0≤diag+hi := add_nonneg nD nH
  have up := mul_le_mul_of_nonneg_right one_le_penalty nA
  rw [one_mul] at up
  refine all.trans ((add_le_add up le_rfl).trans_eq ?_)
  unfold diag hi lo
  rw [eq,sqrt_sqrt_quarter hρ]
  ring

end
end OppermannP2.WeightedD6Mode
