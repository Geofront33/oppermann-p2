import OppermannP2.Analytic.WeightedAxisNorms

/-! The four separated prime-axis weights used by the sharper D6 invoice. -/

namespace OppermannP2.AdaptivePairPrimeMoments

open Real Finset intervalIntegral
open LegendreP2.DyadicPrimeMass (Theta4)

noncomputable section

def lowPositive (P x : ℝ) := (P/x)^3
def highPositive (P x : ℝ) := x/(4*P)
def lowNegative (P x : ℝ) := P/(2*x)
def highNegative (P x : ℝ) := (x/(2*P))^3

private theorem mono_bound {i : ℕ} (hi : 47 ≤ i) (theta : Theta4) {D : Finset ℕ}
    (subset : D ⊆ Ico (2^i) (2*2^i)) (prime : ∀ d ∈ D, d.Prime) (f : ℝ → ℝ)
    (range : ∀ x ∈ Set.Icc ((2:ℝ)^i) (2*(2:ℝ)^i), 0 ≤ f x ∧ f x ≤ 1)
    (shape : MonotoneOn f (Set.Icc ((2:ℝ)^i) (2*(2:ℝ)^i)) ∨
      AntitoneOn f (Set.Icc ((2:ℝ)^i) (2*(2:ℝ)^i))) :
    let P : ℝ := (2:ℝ)^i
    (∑ d ∈ D, f d) ≤ ((∫ x in P..2*P, f x)+1+4*P*(151.3/31^4))/(0.69*(i:ℝ)) := by
  intro P
  let K := (2:ℕ)^i
  have pr : 0 < K := by dsimp [K]; positivity
  have castK : (K:ℝ) = P := by simp [K,P]
  have cast2 : ((2*K:ℕ):ℝ) = 2*P := by push_cast; rw [castK]
  have Dsub : D ⊆ Icc K (2*K-1) := by
    intro d hd
    obtain ⟨lo,up⟩ := mem_Ico.mp (subset hd)
    exact mem_Icc.mpr ⟨lo, by omega⟩
  have inBox (d : ℕ) (hd : d ∈ Icc K (2*K-1)) : (d:ℝ) ∈ Set.Icc P (2*P) := by
    constructor
    · rw [←castK]
      exact_mod_cast (mem_Icc.mp hd).1
    · rw [←cast2]
      exact_mod_cast ((mem_Icc.mp hd).2.trans (Nat.sub_le _ _))
  have shapeNat {a b c : ℕ} (ha : K ≤ a) (hc : c ≤ 2*K-1) (ab : a ≤ b) (bc : b ≤ c) :
      min (f a) (f c) ≤ f b := by
    have A := inBox a (mem_Icc.mpr ⟨ha, by omega⟩)
    have B := inBox b (mem_Icc.mpr ⟨by omega, by omega⟩)
    have C := inBox c (mem_Icc.mpr ⟨by omega, hc⟩)
    rcases shape with inc | dec
    · exact (min_le_left _ _).trans (inc A B (Nat.cast_le.mpr ab))
    · exact (min_le_right _ _).trans (dec B C (Nat.cast_le.mpr bc))
  have densPos : 0 < 0.69*(i:ℝ) := by
    have ip : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have count := BrunLag.weighted_count_interval_le D (fun d => f d) Dsub
    (M := 1) (by positivity : 0 ≤ 4*(K:ℝ)*(151.3/31^4)/(0.69*(i:ℝ))) (by norm_num)
    (fun d hd => range d (inBox d hd)) shapeNat
    (fun _ _ hlo hab hup => WeightedAxisNorms.prime_local_count theta hi prime hlo hab hup)
  have e : Icc K (2*K-1) = Ico K (2*K) := by
    ext d
    simp only [mem_Icc, mem_Ico]
    omega
  have width : K ≤ 2*K := by omega
  have total : (∑ d ∈ Ico K (2*K), f d) ≤ (∫ x in P..2*P, f x)+1 := by
    rcases shape with inc | dec
    · have inc' : MonotoneOn f (Set.Icc (K:ℝ) ((2*K:ℕ):ℝ)) := by rwa [castK,cast2]
      have a := inc'.sum_le_integral_Ico width
      rw [castK,cast2] at a
      exact a.trans (le_add_of_nonneg_right zero_le_one)
    · have dec' : AntitoneOn f (Set.Icc (K:ℝ) ((2*K:ℕ):ℝ)) := by rwa [castK,cast2]
      have a := dec'.sum_le_integral_Ico width
      rw [castK,cast2] at a
      let g : ℕ → ℝ := fun d => f d
      have telescope : (∑ d ∈ Ico K (2*K), (g d-g (d+1))) = g K-g (2*K) := by
        rw [sum_Ico_eq_sub _ width]
        simp only [← neg_sub (g (_+1)) (g _), sum_neg_distrib, sum_range_sub]
        ring
      rw [sum_sub_distrib] at telescope
      change (∑ d ∈ Ico K (2*K), g (d+1)) ≤ _ at a
      have p_nonneg : 0 ≤ P := by dsimp [P]; positivity
      have hp2 : P ≤ 2*P := by linarith only [p_nonneg]
      have a1 := (range P ⟨le_rfl,hp2⟩).2
      have a2 := (range (2*P) ⟨hp2,le_rfl⟩).1
      have leftVal : g K = f P := by simp [g,castK]
      have rightVal : g (2*K) = f (2*P) := by exact congrArg f cast2
      change (∑ d ∈ Ico K (2*K), g d) ≤ _
      linarith only [a,a1,a2,telescope,leftVal,rightVal]
  rw [e,castK,mul_one] at count
  apply count.trans
  have comp := mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 1/(0.69*(i:ℝ)))
  rw [add_div]
  have eq (a : ℝ) : a/(0.69*(i:ℝ)) = (1/(0.69*(i:ℝ)))*a := by ring
  rw [eq ((∫ x in P..2*P, f x)+1)]
  linarith only [comp]

private theorem low_integral (P : ℝ) (h : 0 < P) :
    (∫ x in P..2*P, lowPositive P x) = (3/8)*P := by
  have order : P ≤ 2*P := by linarith
  have nz : (0:ℝ) ∉ Set.uIcc P (2*P) := by rw [Set.uIcc_of_le order]; exact fun hh => h.not_ge hh.1
  rw [integral_congr (g := fun x => P^3*x^(-3:ℝ)) (by
    intro x hx
    rw [Set.uIcc_of_le order] at hx
    have xp := h.trans_le hx.1
    dsimp only [lowPositive]
    rw [div_pow, show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, rpow_neg xp.le, rpow_natCast, div_eq_mul_inv])]
  rw [integral_const_mul, integral_rpow (Or.inr ⟨by norm_num,nz⟩)]
  norm_num
  field_simp
  ring

private theorem high_integral (P : ℝ) (h : 0 < P) :
    (∫ x in P..2*P, highNegative P x) = (15/32)*P := by
  simp_rw [highNegative, div_pow]
  rw [integral_div, integral_pow]
  norm_num
  field_simp
  ring

private theorem phase_integrals (P : ℝ) (h : 0 < P) :
    (∫ x in P..2*P, lowPositive P x) ≤ (3/8)*P ∧
    (∫ x in P..2*P, highPositive P x) ≤ (3/8)*P ∧
    (∫ x in P..2*P, lowNegative P x) ≤ (15/32)*P ∧
    (∫ x in P..2*P, highNegative P x) ≤ (15/32)*P := by
  refine ⟨(low_integral P h).le, ?_, ?_, (high_integral P h).le⟩
  · simp_rw [highPositive]
    rw [integral_div, integral_id]
    apply le_of_eq
    field_simp
    ring
  · have eq (x : ℝ) : lowNegative P x = (P/2)*x⁻¹ := by
      unfold lowNegative
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    simp_rw [eq]
    rw [integral_const_mul, integral_inv_of_pos h (by positivity), show 2*P/P = 2 by field_simp]
    apply (mul_le_mul_of_nonneg_left (by linarith only [log_two_lt_d9] : log 2 ≤ 15/16)
      (by positivity : 0 ≤ P/2)).trans_eq
    ring

/-- The true prime populations bound both separated positive moments by
0.377 and both negative moments by 0.470 of the ordinary density. -/
theorem phase_norms (theta : Theta4) {i : ℕ} (hi : 47 ≤ i) {D : Finset ℕ}
    (box : D ⊆ Ico (2^i) (2*2^i)) (prime : ∀ d ∈ D, d.Prime) :
    let P := (2:ℝ)^i
    let rho := 1.001/(0.69*(i:ℝ))
    (∑ d ∈ D, lowPositive P d) ≤ 0.377*rho*P ∧
    (∑ d ∈ D, highPositive P d) ≤ 0.377*rho*P ∧
    (∑ d ∈ D, lowNegative P d) ≤ 0.470*rho*P ∧
    (∑ d ∈ D, highNegative P d) ≤ 0.470*rho*P := by
  intro P rho
  have pp : 0 < P := by dsimp [P]; positivity
  have pbig : (1024:ℝ) ≤ P := le_trans (by norm_num : (1024:ℝ) ≤ 2^47)
    (pow_le_pow_right₀ (by norm_num) hi)
  have ip : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
  have den : 0 < (0.69:ℝ)*(i:ℝ) := by positivity
  have norm (f : ℝ → ℝ) (a b : ℝ)
      (range : ∀ x ∈ Set.Icc P (2*P), 0 ≤ f x ∧ f x ≤ 1)
      (mono : MonotoneOn f (Set.Icc P (2*P)) ∨ AntitoneOn f (Set.Icc P (2*P)))
      (moment : (∫ x in P..2*P, f x) ≤ a*P)
      (slack : a*P+1+4*P*(151.3/31^4) ≤ b*1.001*P) :
      (∑ d ∈ D, f d) ≤ b*rho*P := by
    calc
      _ ≤ ((∫ x in P..2*P, f x)+1+4*P*(151.3/31^4))/(0.69*(i:ℝ)) :=
        mono_bound hi theta box prime f range mono
      _ ≤ (b*1.001*P)/(0.69*(i:ℝ)) :=
        div_le_div_of_nonneg_right (by linarith only [moment,slack]) den.le
      _ = _ := by unfold rho; ring
  obtain ⟨a,b,c,d⟩ := phase_integrals P pp
  have posSlack : (3/8:ℝ)*P+1+4*P*(151.3/31^4) ≤ 0.377*1.001*P := by linarith only [pbig]
  have negSlack : (15/32:ℝ)*P+1+4*P*(151.3/31^4) ≤ 0.470*1.001*P := by linarith only [pbig]
  have within {x : ℝ} (hx : x ∈ Set.Icc P (2*P)) : 0 < x := pp.trans_le hx.1
  refine ⟨norm _ _ _ ?_ ?_ a posSlack, norm _ _ _ ?_ ?_ b posSlack,
    norm _ _ _ ?_ ?_ c negSlack, norm _ _ _ ?_ ?_ d negSlack⟩
  · intro x hx
    have xp := within hx
    exact ⟨by unfold lowPositive; positivity,
      by unfold lowPositive; simpa only [one_pow] using
        (pow_le_pow_left₀ (div_nonneg pp.le xp.le) ((div_le_one xp).mpr hx.1) 3)⟩
  · right
    intro x hx y hy xy
    exact pow_le_pow_left₀ (div_nonneg pp.le (within hy).le)
      (div_le_div_of_nonneg_left pp.le (within hx) xy) 3
  · intro x hx
    have := within hx
    exact ⟨by unfold highPositive; positivity, (div_le_one (by positivity)).mpr (by linarith [hx.2])⟩
  · left
    intro x hx y hy xy
    exact div_le_div_of_nonneg_right xy (by positivity)
  · intro x hx
    have xp := within hx
    exact ⟨by unfold lowNegative; positivity, (div_le_one (by positivity)).mpr (by linarith [hx.1])⟩
  · right
    intro x hx y hy xy
    exact div_le_div_of_nonneg_left pp.le (by have := within hx; positivity) (by linarith)
  · intro x hx
    have xp := within hx
    exact ⟨by unfold highNegative; positivity,
      by unfold highNegative; simpa only [one_pow] using
        (pow_le_pow_left₀ (div_nonneg xp.le (by positivity)) ((div_le_one (by positivity)).mpr hx.2) 3)⟩
  · left
    intro x hx y hy xy
    exact pow_le_pow_left₀ (div_nonneg (within hx).le (by positivity))
      (div_le_div_of_nonneg_right xy (by positivity)) 3

end

end OppermannP2.AdaptivePairPrimeMoments
