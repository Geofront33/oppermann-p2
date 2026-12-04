import OppermannP2.Analytic.BrunLagWeights
import OppermannP2.Analytic.PrimeMass
import LegendreP2.DyadicSquarefree

/-! Fourier coefficient norms from local counts. The same layer-set
argument applies to squarefree moduli and to primes. -/

namespace OppermannP2.WeightedAxisNorms

open Real Finset intervalIntegral

noncomputable section

def lowSq (P x : ℝ) : ℝ := (P/x)^2
def highSq (P x : ℝ) : ℝ := (x/(2*P))^2
def highLin (P x : ℝ) : ℝ := x/(2*P)

private theorem low_antitone {P : ℝ} (hp : 0 < P) : AntitoneOn (lowSq P) (Set.Icc P (2*P)) := by
  intro x hx y hy xy
  have yp := hp.trans_le hy.1
  exact pow_le_pow_left₀ (by positivity : 0 ≤ P/y)
    (div_le_div_of_nonneg_left hp.le (hp.trans_le hx.1) xy) _

private theorem high_mono {P : ℝ} (hp : 0 < P) : MonotoneOn (highSq P) (Set.Icc P (2*P)) := by
  intro x hx y _ xy
  exact pow_le_pow_left₀ (by have : 0 ≤ x := hp.le.trans hx.1; positivity : 0 ≤ x/(2*P))
    (div_le_div_of_nonneg_right xy (by positivity)) _

private theorem lin_mono {P : ℝ} (hp : 0 ≤ P) : Monotone (highLin P) := by
  intro x y xy
  exact div_le_div_of_nonneg_right xy (by positivity)

private theorem low_integral {P : ℝ} (hp : 0 < P) : (∫ x in P..2*P, lowSq P x) = P/2 := by
  have wide : P ≤ 2*P := by linarith
  have nz : (0:ℝ) ∉ Set.uIcc P (2*P) := by
    rw [Set.uIcc_of_le wide]
    exact fun h => hp.not_ge h.1
  rw [integral_congr (g := fun x => P^2*x^(-2:ℝ)) (by
    intro x hx
    rw [Set.uIcc_of_le wide] at hx
    have xp := hp.trans_le hx.1
    change (P/x)^2 = P^2*x^(-2:ℝ)
    rw [div_pow, show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, rpow_neg xp.le, rpow_natCast, ←div_eq_mul_inv])]
  rw [integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, nz⟩)]
  rw [show (-2:ℝ)+1 = -1 by norm_num, rpow_neg (by positivity), rpow_neg hp.le, rpow_one, rpow_one]
  field_simp [hp.ne']
  ring

private theorem high_integral {P : ℝ} (hp : 0 < P) : (∫ x in P..2*P, highSq P x) = (7/12)*P := by
  simp_rw [highSq, div_pow]
  rw [integral_div, integral_pow]
  norm_num
  field_simp [hp.ne']
  ring

private theorem lin_integral {P : ℝ} (hp : 0 < P) : (∫ x in P..2*P, highLin P x) = (3/4)*P := by
  simp_rw [highLin]
  rw [integral_div, integral_id]
  field_simp [hp.ne']
  ring

private theorem finite_norm_sums {P : ℕ} (hp : 0 < P) :
    let box := Icc P (2*P-1)
    (∑ x ∈ box, lowSq P x) ≤ (P:ℝ)/2+1 ∧
    (∑ x ∈ box, highSq P x) ≤ (7/12)*(P:ℝ) ∧
    (∑ x ∈ box, highLin P x) ≤ (3/4)*(P:ℝ) := by
  let B := Ico P (2*P)
  have equivalence : Icc P (2*P-1) = B := by ext x; unfold B; simp only [mem_Ico,mem_Icc]; omega
  intro box
  dsimp only [box]
  rw [equivalence]
  have pr : (0:ℝ) < P := Nat.cast_pos.mpr hp
  have left : P ≤ 2*P := by omega
  have endpoint : ((2*P:ℕ):ℝ) = 2*(P:ℝ) := by push_cast; rfl
  have lowAnti : AntitoneOn (lowSq (P:ℝ)) (Set.Icc (P:ℝ) ((2*P:ℕ):ℝ)) :=
    endpoint ▸ low_antitone pr
  have highMono : MonotoneOn (highSq (P:ℝ)) (Set.Icc (P:ℝ) ((2*P:ℕ):ℝ)) :=
    endpoint ▸ high_mono pr
  have down := lowAnti.sum_le_integral_Ico left
  have up := highMono.sum_le_integral_Ico left
  have linMono : MonotoneOn (highLin (P:ℝ)) (Set.Icc (P:ℝ) ((2*P:ℕ):ℝ)) :=
    (lin_mono pr.le).monotoneOn _
  have lin := linMono.sum_le_integral_Ico left
  rw [endpoint,low_integral pr] at down
  rw [endpoint,high_integral pr] at up
  rw [endpoint,lin_integral pr] at lin
  refine ⟨?_,up,lin⟩
  let f (x : ℕ) := lowSq (P:ℝ) x
  have telescoping : (∑ x ∈ B, (f x - f (x+1))) = f P - f (2*P) := by
    rw [show B = Ico P (2*P) from rfl, sum_Ico_eq_sub _ left]
    simp only [← neg_sub (f (_+1)) (f _), sum_neg_distrib, sum_range_sub]
    ring
  rw [sum_sub_distrib] at telescoping
  have ini : f P = 1 := by simp [f,lowSq,pr.ne']
  have tail : 0 ≤ f (2*P) := sq_nonneg _
  change (∑ x ∈ B, f (x+1)) ≤ _ at down
  change (∑ x ∈ B, f x) ≤ _
  linarith only [telescoping,ini,tail,down]

/-- Each admissible contiguous-count bound yields three exact weighted
upper bounds on a binary block. -/
theorem of_counts {P : ℕ} (hp : 0 < P) {D : Finset ℕ} (subset : D ⊆ Ico P (2*P))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (count : ∀ a b, P ≤ a → a ≤ b → b ≤ 2*P-1 →
      ((D ∩ Icc a b).card:ℝ) ≤ α*(Icc a b).card + β) :
    ((∑ d ∈ D, lowSq P d) ≤ α*((P:ℝ)/2+1)+β) ∧
    ((∑ d ∈ D, highSq P d) ≤ α*((7/12)*(P:ℝ))+β) ∧
    ((∑ d ∈ D, highLin P d) ≤ α*((3/4)*(P:ℝ))+β) := by
  let J := Icc P (2*P-1)
  have hJ : D ⊆ J := by
    intro d hd
    obtain ⟨l,u⟩ := mem_Ico.mp (subset hd)
    exact mem_Icc.mpr ⟨l,by omega⟩
  have pr : (0:ℝ) < P := Nat.cast_pos.mpr hp
  have box {d : ℕ} (hd : d ∈ J) : (d:ℝ) ∈ Set.Icc (P:ℝ) (2*P) := by
    obtain ⟨l,u⟩ := mem_Icc.mp hd
    exact ⟨by exact_mod_cast l, by exact_mod_cast (show d≤2*P by omega)⟩
  obtain ⟨lo,hi,lin⟩ := finite_norm_sums hp
  have lp : (P:ℝ) ∈ Set.Icc (P:ℝ) (2*(P:ℝ)) := ⟨le_rfl,by linarith⟩
  have rp : 2*(P:ℝ) ∈ Set.Icc (P:ℝ) (2*(P:ℝ)) := ⟨by linarith,le_rfl⟩
  have low := BrunLag.weighted_count_interval_le (lo := P) (hi := 2*P-1) D
    (fun d => lowSq (P:ℝ) d) hJ (M := 1) hβ (by norm_num)
    (fun d hd => ⟨sq_nonneg _, by
      have m := low_antitone pr lp (box hd) (box hd).1
      simpa [lowSq,pr.ne'] using m⟩)
    (fun {i j k} hi hk hij hjk => (min_le_right _ _).trans (low_antitone pr
      (box (mem_Icc.mpr ⟨hi.trans hij,hjk.trans hk⟩))
      (box (mem_Icc.mpr ⟨hi.trans (hij.trans hjk),hk⟩)) (Nat.cast_le.mpr hjk))) count
  have high := BrunLag.weighted_count_interval_le (lo := P) (hi := 2*P-1) D
    (fun d => highSq (P:ℝ) d) hJ (M := 1) hβ (by norm_num)
    (fun d hd => ⟨sq_nonneg _, by
      have m := high_mono pr (box hd) rp (box hd).2
      simpa [highSq,pr.ne'] using m⟩)
    (fun {i j k} hi hk hij hjk => (min_le_left _ _).trans (high_mono pr
      (box (mem_Icc.mpr ⟨hi,hij.trans (hjk.trans hk)⟩))
      (box (mem_Icc.mpr ⟨hi.trans hij,hjk.trans hk⟩)) (Nat.cast_le.mpr hij))) count
  have linear := BrunLag.weighted_count_interval_le (lo := P) (hi := 2*P-1) D
    (fun d => highLin (P:ℝ) d) hJ (M := 1) hβ (by norm_num)
    (fun d hd => ⟨by unfold highLin; positivity,
      (div_le_one (by positivity)).mpr (box hd).2⟩)
    (fun {_ _ _} _ _ hij _ => (min_le_left _ _).trans (lin_mono pr.le (Nat.cast_le.mpr hij))) count
  exact ⟨low.trans (by rw [mul_one]; gcongr), high.trans (by rw [mul_one]; gcongr),
    linear.trans (by rw [mul_one]; gcongr)⟩

/-- The actual squared Fourier coefficients for each sign on a squarefree
axis cost at most 0.365 times its binary length. -/
theorem squarefree_norms {P : ℕ} (hP : 32768 ≤ P) {D : Finset ℕ}
    (subset : D ⊆ Ico P (2*P)) (sq : ∀ d ∈ D, Squarefree d) :
    (∑ d ∈ D, lowSq P d) ≤ 0.365*(P:ℝ) ∧ (∑ d ∈ D, highSq P d) ≤ 0.365*(P:ℝ) := by
  have count (a b : ℕ) (_ : P≤a) (ab : a≤b) (_ : b≤2*P-1) :
      ((D ∩ Icc a b).card:ℝ) ≤ 0.622*(Icc a b).card+32 := by
    have h := LegendreP2.DyadicSquarefree.squarefree_interval (a := (a:ℝ)) (b := ((b+1:ℕ):ℝ))
      (by positivity) (Nat.cast_le.mpr (by omega))
    rw [Nat.ceil_natCast,Nat.ceil_natCast] at h
    have sub : D ∩ Icc a b ⊆ (Ico a (b+1)).filter Squarefree := by
      intro d hd
      obtain ⟨mem, range⟩ := mem_inter.mp hd
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Icc.mp range).1,by have := (mem_Icc.mp range).2; omega⟩,sq d mem⟩
    have bound : (b:ℝ)+1-a = ((Icc a b).card:ℝ) := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega : a≤b+1)]
      push_cast
      rfl
    rw [Nat.cast_add,Nat.cast_one,bound] at h
    exact (Nat.cast_le.mpr (card_le_card sub)).trans h
  obtain ⟨a,b,_⟩ := of_counts (by omega) subset (by norm_num) (by norm_num) count
  have pr : (32768:ℝ) ≤ P := by exact_mod_cast hP
  exact ⟨a.trans (by linarith [pr]), b.trans (by linarith [pr])⟩


open LegendreP2.DyadicPrimeMass (Theta4)

private abbrev eta : ℝ := 151.3/(31:ℝ)^4

/-- An affine count over every contiguous subinterval of a binary prime bin.
The additive endpoint error suffices for the layer-set weight argument. -/
theorem prime_local_count (theta : Theta4) {i : ℕ} (hi : 47 ≤ i)
    {D : Finset ℕ} (prime : ∀ d ∈ D, d.Prime)
    {a b : ℕ} (ha : 2^i ≤ a) (hab : a ≤ b) (hb : b ≤ 2*2^i-1) :
    ((D ∩ Icc a b).card:ℝ) ≤ (1/(0.69*(i:ℝ)))*(Icc a b).card +
      4*((2^i:ℕ):ℝ)*eta/(0.69*(i:ℝ)) := by
  let P := (2:ℕ)^i
  let R := ((Icc a b).filter Nat.Prime)
  let c := (0.69:ℝ)*(i:ℝ)
  have ac : P ≤ a := ha
  have bc : b ≤ 2*P := by dsimp [P] at *; omega
  have pp : 0<P := by dsimp [P]; positivity
  have pr : 0<(P:ℝ) := Nat.cast_pos.mpr pp
  have iz : (0:ℝ) < i := Nat.cast_pos.mpr (by omega)
  have cp : 0<c := by dsimp [c]; positivity
  have lower : 2^46 ≤ a-1 := by
    have h := (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hi).trans ha
    omega
  have log_min {x : ℕ} (hx : 2^46 ≤ x) : 31 ≤ log (x:ℝ) := by
    have h := log_le_log (by norm_num : (0:ℝ)<((2^46:ℕ):ℝ)) (Nat.cast_le.mpr hx)
    have big : (31:ℝ) ≤ log (((2:ℕ)^46):ℕ) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
      norm_num
      linarith only [Real.log_two_gt_d9]
    exact big.trans h
  have bounded {x : ℕ} (hx : 2^46 ≤ x) :
      |Chebyshev.theta (x:ℝ) - x| ≤ (x:ℝ)*eta := by
    have two : (2:ℝ) ≤ x := by exact_mod_cast ((by decide : (2:ℕ)≤2^46).trans hx)
    have original := theta x two
    refine original.trans ?_
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤31) (log_min hx) 4
    exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) p).trans_eq (by unfold eta; ring)
  have mass : ∑ p ∈ R, log p = Chebyshev.theta (b:ℝ)-Chebyshev.theta ((a-1:ℕ):ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast]
    have sub : (Icc 0 (a-1)).filter Nat.Prime ⊆ (Icc 0 b).filter Nat.Prime := by
      intro p hp
      obtain ⟨hp,prime⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by have := (mem_Icc.mp hp).2; omega⟩,prime⟩
    rw [← sum_sdiff_eq_sub sub]
    congr 1
    ext p
    have ap : 0<a := (by decide : (0:ℕ)<2^46).trans_le (lower.trans (Nat.sub_le _ _))
    by_cases primeP : p.Prime
    · simp [R,primeP,mem_Icc]
      omega
    · simp [R,primeP]
  have thetaDiff : Chebyshev.theta (b:ℝ)-Chebyshev.theta ((a-1:ℕ):ℝ) ≤
      ((Icc a b).card:ℝ)+4*(P:ℝ)*eta := by
    have a0 : 1 ≤ a := by omega
    have first := (abs_le.mp (bounded lower)).1
    have last := (abs_le.mp (bounded (lower.trans ((Nat.sub_le _ _).trans hab)))).2
    have size : ((Icc a b).card:ℝ) = (b:ℝ)-((a-1:ℕ):ℝ) := by
      rw [Nat.card_Icc,Nat.cast_sub (by omega : a≤b+1),Nat.cast_sub a0]
      push_cast
      ring
    have aR : ((a-1:ℕ):ℝ) ≤ 2*(P:ℝ) := by exact_mod_cast ((Nat.sub_le _ _).trans (hab.trans bc))
    have bR : (b:ℝ) ≤ 2*(P:ℝ) := by exact_mod_cast bc
    have eR : 0 ≤ eta := by unfold eta; positivity
    rw [size]
    linarith only [first,last,mul_le_mul_of_nonneg_right aR eR,mul_le_mul_of_nonneg_right bR eR]
  have density : (R.card:ℝ)*c ≤ ∑ p∈R, log p := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    have lb : P ≤ p := ac.trans (mem_Icc.mp (mem_filter.mp hp).1).1
    have lo : c ≤ log (P:ℝ) := by
      unfold c P
      rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_comm (0.69:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
    exact lo.trans (log_le_log pr (Nat.cast_le.mpr lb))
  have ns : D ∩ Icc a b ⊆ R := fun p hp =>
    let h := mem_inter.mp hp
    mem_filter.mpr ⟨h.2,prime p h.1⟩
  have outcome := (le_div_iff₀ cp).mpr (density.trans (mass.symm ▸ thetaDiff))
  exact (Nat.cast_le.mpr (card_le_card ns)).trans (outcome.trans_eq (by unfold c; ring))

/-- Both squared prime-axis coefficients are at most 0.59 of the density
word. The high coefficient without its square costs at most 0.76. -/
theorem prime_norms (theta : Theta4) {i : ℕ} (hi : 47 ≤ i) {D : Finset ℕ}
    (subset : D ⊆ Ico (2^i) (2*2^i)) (prime : ∀ d ∈ D, d.Prime) :
    let P := (2:ℕ)^i
    let rho := 1.001/(0.69*(i:ℝ))
    (∑ d ∈ D, lowSq P d) ≤ 0.59*rho*(P:ℝ) ∧
    (∑ d ∈ D, highSq P d) ≤ 0.59*rho*(P:ℝ) ∧
    (∑ d ∈ D, highLin P d) ≤ 0.76*rho*(P:ℝ) := by
  intro P rho
  have pp : 0 < P := by dsimp [P]; positivity
  let c := (0.69:ℝ)*(i:ℝ)
  have iz : (0:ℝ) < i := Nat.cast_pos.mpr (by omega)
  have cp : 0<c := by dsimp [c]; positivity
  have pLarge : (128:ℝ) ≤ P := by
    exact_mod_cast (show 128 ≤ (2:ℕ)^i from (by decide : 128≤2^47).trans (Nat.pow_le_pow_right (by decide) hi))
  obtain ⟨lo,up,lin⟩ := of_counts pp subset (α := 1/c) (β := 4*(P:ℝ)*eta/c)
    (by positivity) (by unfold eta; positivity)
    (fun _ _ ha hab hb => prime_local_count theta hi prime ha hab hb)
  refine ⟨lo.trans ?_, up.trans ?_, lin.trans ?_⟩ <;>
    dsimp only [rho] <;>
    change _ ≤ _ * (1.001/c) * (P:ℝ) <;>
    apply (mul_le_mul_iff_of_pos_right cp).mp <;>
    field_simp [cp.ne'] <;>
    linarith only [pLarge]
end
end OppermannP2.WeightedAxisNorms
