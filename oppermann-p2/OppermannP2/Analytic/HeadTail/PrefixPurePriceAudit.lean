import OppermannP2.Analytic.HeadTail.ScoreSievePrefixPointwiseMomentsExperiment

/-! Pure marked boxes need only a homogeneous diagonal price. Interpolating
the two output prices at the elementary fixed crossover makes the diagonal
exactly the half power of the marked degree. -/

namespace OppermannP2.PrefixPurePrice
open Real Finset
open ScoreSievePrefixPointwiseMomentsExperiment
open ScoreSievePrefixFourierKernelExperiment
open ScoreSieveFrequencyBoxExperiment

noncomputable section

private theorem sqrt_le_scaled {Q : ℝ} (hq : (1/2:ℝ) ≤ Q) :
    (Q^(1/2:ℝ)) ≤ 1.5*Q := by
  have q0 : 0 ≤ Q := by linarith
  rw [←sqrt_eq_rpow]
  apply (sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  nlinarith only [mul_nonneg q0 (sub_nonneg.mpr hq),q0]

/-- The simpler pure-box diagonal price is homogeneous in Q. It is
sufficient to use the same existing rectangle theorem with its two
already proved upper bounds. -/
theorem min_prices_homogeneous {M N : ℕ} {X E rho Q : ℝ}
    (q0 : 0 < Q) (rho0 : 0 ≤ rho) :
    min (uniformPrice M N X E rho Q) (smallPrice M N X E rho Q) ≤
      10.05 * (diagonal M N E * Q) + 26 * (inverse M N X E rho * Q) +
        34 * (positive M N X E rho * Q^(5/4:ℝ)) := by
  have D : 0 ≤ diagonal M N E := by unfold diagonal; positivity
  have U : 0 ≤ inverse M N X E rho := by unfold inverse; positivity
  have P : 0 ≤ positive M N X E rho := by unfold positive; positivity
  by_cases hi : (1/2:ℝ) ≤ Q
  · apply (min_le_left _ _).trans
    unfold uniformPrice
    have a := mul_le_mul_of_nonneg_left (sqrt_le_scaled hi) D
    have b := mul_nonneg U q0.le
    have c := mul_nonneg P (rpow_nonneg q0.le (5/4:ℝ))
    linarith only [a,b,c,mul_nonneg D q0.le]
  · apply (min_le_right _ _).trans
    unfold smallPrice
    have low : Q ≤ 1/2 := le_of_not_ge hi
    have sq : Q^2 ≤ Q/2 := by nlinarith only [mul_nonneg q0.le (sub_nonneg.mpr low)]
    have qq : Q^2 ≤ Q^(5/4:ℝ) := by
      rw [←rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge q0 (by linarith) (by norm_num)
    have a := mul_le_mul_of_nonneg_left sq D
    have sqQ : Q^2 ≤ Q := sq.trans (by linarith only [q0])
    have b := mul_le_mul_of_nonneg_left sqQ U
    have c := mul_le_mul_of_nonneg_left qq P
    linarith only [a,b,c]

/-- After homogenization, the pure diagonal costs the square root of
the marked degree M²N. -/
theorem pure_diagonal_physical {M N : ℕ} (mp : 0<M) (np : 0<N)
    {eta y : ℝ} (eta0 : 0≤eta) (yp : 0<y) :
    diagonal M N (eta^2/M)*((M:ℝ)*N/y) =
      eta*sqrt (2*(4+log (N:ℝ)/2))*(M:ℝ)*sqrt N/y := by
  let Q : ℝ := (M:ℝ)*N/y
  have m : (0:ℝ) < M := by exact_mod_cast mp
  have n : (0:ℝ) < N := by exact_mod_cast np
  have qp : 0 < Q := by dsimp [Q]; positivity
  have factor : (Q^(1/2:ℝ))*(Q^(1/2:ℝ)) = Q := by rw [←rpow_add qp]; norm_num
  change diagonal M N (eta^2/M)*Q = _
  rw [←factor,←mul_assoc]
  change (diagonal M N (eta^2/M)*((M:ℝ)*N/y)^(1/2:ℝ))*Q^(1/2:ℝ) = _
  rw [diagonal_moment mp np eta0 yp,←sqrt_eq_rpow]
  have split : Q = (M:ℝ)/y*N := by dsimp [Q]; ring
  rw [split,sqrt_mul (by positivity : 0≤(M:ℝ)/y)]
  calc
    _ = eta*sqrt (2*(4+log (N:ℝ)/2))*(sqrt ((M:ℝ)/y))^2*sqrt N := by ring
    _ = _ := by rw [sq_sqrt (by positivity : 0≤(M:ℝ)/y)]; ring

theorem price_physical {M N : ℕ} (mp : 0<M) (np : 0<N) {X eta y rho : ℝ}
    (xp : 0<X) (eta0 : 0≤eta) (yp : 0<y) (rho0 : 0≤rho) :
    let Q := (M:ℝ)*N/y
    min (uniformPrice M N X (eta^2/M) rho Q) (smallPrice M N X (eta^2/M) rho Q) ≤
      10.05*(eta*sqrt (2*(4+log (N:ℝ)/2))*(M:ℝ)*sqrt N/y) +
      26*(eta*rho*sqrt (16*sqrt 8)*(M:ℝ)^(5/4:ℝ)*(N:ℝ)^(3/2:ℝ)/(y*X^(1/4:ℝ))) +
      34*(eta*rho*sqrt (32*sqrt 2)*X^(1/4:ℝ)*(M:ℝ)^(1/2:ℝ)*N/y^(5/4:ℝ)) := by
  intro Q
  have qp : 0<Q := by
    have m : (0:ℝ)<M := by exact_mod_cast mp
    have n : (0:ℝ)<N := by exact_mod_cast np
    dsimp [Q]
    positivity
  have bound := min_prices_homogeneous (M:=M) (N:=N) (X:=X) (E:=eta^2/M) qp rho0
  dsimp [Q] at bound
  rwa [pure_diagonal_physical mp np eta0 yp,inverse_moment mp np xp eta0 yp,
    positive_moment mp np xp eta0 yp] at bound

private theorem two_sum (n : ℕ) : (∑ k ∈ range n,(2:ℝ)^k) = (2:ℝ)^n-1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,pow_succ]; ring

private theorem long_geometric (I : Finset ℕ) {u b : ℝ}
    (cap : ∀ i∈I,(i:ℝ)≤u) :
    (∑ i ∈ I,(2:ℝ)^((i:ℝ)+b)) ≤ 2*(2:ℝ)^(u+b) := by
  by_cases empty : I = ∅
  · simp [empty, rpow_nonneg]
  have u0 : 0≤u := by
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
    exact (Nat.cast_nonneg _).trans (cap i hi)
  let R := ⌊u⌋₊+1
  have subset : I⊆range R := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (cap i hi)))
  calc
    _ = (2:ℝ)^b * ∑ i∈I,(2:ℝ)^i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_natCast,mul_comm]
    _ ≤ (2:ℝ)^b * ((2:ℝ)^R-1) := by
      rw [←two_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg subset
        (fun i _ _ => by positivity)) (by positivity)
    _ ≤ (2:ℝ)^b * (2:ℝ)^(u+1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hR : (R:ℝ)≤u+1 := by
        dsimp [R]
        push_cast
        exact add_le_add (Nat.floor_le u0) le_rfl
      rw [←rpow_natCast]
      exact (sub_le_self _ zero_le_one).trans (rpow_le_rpow_of_exponent_le (by norm_num) hR)
    _ = _ := by
      rw [←rpow_add (by norm_num : (0:ℝ)<2),show b+(u+1) = u+b+1 by ring,
        rpow_add_one (by norm_num : (2:ℝ)≠0),mul_comm]

/-- Only a one-dimensional geometric sum and the count of possible
short heights are needed for the pure diagonal. -/
theorem marked_degree_moment (T : Finset (ℕ×ℕ)) {B U : ℝ} (u0 : 0 ≤ U)
    (degree : ∀ k∈T,2*(k.1:ℝ)+(k.2:ℝ)≤2*B)
    (short : ∀ k∈T,(k.2:ℝ)≤U) :
    (∑ k∈T,(2:ℝ)^((k.1:ℝ)+(k.2:ℝ)/2)) ≤ 2*(U+1)*(2:ℝ)^B := by
  let JS := range (⌊U⌋₊+1)
  have into : ∀ k∈T,k.2∈JS := fun k hk =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (short k hk)))
  have each (j : ℕ) :
      (∑ k∈T.filter (fun k => k.2=j),(2:ℝ)^((k.1:ℝ)+(k.2:ℝ)/2)) ≤
        2*(2:ℝ)^B := by
    let F := T.filter (fun k => k.2=j)
    let I := F.image Prod.fst
    have inj : Set.InjOn Prod.fst (↑F : Set (ℕ×ℕ)) := by
      intro k hk l hl same
      exact Prod.ext same ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm)
    have eq :
        (∑ k∈F,(2:ℝ)^((k.1:ℝ)+(k.2:ℝ)/2)) =
          ∑ i∈I,(2:ℝ)^((i:ℝ)+(j:ℝ)/2) := by
      rw [show I=F.image Prod.fst from rfl,sum_image inj]
      apply sum_congr rfl
      intro k hk
      rw [(mem_filter.mp hk).2]
    change (∑ k∈F, _) ≤ _
    rw [eq]
    have leI (i : ℕ) (hi : i∈I) : (i:ℝ)≤B-(j:ℝ)/2 := by
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      have d := degree k (mem_filter.mp hk).1
      rw [(mem_filter.mp hk).2] at d
      linarith only [d]
    simpa only [sub_add_cancel] using (long_geometric I leI (b:=(j:ℝ)/2))
  have card : (JS.card:ℝ) ≤ U+1 := by
    simp only [JS,card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le u0) le_rfl
  calc
    _ = ∑ j∈JS,∑ k∈T.filter (fun k => k.2=j),(2:ℝ)^((k.1:ℝ)+(k.2:ℝ)/2) :=
      (sum_fiberwise_of_maps_to into _).symm
    _ ≤ ∑ j∈JS,2*(2:ℝ)^B := sum_le_sum fun j _=>each j
    _ = (JS.card:ℝ)*(2*(2:ℝ)^B) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq (by ring)

#print axioms min_prices_homogeneous
#print axioms price_physical
#print axioms marked_degree_moment

end
end OppermannP2.PrefixPurePrice
