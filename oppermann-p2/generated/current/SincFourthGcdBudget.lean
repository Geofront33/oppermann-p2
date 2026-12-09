import SincFourthGcdMoment

/-! Uniform logarithmic and cubic budgets for the fourth-power gcd
moment. The left endpoint of the dyadic odd box is even. -/

namespace OppermannP2.SincFourthGcdBudget

open Real Finset SincFourthGcdMoment

noncomputable section

def clip (L : ℝ) (d : ℕ) : ℝ := min 1 (((d:ℝ)/L)^3)

def gcdMoment (S : Finset ℕ) (L : ℝ) : ℝ :=
  ∑ ab ∈ S ×ˢ S, pairTerm (clip L) ab

private theorem odd_box_cover (S : Finset ℕ) {P : ℕ}
    (short : ∀ d ∈ S, 2*P ≤ d ∧ d < 4*P ∧ Odd d) :
    ∃ emb : ℕ ↪ ℕ, (∀ j, emb j=2*P+2*j+1) ∧ S ⊆ (range P).map emb := by
  let emb : ℕ ↪ ℕ := ⟨fun j => 2*P+2*j+1, by
    intro j k eq
    change 2*P+2*j+1 = 2*P+2*k+1 at eq
    omega⟩
  refine ⟨emb,fun _ => rfl,?_⟩
  intro d hd
  obtain ⟨lo,hi,odd⟩ := short d hd
  obtain ⟨u,eq⟩ := odd
  refine mem_map.mpr ⟨u-P,mem_range.mpr (by omega),?_⟩
  change 2*P+2*(u-P)+1 = d
  omega

private theorem reciprocal_midpoint {x : ℝ} (hx : 1 < x) :
    1/x ≤ (log (x+1)-log (x-1))/2 := by
  have xp : 0 < x := by linarith only [hx]
  have p : 1/x < 1 := (div_lt_iff₀ xp).mpr (by linarith only [hx])
  have series := sum_range_le_log_div (x:=1/x) (by positivity) p 1
  norm_num [sum_range_succ] at series
  have ratio : (1+x⁻¹)/(1-x⁻¹) = (x+1)/(x-1) := by
    have denom : 1-1/x ≠ 0 := (sub_pos.mpr p).ne'
    field_simp [xp.ne', (sub_pos.mpr hx).ne', denom]
  rw [ratio, log_div (by positivity : (x+1) ≠ 0) (sub_pos.mpr hx).ne'] at series
  rw [one_div]
  linarith only [series]

theorem odd_box_harmonic (S : Finset ℕ) {N : ℕ} (np : 0 < N) (even : Even N)
    (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) :
    (∑ d ∈ S, (1:ℝ)/d) ≤ log 2/2 := by
  obtain ⟨P, hp⟩ := even
  have eq : N=2*P := by omega
  have pp : 0 < P := by omega
  clear hp
  subst N
  obtain ⟨emb, read, cover⟩ := odd_box_cover S (fun d hd => by
    obtain ⟨lo,hi,odd⟩ := short d hd
    exact ⟨lo,by omega,odd⟩)
  have majorant := sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (1:ℝ)/d)
    cover (fun _ _ _ => by positivity)
  rw [sum_map] at majorant
  simp only [read, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at majorant
  let x (j : ℕ) : ℝ := 2*(P:ℝ)+2*(j:ℝ)
  have each (j : ℕ) :
      1/(x j+1) ≤ (log (x (j+1))-log (x j))/2 := by
    have pos : 1 < x j+1 := by
      have pR : 0 < (P:ℝ) := by exact_mod_cast pp
      dsimp [x]
      linarith only [pR,Nat.cast_nonneg (α:=ℝ) j]
    have step := reciprocal_midpoint pos
    have eq₁ : x j+1+1 = x (j+1) := by dsimp [x]; push_cast; ring
    have eq₂ : x j+1-1 = x j := by ring
    rwa [eq₁,eq₂] at step
  have summed := sum_le_sum (s:=range P) (fun j _ => each j)
  have telescope : (∑ j ∈ range P, (log (x (j+1))-log (x j))/2) = log 2/2 := by
    rw [← sum_div, sum_range_sub (fun j => log (x j))]
    have pR : 0 < (P:ℝ) := by exact_mod_cast pp
    have x0 : x 0 = 2*(P:ℝ) := by simp [x]
    have xP : x P = 2*(2*(P:ℝ)) := by dsimp [x]; ring
    rw [x0,xP,log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : 2*(P:ℝ) ≠ 0)]
    ring
  exact majorant.trans (summed.trans_eq telescope)

theorem odd_box_square_sum (S : Finset ℕ) {N : ℕ} (even : Even N)
    (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) :
    (∑ d ∈ S, (d:ℝ)^2) ≤ (7/6)*(N:ℝ)^3 := by
  obtain ⟨P, hp⟩ := even
  have eq : N=2*P := by omega
  clear hp
  subst N
  obtain ⟨emb, read, cover⟩ := odd_box_cover S (fun d hd => by
    obtain ⟨lo,hi,odd⟩ := short d hd
    exact ⟨lo,by omega,odd⟩)
  have majorant := sum_le_sum_of_subset_of_nonneg (f:=fun d : ℕ => (d:ℝ)^2)
    cover (fun _ _ _ => by positivity)
  rw [sum_map] at majorant
  simp only [read, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at majorant
  let x (j : ℕ) : ℝ := 2*(P:ℝ)+2*(j:ℝ)
  have each (j : ℕ) : (x j+1)^2 ≤ ((x (j+1))^3-(x j)^3)/6 := by
    have eq : x (j+1) = x j+2 := by dsimp [x]; push_cast; ring
    rw [eq]
    nlinarith
  have summed := sum_le_sum (s:=range P) (fun j _ => each j)
  have telescope : (∑ j ∈ range P, ((x (j+1))^3-(x j)^3)/6) = (7/6)*(↑(2*P:ℕ):ℝ)^3 := by
    rw [← sum_div, sum_range_sub (fun j => (x j)^3)]
    dsimp [x]
    push_cast
    ring
  exact majorant.trans (summed.trans_eq telescope)

private theorem clip_nonneg {L : ℝ} (lp : 0 < L) (d : ℕ) : 0 ≤ clip L d := by
  unfold clip
  exact le_min zero_le_one (by positivity)

private theorem split_moment (S : Finset ℕ) {L : ℝ} (positive : ∀ d ∈ S, 0 < d) :
    gcdMoment S L =
      (∑ d ∈ S, 1/(d:ℝ)*clip L d) + ∑ ab ∈ S.offDiag,pairTerm (clip L) ab := by
  have off : S.offDiag = (S ×ˢ S).filter (fun ab => ¬ab.1=ab.2) := by
    ext ab
    simp only [mem_offDiag,mem_filter,mem_product]
    tauto
  have parts :
      (∑ ab ∈ S.diag,pairTerm (clip L) ab)+(∑ ab ∈ S.offDiag,pairTerm (clip L) ab) = gcdMoment S L := by
    unfold gcdMoment
    rw [S.diag_eq_filter, off, sum_filter_add_sum_filter_not]
  rw [←parts, Finset.diag, sum_map]
  congr 1
  apply sum_congr rfl
  intro d hd
  change pairTerm (clip L) (d,d) = 1/(d:ℝ)*clip L d
  have dp : (d:ℝ) ≠ 0 := by exact_mod_cast (positive d hd).ne'
  unfold pairTerm
  simp only [Nat.gcd_self]
  field_simp

private theorem clip_harmonic {N : ℕ} {L : ℝ} (hL : 128 ≤ L) :
    (∑ d ∈ oddDivisors N, clip L d/(d:ℝ)) ≤
      0.35 + 1/128 + max 0 (log (((2/5:ℝ)*N)/L))/2 := by
  classical
  let D := oddDivisors N
  let small : Finset ℕ := D.filter (fun d : ℕ => (d:ℝ) ≤ L)
  let large : Finset ℕ := D.filter (fun d : ℕ => ¬(d:ℝ) ≤ L)
  have lp : 0 < L := by linarith only [hL]
  have smallMass : (∑ d ∈ small,clip L d/(d:ℝ)) ≤ 0.35 := by
    have each (d : ℕ) (hd : d ∈ small) : clip L d/(d:ℝ) ≤ (d:ℝ)^2/L^3 := by
      have odd := (mem_filter.mp (mem_filter.mp hd).1).2.1
      have dp : (0:ℝ) < d := by exact_mod_cast odd.pos
      calc
        _ ≤ ((d:ℝ)/L)^3/d := div_le_div_of_nonneg_right (min_le_right _ _) dp.le
        _ = _ := by field_simp [dp.ne', lp.ne']
    have cap := sum_squared_le_cube small lp.le (fun d hd => (mem_filter.mp hd).2)
    have stretch : (L+1)/L ≤ 129/128 := by
      rw [add_div,div_self lp.ne']
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 128) hL]
    calc
      _ ≤ ∑ d ∈ small,(d:ℝ)^2/L^3 := sum_le_sum each
      _ ≤ ((L+1)^3/3)/L^3 := by
        rw [←sum_div]
        exact div_le_div_of_nonneg_right cap (by positivity)
      _ = (((L+1)/L)^3)/3 := by rw [div_pow]; ring
      _ ≤ _ :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) stretch 3) (by norm_num)).trans
          (by norm_num)
  have largeMass : (∑ d ∈ large,clip L d/(d:ℝ)) ≤
      1/128 + max 0 (log (((2/5:ℝ)*N)/L))/2 := by
    have shell (d : ℕ) (hd : d ∈ large) : Odd d ∧ L ≤ (d:ℝ) ∧ (d:ℝ) ≤ (2/5:ℝ)*N := by
      obtain ⟨inD,low⟩ := mem_filter.mp hd
      obtain ⟨_,odd,cap⟩ := mem_filter.mp inD
      have cast : 5*(d:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast cap.le
      exact ⟨odd,(lt_of_not_ge low).le,by linarith only [cast]⟩
    calc
      _ ≤ ∑ d ∈ large, (1:ℝ)/d := by
        exact sum_le_sum (fun _ _ => div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
      _ ≤ 1/L + max 0 (log (((2/5:ℝ)*N)/L))/2 := odd_interval_reciprocal large lp shell
      _ ≤ _ := by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 128) hL]
  change (∑ d ∈ D, _) ≤ _
  rw [← sum_filter_add_sum_filter_not D (fun d => (d:ℝ) ≤ L) (fun d => clip L d/(d:ℝ))]
  change (∑ d ∈ small,_) + (∑ d ∈ large,_) ≤ _
  linarith only [smallMass,largeMass]

private theorem gcd_moment_log_of_density (S : Finset ℕ) {N : ℕ} {L density : ℝ}
    (np : 0 < N) (even : Even N) (hL : 128 ≤ L) (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d)
    (densityBound : ((oddDivisors N).card:ℝ)/(N:ℝ) ≤ density) :
    gcdMoment S L ≤ 0.39 + 0.69315*density + 0.061*max 0 (log (((2/5:ℝ)*N)/L)) := by
  let z := max 0 (log (((2/5:ℝ)*N)/L))
  let D := oddDivisors N
  have lp : 0 < L := by linarith only [hL]
  have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have lg : log (2:ℝ) ≤ 0.69315 := by linarith only [log_two_lt_d9]
  have logSq : (log (2:ℝ))^2/4 ≤ 0.12025 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ log0 lg 2) (by norm_num)).trans (by norm_num)
  have n0 : (0:ℝ) < N := by exact_mod_cast np
  have direct : (∑ d ∈ S,1/(d:ℝ)*clip L d) ≤ log 2/2 := by
    refine le_trans ?_ (odd_box_harmonic S np even short)
    apply sum_le_sum
    intro d _
    have cap : clip L d ≤ 1 := min_le_left _ _
    exact (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ (1:ℝ)/d)).trans_eq (mul_one _)
  have count : (∑ d ∈ D,clip L d) ≤ (D.card:ℝ) := by
    simpa only [clip,sum_const,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=D) (fun d _ => min_le_left (1:ℝ) (((d:ℝ)/L)^3))
  have off := offdiag_le_weighted_divisors S np short (clip L) (clip_nonneg lp)
  change _ ≤ ∑ d ∈ D,clip L d*((log 2)^2/(4*(d:ℝ))+log 2/(N:ℝ)) at off
  have distribute : (∑ d ∈ D,clip L d*((log 2)^2/(4*(d:ℝ))+log 2/(N:ℝ))) =
      ((log 2)^2/4)*(∑ d ∈ D,clip L d/(d:ℝ)) + log 2/(N:ℝ)*(∑ d ∈ D,clip L d) := by
    simp only [mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro d hd <;> ring
  rw [distribute] at off
  have hH : (∑ d ∈ D,clip L d/(d:ℝ)) ≤ 0.35+1/128+z/2 := clip_harmonic hL
  have z0 : 0 ≤ z := le_max_left _ _
  have const : log 2/(N:ℝ)*(∑ d ∈ D,clip L d) ≤ 0.69315*density := by
    calc
      _ ≤ log 2/(N:ℝ)*(D.card:ℝ) := mul_le_mul_of_nonneg_left count
        (div_nonneg log0 n0.le)
      _ = log 2*((D.card:ℝ)/(N:ℝ)) := by ring
      _ ≤ _ := mul_le_mul lg densityBound (by positivity) (by norm_num)
  have harm : (log 2)^2/4*(∑ d ∈ D,clip L d/(d:ℝ)) ≤ 0.12025*(0.35+1/128+z/2) :=
    (mul_le_mul_of_nonneg_left hH (by positivity)).trans
      (mul_le_mul_of_nonneg_right logSq (by linarith only [z0]))
  rw [split_moment S (fun d hd => np.trans_le (short d hd).1)]
  have total := add_le_add direct (off.trans (add_le_add harm const))
  linarith only [total,lg,z0]

private theorem density_divisor_le {N : ℕ} {A : ℝ} (ap : 0 < A) (size : A ≤ N) :
    ((oddDivisors N).card:ℝ)/(N:ℝ) ≤ (1+2/A)/5 := by
  have n0 : 0 < (N:ℝ) := ap.trans_le size
  have nat : 5*(oddDivisors N).card ≤ N+2 := by have raw := divisor_card N; omega
  have cast : 5*((oddDivisors N).card:ℝ) ≤ (N:ℝ)+2 := by exact_mod_cast nat
  have card : ((oddDivisors N).card:ℝ) ≤ ((N:ℝ)+2)/5 := by linarith only [cast]
  have inverse := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) ap size
  calc
    _ ≤ ((N:ℝ)+2)/5/N := div_le_div_of_nonneg_right card n0.le
    _ = (1+2/(N:ℝ))/5 := by field_simp
    _ ≤ _ := by linarith only [inverse]

theorem gcd_moment_log (S : Finset ℕ) {N : ℕ} {L : ℝ} (size : 256 ≤ N) (even : Even N)
    (hL : 128 ≤ L) (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) :
    gcdMoment S L ≤ 0.55 + 0.061*max 0 (log (((2/5:ℝ)*N)/L)) := by
  have d := density_divisor_le (by norm_num : (0:ℝ) < 256) (by exact_mod_cast size)
  have h := gcd_moment_log_of_density S (by omega) even hL short d
  linarith only [h]

/-- The gentler logarithmic budget also includes the first two
nonunit dyadic box sizes. -/
theorem gcd_moment_log_universal (S : Finset ℕ) {N : ℕ} {L : ℝ} (size : 2 ≤ N) (even : Even N)
    (hL : 128 ≤ L) (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) :
    gcdMoment S L ≤ 0.65 + 0.061*max 0 (log (((2/5:ℝ)*N)/L)) := by
  have density : ((oddDivisors N).card:ℝ)/(N:ℝ) ≤ 0.3 := by
    by_cases n4 : 4 ≤ N
    · exact (density_divisor_le (by norm_num : (0:ℝ) < 4)
        (by exact_mod_cast n4)).trans (by norm_num)
    · obtain ⟨P,hP⟩ := even
      have two : N = 2 := by omega
      have empty : oddDivisors N = ∅ := by
        rw [two]
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨_,odd,cap⟩ := mem_filter.mp hd
        obtain ⟨k,hk⟩ := odd
        omega
      rw [empty]
      norm_num
  have h := gcd_moment_log_of_density S (by omega) even hL short density
  linarith only [h]

/-- The cubic branch is stated in the ratio `N/L`. At the physical
scale it gives a coefficient below 2.8 after multiplication by 64/30. -/
theorem gcd_moment_cube (S : Finset ℕ) {N : ℕ} {L : ℝ} (size : 2 ≤ N) (even : Even N)
    (lp : 0 < L) (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) :
    gcdMoment S L ≤ 1.27*((N:ℝ)/L)^3 := by
  let D := oddDivisors N
  have np : 0 < N := by omega
  have n0 : (0:ℝ) < N := by exact_mod_cast np
  have positive (d : ℕ) (hd : d ∈ S) : 0 < d := np.trans_le (short d hd).1
  have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have lg : log (2:ℝ) ≤ 0.69315 := by linarith only [log_two_lt_d9]
  have logSq : (log (2:ℝ))^2/4 ≤ 0.12025 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ log0 lg 2) (by norm_num)).trans (by norm_num)
  have dia : (∑ d ∈ S,1/(d:ℝ)*clip L d) ≤ (7/6)*((N:ℝ)/L)^3 := by
    calc
      _ ≤ ∑ d ∈ S,(d:ℝ)^2/L^3 := by
        apply sum_le_sum
        intro d hd
        have dp : (0:ℝ) < d := by exact_mod_cast positive d hd
        calc
          _ ≤ 1/(d:ℝ)*((d:ℝ)/L)^3 := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = _ := by field_simp [dp.ne',lp.ne']
      _ ≤ ((7/6)*(N:ℝ)^3)/L^3 := by
        rw [←sum_div]
        exact div_le_div_of_nonneg_right (odd_box_square_sum S even short) (by positivity)
      _ = _ := by rw [div_pow]; ring
  have shell (d : ℕ) (hd : d ∈ D) : 0 < (d:ℝ) ∧ (d:ℝ) ≤ (2/5:ℝ)*N := by
    obtain ⟨_,odd,cap⟩ := mem_filter.mp hd
    have cast : 5*(d:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast cap.le
    exact ⟨by exact_mod_cast odd.pos,by linarith only [cast]⟩
  have off := offdiag_le_weighted_divisors S np short (clip L) (clip_nonneg lp)
  change _ ≤ ∑ d ∈ D,clip L d*((log 2)^2/(4*(d:ℝ))+log 2/(N:ℝ)) at off
  have point (d : ℕ) (hd : d ∈ D) :
      clip L d*((log 2)^2/(4*(d:ℝ))+log 2/(N:ℝ)) ≤ 0.4*(d:ℝ)^2/L^3 := by
    obtain ⟨dp,cap⟩ := shell d hd
    have a : (d:ℝ)/N ≤ 2/5 := (div_le_iff₀ n0).mpr cap
    have b : log 2*((d:ℝ)/N) ≤ 0.69315*(2/5) :=
      mul_le_mul lg a (by positivity) (by norm_num)
    have coeff : (log 2)^2/4+log 2*((d:ℝ)/N) ≤ 0.4 := by linarith only [logSq,b]
    calc
      _ ≤ ((d:ℝ)/L)^3*((log 2)^2/(4*(d:ℝ))+log 2/(N:ℝ)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ((d:ℝ)^2/L^3)*((log 2)^2/4+log 2*((d:ℝ)/N)) := by
        field_simp [dp.ne',lp.ne',n0.ne']
      _ ≤ ((d:ℝ)^2/L^3)*0.4 := mul_le_mul_of_nonneg_left coeff (by positivity)
      _ = _ := by ring
  have n2 : (2:ℝ) ≤ N := by exact_mod_cast size
  have cube :=
    pow_le_pow_left₀ (by positivity : 0 ≤ (2/5:ℝ)*N+1)
      (by linarith only [n2] : (2/5:ℝ)*N+1 ≤ 0.9*N) 3
  have other : (∑ ab ∈ S.offDiag,pairTerm (clip L) ab) ≤ 0.0972*((N:ℝ)/L)^3 := by
    calc
      _ ≤ ∑ d ∈ D,0.4*(d:ℝ)^2/L^3 := off.trans (sum_le_sum point)
      _ = (0.4*(∑ d ∈ D,(d:ℝ)^2))/L^3 := by rw [←sum_div,←mul_sum]
      _ ≤ (0.4*(((2/5:ℝ)*N+1)^3/3))/L^3 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_squared_le_cube D (by positivity) (fun d hd => (shell d hd).2))
            (by norm_num)) (by positivity)
      _ ≤ (0.4*((0.9*(N:ℝ))^3/3))/L^3 := by
        gcongr
      _ = _ := by rw [div_pow]; ring
  rw [split_moment S positive]
  exact (add_le_add dia other).trans (by
    have nonneg : 0 ≤ ((N:ℝ)/L)^3 := by positivity
    linarith only [nonneg])

/-- The physical clipping length is `30^(1/3) r/(4M)`. Keeping that
change of variables explicit allows the same arithmetic budget for
other normalizations of the rectangle. -/
theorem gcd_moment_physical (S : Finset ℕ) {N : ℕ} {L Q : ℝ}
    (size : 2 ≤ N) (even : Even N) (hL : 512 ≤ L) (qp : 0 < Q)
    (ratio : (N:ℝ)/L = 4/(30:ℝ)^(1/3:ℝ)*Q)
    (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) :
    gcdMoment S L ≤ min (2.8*Q^3) (0.55+0.061*min (log (N:ℝ)) (max 0 (log Q))) := by
  let c : ℝ := (30:ℝ)^(1/3:ℝ)
  have cp : 0 < c := by unfold c; positivity
  have cube : c^3 = 30 := by
    unfold c
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 30)]
    norm_num
  have cg : (2:ℝ) ≤ c :=
    le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) cp.le (by rw [cube]; norm_num)
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have lp : 0 < L := by linarith only [hL]
  have cut : ((2/5:ℝ)*N)/L ≤ Q := by
    rw [mul_div_assoc,ratio]
    change (2/5:ℝ)*(4/c*Q) ≤ Q
    have coeff : (2/5:ℝ)*(4/c) ≤ 1 := by
      calc
        _ = (8/5:ℝ)/c := by ring
        _ ≤ 1 := (div_le_iff₀ cp).mpr (by linarith only [cg])
    simpa only [mul_assoc,one_mul] using mul_le_mul_of_nonneg_right coeff qp.le
  have cutN : ((2/5:ℝ)*N)/L ≤ N := by
    apply (div_le_iff₀ lp).mpr
    exact mul_le_mul_of_nonneg_right (by linarith only [hL] : (2/5:ℝ) ≤ L) np.le |>.trans_eq
      (mul_comm _ _)
  have cutp : 0 < ((2/5:ℝ)*N)/L := by positivity
  have log1 : max 0 (log (((2/5:ℝ)*N)/L)) ≤ log (N:ℝ) :=
    max_le (log_nonneg (show (1:ℝ) ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega))) (log_le_log cutp cutN)
  have log2 : max 0 (log (((2/5:ℝ)*N)/L)) ≤ max 0 (log Q) :=
    max_le_max_left _ (log_le_log cutp cut)
  have cubic : gcdMoment S L ≤ 2.8*Q^3 := by
    have bound := gcd_moment_cube S size even lp short
    rw [ratio] at bound
    change gcdMoment S L ≤ 1.27*(4/c*Q)^3 at bound
    rw [mul_pow,div_pow,cube] at bound
    exact bound.trans (by nlinarith only [pow_nonneg qp.le 3])
  refine le_min cubic ?_
  by_cases big : 256 ≤ N
  · exact (gcd_moment_log S big even (by linarith only [hL]) short).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (le_min log1 log2) (by norm_num)))
  · have cmax : c ≤ 4 :=
      le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num) (by rw [cube]; norm_num)
    have nsmall : (N:ℝ) ≤ 256 := by exact_mod_cast (show N ≤ 256 by omega)
    have thin : (N:ℝ)/L ≤ 1/2 := (div_le_iff₀ lp).mpr (by linarith only [nsmall,hL])
    have scale : Q ≤ 4/c*Q := by
      have one : 1 ≤ 4/c := (le_div_iff₀ cp).mpr (by simpa only [one_mul] using cmax)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right one qp.le
    have Qle : Q ≤ 1/2 := scale.trans (ratio.symm.le.trans thin)
    have cubeLe := pow_le_pow_left₀ qp.le Qle 3
    have log0 := le_min (log_nonneg (show (1:ℝ) ≤ (N:ℝ) by exact_mod_cast (show 1 ≤ N by omega)))
      (le_max_left (0:ℝ) (log Q))
    exact cubic.trans (by nlinarith only [cubeLe,log0])

#print axioms odd_box_harmonic
#print axioms odd_box_square_sum
#print axioms gcd_moment_log
#print axioms gcd_moment_log_universal
#print axioms gcd_moment_cube
#print axioms gcd_moment_physical

end
end OppermannP2.SincFourthGcdBudget
