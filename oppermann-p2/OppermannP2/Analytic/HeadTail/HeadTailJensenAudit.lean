import OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit

/-! The short-axis plateau gives its midpoint, and the long-axis
geometric weighting gives the mean of its deficit. -/
namespace OppermannP2.HeadTailDiagonal

open Finset Real
open PrefixCrossedMomentsAudit (dyad G)
open private dyad_pos dyad_order dyad_add pow_dyad G_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

noncomputable section

/-- Jensen for nonnegative weights, in moment form without normalizing
by a possibly zero total weight. -/
theorem weighted_sqrt_le {ι : Type*} (S : Finset ι) {w x : ι → ℝ} {m : ℝ}
    (w0 : ∀ j∈S, 0 ≤ w j) (x0 : ∀ j∈S, 0 ≤ x j) (m0 : 0 ≤ m)
    (moment : (∑ j∈S, w j*x j) ≤ (∑ j∈S, w j)*m) :
    (∑ j∈S, w j*sqrt (x j)) ≤ (∑ j∈S, w j)*sqrt m := by
  have sq := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (f:=w) (g:=fun i => w i*x i) (r:=fun i => w i*sqrt (x i)) w0
    (fun j hj => mul_nonneg (w0 j hj) (x0 j hj)) (fun j hj => by
      rw [mul_pow,sq_sqrt (x0 j hj)]
      apply le_of_eq
      ring)
  have mw : 0 ≤ ∑ j∈S, w j := sum_nonneg w0
  have sq_le : (∑ j∈S, w j*sqrt (x j))^2 ≤ ((∑ j∈S, w j)*sqrt m)^2 := by
    calc
      _ ≤ (∑ j∈S, w j)*(∑ j∈S, w j*x j) := sq
      _ ≤ (∑ j∈S, w j)*((∑ j∈S, w j)*m) := mul_le_mul_of_nonneg_left moment mw
      _ = _ := by rw [mul_pow,sq_sqrt m0]; ring
  exact (sq_le_sq₀ (sum_nonneg fun j hj => mul_nonneg (w0 j hj) (sqrt_nonneg _))
    (mul_nonneg mw (sqrt_nonneg _))).mp sq_le

private theorem centered_plateau (A K : ℕ) :
    (∑ j∈Icc A K, ((j:ℝ)-((A:ℝ)+K)/2)) = 0 := by
  let mu : ℝ := ((A:ℝ)+K)/2
  let ref (j : ℕ) := A+K-j
  have maps (j : ℕ) (hj : j∈Icc A K) : ref j∈Icc A K := by
    have h := mem_Icc.mp hj
    apply mem_Icc.mpr
    dsimp only [ref]
    omega
  have cancel (j : ℕ) (hj : j∈Icc A K) : ref (ref j)=j := by
    have h := mem_Icc.mp hj
    dsimp only [ref]
    omega
  have reflect (j : ℕ) (hj : j∈Icc A K) : (j:ℝ)-mu = -((ref j:ℝ)-mu) := by
    have h := (mem_Icc.mp hj).2
    have jle : j≤A+K := by omega
    dsimp only [ref,mu]
    rw [Nat.cast_sub jle,Nat.cast_add]
    ring
  change (∑ j∈Icc A K, ((j:ℝ)-mu))=0
  have paired : (∑ j∈Icc A K, ((j:ℝ)-mu)) = ∑ j∈Icc A K, -((j:ℝ)-mu) :=
    sum_nbij' ref ref maps maps cancel cancel reflect
  rw [sum_neg_distrib] at paired
  linarith only [paired]

/-- A saturated top interval has exactly its endpoint midpoint as mean.
Any additional nonnegative weight below that interval lowers the mean. -/
theorem interval_mean_le (A K : ℕ) {w : ℕ → ℝ}
    (w0 : ∀ j∈range (K+1), 0 ≤ w j) (plateau : ∀ j∈Icc A K, w j=1) :
    (∑ j∈range (K+1), w j*(j:ℝ)) ≤
      (∑ j∈range (K+1), w j)*(((min A K:ℕ):ℝ)+K)/2 := by
  let mu : ℝ := (((min A K:ℕ):ℝ)+K)/2
  suffices center : (∑ j∈range (K+1),w j*((j:ℝ)-mu)) ≤ 0 by
    simp only [mul_sub,sum_sub_distrib,←sum_mul] at center
    dsimp only [mu] at center
    linarith only [center]
  by_cases cap : A ≤ K
  · have meq : mu=((A:ℝ)+K)/2 := by simp [mu,min_eq_left cap]
    let Hi := (range (K+1)).filter (fun j : ℕ => A ≤ j)
    let Lo := (range (K+1)).filter (fun j : ℕ => ¬ A ≤ j)
    have hieq : Hi=Icc A K := by
      ext j
      simp only [Hi,mem_filter,mem_range,mem_Icc]
      omega
    have hi :
        (∑ j∈Hi,w j*((j:ℝ)-mu)) = 0 := by
      rw [hieq,meq]
      calc
        _ = ∑ j∈Icc A K, ((j:ℝ)-((A:ℝ)+K)/2) := by
          exact sum_congr rfl (fun j hj => by rw [plateau j hj,one_mul])
        _ =0 := centered_plateau A K
    have lo : (∑ j∈Lo,w j*((j:ℝ)-mu)) ≤ 0 := by
      apply sum_nonpos
      intro j hj
      obtain ⟨inrange,lt⟩ := mem_filter.mp hj
      have ja : (j:ℝ) ≤ A := by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge lt))
      have ak : (A:ℝ) ≤ K := by exact_mod_cast cap
      exact mul_nonpos_of_nonneg_of_nonpos (w0 j inrange) (by rw [meq]; linarith only [ja,ak])
    rw [←sum_filter_add_sum_filter_not (range (K+1)) (fun j : ℕ => A ≤ j)]
    change (∑ j∈Hi, w j*((j:ℝ)-mu)) + (∑ j∈Lo, w j*((j:ℝ)-mu)) ≤ 0
    linarith only [hi,lo]
  · have meq : mu=(K:ℝ) := by simp [mu,min_eq_right (le_of_not_ge cap)]
    apply sum_nonpos
    intro j hj
    have jk : (j:ℝ) ≤ K := by exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp hj))
    exact mul_nonpos_of_nonneg_of_nonpos (w0 j hj) (by rw [meq]; linarith only [jk])

def shortWeight (t stop : ℝ) (j : ℕ) : ℝ :=
  min 1 (dyad (t*((j:ℝ)-stop)))

private theorem short_weight_nonneg (t stop : ℝ) (j : ℕ) : 0 ≤ shortWeight t stop j :=
  le_min zero_le_one (dyad_pos _).le

theorem short_mean (K : ℕ) {t stop : ℝ} (tp : 0 ≤ t) :
    (∑ j∈range (K+1), shortWeight t stop j*(j:ℝ)) ≤
      (∑ j∈range (K+1), shortWeight t stop j)*(((min ⌈stop⌉₊ K:ℕ):ℝ)+K)/2 := by
  apply interval_mean_le _ _ (fun _ _ => short_weight_nonneg _ _ _)
  intro j hj
  have st : stop ≤ (j:ℝ) := Nat.ceil_le.mp (mem_Icc.mp hj).1
  have e : 0 ≤ t*((j:ℝ)-stop) := mul_nonneg tp (sub_nonneg.mpr st)
  unfold shortWeight
  exact min_eq_left (by simpa only [dyad,Real.rpow_zero] using dyad_order e)

/-- For a sparse short-axis support, enlarge the positive cost to the
initial interval before using its plateau mean. -/
theorem short_jensen (S : Finset ℕ) (K : ℕ) {t stop c l : ℝ} (tp : 0 ≤ t)
    (c0 : 0 ≤ c) (l0 : 0 ≤ l) (cap : S⊆range (K+1)) :
    (∑ j∈S, shortWeight t stop j*sqrt (c+l*j)) ≤
      (∑ j∈range (K+1), shortWeight t stop j)*
        sqrt (c+l*((((min ⌈stop⌉₊ K:ℕ):ℝ)+K)/2)) := by
  let w := shortWeight t stop
  let mu : ℝ := (((min ⌈stop⌉₊ K:ℕ):ℝ)+K)/2
  have m0 : 0 ≤ mu := by unfold mu; positivity
  have w0 (j : ℕ) : 0 ≤ w j := short_weight_nonneg _ _ _
  have x0 (j : ℕ) : 0 ≤ c+l*j := by positivity
  have ea (j : ℕ) : w j*(c+l*j) = w j*c+l*(w j*j) := by ring
  have heart : (∑ j∈range (K+1), w j*(c+l*j)) ≤
      (∑ j∈range (K+1), w j)*(c+l*mu) := by
    have m : (∑ j∈range (K+1), w j*(j:ℝ)) ≤ (∑ j∈range (K+1), w j)*mu := by
      convert short_mean K tp using 1
      unfold mu
      ring
    simp_rw [ea,sum_add_distrib,←sum_mul,←mul_sum]
    calc
      _ ≤ (∑ j∈range (K+1), w j)*c+l*((∑ j∈range (K+1), w j)*mu) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left m l0)
      _ = _ := by ring
  have hc := weighted_sqrt_le (range (K+1)) (fun j _ => w0 j) (fun j _ => x0 j)
    (show 0 ≤ c+l*mu by positivity) heart
  change (∑ j∈S, w j*sqrt (c+l*j)) ≤ (∑ j∈range (K+1), w j)*sqrt (c+l*mu)
  refine (sum_le_sum_of_subset_of_nonneg cap (fun j _ _ => mul_nonneg (w0 j) (sqrt_nonneg _))).trans hc


/-- Outward movement of the ceiling costs just half a short-axis index.
Take `anchor=h/2-i` and `top=g*h-i` for an area-capped dyadic fibre. -/
theorem short_jensen_at (S : Finset ℕ) (K : ℕ) {t stop c l anchor top : ℝ}
    (tp : 0 ≤ t) (c0 : 0 ≤ c) (l0 : 0 ≤ l) (a0 : 0 ≤ anchor)
    (st : stop ≤ anchor) (kt : (K:ℝ) ≤ top) (cap : S⊆range (K+1)) :
    (∑ j∈S, shortWeight t stop j*sqrt (c+l*j)) ≤
      (∑ j∈range (K+1), shortWeight t stop j)*sqrt (c+l*((anchor+top+1)/2)) := by
  have ceil : (⌈stop⌉₊:ℝ) ≤ anchor+1 := by
    by_cases h : 0 ≤ stop
    · linarith only [Nat.ceil_lt_add_one h,st]
    · simp only [Nat.ceil_eq_zero.mpr (le_of_not_ge h),Nat.cast_zero]
      linarith only [a0]
  have least : ((min ⌈stop⌉₊ K:ℕ):ℝ) ≤ (⌈stop⌉₊:ℝ) := by
    exact_mod_cast min_le_left ⌈stop⌉₊ K
  have outer := short_jensen (stop:=stop) S K tp c0 l0 cap
  apply outer.trans
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_)
    (sum_nonneg fun j _ => short_weight_nonneg _ _ j)
  have mean : (((min ⌈stop⌉₊ K:ℕ):ℝ)+K)/2 ≤ (anchor+top+1)/2 := by
    linarith only [ceil,least,kt]
  linarith only [mul_le_mul_of_nonneg_left mean l0]

/-- Exact telescoping for the first moment of a geometric progression. -/
theorem geometric_first_moment (q : ℝ) (N : ℕ) :
    (1-q)*(∑ j∈range N, (j:ℝ)*q^j)+(N:ℝ)*q^N =
      q*(∑ j∈range N, q^j) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,pow_succ,Nat.cast_succ]
    linear_combination ih

/-- Truncating a geometric progression does not increase its mean index. -/
theorem geometric_mean_le (q : ℝ) (N : ℕ) (q0 : 0 ≤ q) (q1 : q < 1) :
    (∑ j∈range N, (j:ℝ)*q^j) ≤
      (∑ j∈range N, q^j)*(q/(1-q)) := by
  have gap : 0 < 1-q := sub_pos.mpr q1
  have err : 0 ≤ (N:ℝ)*q^N := by positivity
  have main := geometric_first_moment q N
  rw [←mul_div_assoc]
  apply (le_div_iff₀ gap).mpr
  linarith only [err,main]


private theorem geometric_jensen (N : ℕ) {q c l : ℝ} (q0 : 0 ≤ q) (q1 : q < 1)
    (c0 : 0 ≤ c) (l0 : 0 ≤ l) :
    (∑ j∈range N, q^j*sqrt (c+l*j)) ≤ (1-q)⁻¹*sqrt (c+l*(q/(1-q))) := by
  have qp (j : ℕ) : 0 ≤ q^j := pow_nonneg q0 j
  have gap : 0 < 1-q := sub_pos.mpr q1
  have m0 : 0 ≤ q/(1-q) := div_nonneg q0 gap.le
  have factor : 0 ≤ c+l*(q/(1-q)) := by positivity
  have ea (j : ℕ) : q^j*(c+l*j) = q^j*c+l*((j:ℝ)*q^j) := by ring
  have heart : (∑ j∈range N,q^j*(c+l*j)) ≤ (∑ j∈range N,q^j)*(c+l*(q/(1-q))) := by
    simp_rw [ea,sum_add_distrib,←sum_mul,←mul_sum]
    calc
      _ ≤ (∑ j∈range N,q^j)*c+l*((∑ j∈range N,q^j)*(q/(1-q))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (geometric_mean_le q N q0 q1) l0)
      _ = _ := by ring
  have first := weighted_sqrt_le (range N) (fun j _ => qp j)
    (fun j _ => show 0 ≤ c+l*(j:ℝ) by positivity) factor heart
  have sum_cap : (∑ j∈range N,q^j) ≤ (1-q)⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ gap).mpr
    rw [geom_sum_mul_neg]
    linarith only [qp N]
  exact first.trans (mul_le_mul_of_nonneg_right sum_cap (sqrt_nonneg _))

/-- Above a reflected long-axis index, the geometric mean deficit from a
real upper cap is at most `G t`. Filling gaps in the occupied index set
takes place before applying the mean bound. -/
theorem long_jensen (S : Finset ℕ) {t b c l : ℝ} (tp : 0 < t)
    (b0 : 0 ≤ b) (c0 : 0 ≤ c) (l0 : 0 ≤ l) (cap : ∀ i∈S, (i:ℝ) ≤ b) :
    (∑ i∈S, dyad (t*i)*sqrt (c+l*(b-i))) ≤
      dyad (t*b)*G t*sqrt (c+l*G t) := by
  let K := ⌊b⌋₊
  let f := b-(K:ℝ)
  let q := dyad (-t)
  have bounds : (K:ℝ) ≤ b := Nat.floor_le b0
  have fr : 0 ≤ f := sub_nonneg.mpr bounds
  have f1 : f ≤ 1 := by
    have right : b < (K:ℝ)+1 := Nat.lt_floor_add_one b
    unfold f
    linarith only [right]
  have q0 : 0 ≤ q := (dyad_pos _).le
  have q1 : q < 1 := by
    unfold q dyad
    simpa using (rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
      (show -t < 0 by linarith only [tp]))
  have enlarge : S ⊆ range (K+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (cap i hi)))
  let ref (i : ℕ) := K-i
  have stays (i : ℕ) (hi : i∈range (K+1)) : ref i∈range (K+1) := by
    apply mem_range.mpr
    unfold ref
    omega
  have back (i : ℕ) (hi : i∈range (K+1)) : ref (ref i)=i := by
    have h := mem_range.mp hi
    unfold ref
    omega
  have exchange : (∑ i∈range (K+1),dyad (t*i)*sqrt (c+l*(b-i))) =
      ∑ j∈range (K+1),dyad (t*K)*(q^j*sqrt (c+l*f+l*j)) := by
    refine sum_nbij' ref ref stays stays back back ?_
    intro i hi
    have ix := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have refle : ref i ≤ K := Nat.sub_le _ _
    have read : (i:ℝ) = K-(ref i:ℝ) := by
      rw [←Nat.cast_sub refle]
      exact congrArg (fun n : ℕ => (n:ℝ)) (back i hi).symm
    have e : t*(i:ℝ)=t*K+(-t)*(ref i:ℝ) := by rw [read]; ring
    have arg : c+l*(b-(i:ℝ))=c+l*f+l*(ref i:ℝ) := by rw [read]; unfold f; ring
    rw [e,dyad_add,arg]
    unfold q
    rw [pow_dyad,mul_assoc]
  have gf : q/(1-q) + 1 = G t := by
    change q/(1-q)+1 = (1-q)⁻¹
    field_simp [show 1-q≠0 from (sub_pos.mpr q1).ne'] <;> ring
  have g0 : 0 ≤ G t := (G_pos tp).le
  have sqrtBound : sqrt (c+l*f+l*(q/(1-q))) ≤ sqrt (c+l*G t) := by
    apply sqrt_le_sqrt
    have toMean : f+q/(1-q) ≤ G t := by linarith only [gf,f1]
    linarith only [mul_le_mul_of_nonneg_left toMean l0]
  calc
    _ ≤ ∑ i∈range (K+1),dyad (t*i)*sqrt (c+l*(b-i)) :=
      sum_le_sum_of_subset_of_nonneg enlarge (fun i _ _ => mul_nonneg (dyad_pos _).le (sqrt_nonneg _))
    _ = dyad (t*K)*(∑ j∈range (K+1),q^j*sqrt (c+l*f+l*j)) := by
      rw [exchange,mul_sum]
    _ ≤ dyad (t*K)*((1-q)⁻¹*sqrt (c+l*f+l*(q/(1-q)))) :=
      mul_le_mul_of_nonneg_left
        (geometric_jensen (K+1) q0 q1 (show 0 ≤ c+l*f by positivity) l0) (dyad_pos _).le
    _ ≤ dyad (t*b)*G t*sqrt (c+l*G t) := by
      change dyad (t*K)*(G t*_) ≤ _
      rw [←mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (dyad_order (mul_le_mul_of_nonneg_left bounds tp.le)) g0) sqrtBound
        (sqrt_nonneg _) (mul_nonneg (dyad_pos _).le g0)

end

end OppermannP2.HeadTailDiagonal

#print axioms OppermannP2.HeadTailDiagonal.short_jensen_at
#print axioms OppermannP2.HeadTailDiagonal.geometric_mean_le

#print axioms OppermannP2.HeadTailDiagonal.long_jensen
