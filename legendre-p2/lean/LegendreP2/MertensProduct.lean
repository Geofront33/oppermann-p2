module

public import LegendreP2.PrimeMass
public import LegendreP2.BlockSieve
public import LegendreP2.MainTerm

@[expose] public section

namespace LegendreP2.MertensProduct
open Finset Cutpoints BlockSieve
noncomputable section

def extra (p : ℕ) := -Real.log (1-(p:ℝ)⁻¹) - (p:ℝ)⁻¹

private theorem extra_bounds {p : ℕ} (h : p.Prime) :
    0 ≤ extra p ∧ extra p ≤ ((p:ℝ)-1)⁻¹-(p:ℝ)⁻¹ := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast h.one_lt
  have pos := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have l := Real.log_le_sub_one_of_pos pos
  have r := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at r
  unfold extra
  constructor
  · linarith only [l]
  · apply sub_le_sub_right
    apply r.trans_eq
    field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ)-1 ≠ 0 by linarith]
    ring

private theorem telescope (N k : ℕ) (_hN : 0 < N) :
    (∑ p ∈ Ioc N (N+k), (((p:ℝ)-1)⁻¹-(p:ℝ)⁻¹)) = (N:ℝ)⁻¹-((N+k:ℕ):ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Finset.sum_Ioc_succ_top (by omega), ih]
    push_cast
    ring_nf

theorem extra_tail (P : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (hp : ∀ p ∈ P, p.Prime ∧ N < p) : ∑ p ∈ P, extra p ≤ (N:ℝ)⁻¹ := by
  let k := P.sup id
  have sub : P ⊆ Ioc N (N+k) := fun p h =>
    mem_Ioc.mpr ⟨(hp p h).2,(show p ≤ k from le_sup (f:=id) h).trans (by omega)⟩
  calc
    _ ≤ ∑ p ∈ P, (((p:ℝ)-1)⁻¹-(p:ℝ)⁻¹) := sum_le_sum fun p h => (extra_bounds (hp p h).1).2
    _ ≤ ∑ p ∈ Ioc N (N+k), (((p:ℝ)-1)⁻¹-(p:ℝ)⁻¹) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p h _
      have hr : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p from lt_of_le_of_lt hN (mem_Ioc.mp h).1)
      exact sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith))
    _ ≤ _ := by rw [telescope _ _ hN]; exact sub_le_self _ (by positivity)

private theorem log_model (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    -Real.log (V P) = (∑ p ∈ P,(p:ℝ)⁻¹) + ∑ p ∈ P,extra p := by
  unfold V
  rw [Real.log_prod (fun p h => (sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hp p h).one_lt))).ne'), ←sum_neg_distrib, ←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold extra; ring

/-- An explicit uniform correction to the reciprocal-prime sum. The first six
    primes are evaluated exactly, and the entire remaining tail telescopes. -/
theorem global_product_log (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    -Real.log (V P) ≤ (∑ p ∈ P,(p:ℝ)⁻¹) + 0.4 := by
  let A : Finset ℕ := {2,3,5,7,11,13}
  have ha (p : ℕ) (h : p ∈ A) : p.Prime := by
    simp only [A,mem_insert,mem_singleton] at h
    rcases h with h|h|h|h|h|h <;> subst p <;> decide
  rw [log_model P hp]
  apply add_le_add_right
  have small : (∑ p ∈ P ∩ A,extra p) ≤ ∑ p ∈ A,extra p :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p h _ => (extra_bounds (ha p h)).1)
  have big := extra_tail (P \ A) (N:=15) (by decide) (by
    intro p h
    obtain ⟨hP,hA⟩ := mem_sdiff.mp h
    refine ⟨hp p hP,?_⟩
    by_contra! hn
    have hprime := hp p hP
    have all : ∀ j : Fin 16, (j:ℕ).Prime → (j:ℕ) ∈ A := by decide +kernel
    exact hA (all ⟨p,by omega⟩ hprime))
  have whole := sum_inter_add_sum_sdiff P A extra
  have hlog := log_model A ha
  have eqn : V A = 192/1001 := by norm_num [V,A]
  rw [eqn, show (192/1001:ℝ) = (1001/192)⁻¹ by norm_num, Real.log_inv, neg_neg] at hlog
  have alog := (MainTerm.log_bounds (1001/192) 1 (166/100) 20 (by norm_num)
    (by decide +kernel) (by decide +kernel)).2
  push_cast at alog
  have reciprocal : (∑ p ∈ A, (p:ℝ)⁻¹) = 1/2+1/3+1/5+1/7+1/11+1/13 := by norm_num [A]
  rw [reciprocal] at hlog
  linarith only [small,big,alog,hlog,whole]

private theorem mass_inclusive {a b : ℝ} {N : ℕ} (P : Finset ℕ) (hab : a ≤ b) (hN : 0 < N)
    (hNa : ↑N ≤ a) (hp : ∀ p ∈ P, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b) :
    (∑ p ∈ P, (p:ℝ)⁻¹) ≤ cumulative ⌊b⌋₊ - cumulative ⌊a⌋₊ + (N:ℝ)⁻¹ := by
  let S := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have ha : 0 ≤ a := (Nat.cast_nonneg N).trans hNa
  have sub : P ⊆ insert ⌊a⌋₊ S := by
    intro p h
    obtain ⟨hpp,hl,hu⟩ := hp p h
    by_cases he : p = ⌊a⌋₊
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨lt_of_le_of_ne (Nat.floor_le_of_le hl) (Ne.symm he), Nat.le_floor hu⟩,hpp⟩)
  have hi : ⌊a⌋₊ ∉ S := by simp [S]
  have h := sum_le_sum_of_subset_of_nonneg sub (f:=fun p : ℕ => (p:ℝ)⁻¹) (by intros; positivity)
  rw [sum_insert hi] at h
  have he := PrimeMass.bin_eq (Nat.floor_mono hab)
  simp only [one_div] at he
  change (∑ p ∈ S, (p:ℝ)⁻¹) = _ at he
  rw [he,add_comm] at h
  have d : (N:ℝ) ≤ (⌊a⌋₊:ℝ) := by exact_mod_cast Nat.le_floor hNa
  exact h.trans (add_le_add_right (inv_anti₀ (by exact_mod_cast hN : (0:ℝ) < N) d) _)

/-- From the single reciprocal-prime estimate to the product hypothesis of
    the linear sieve. Both prime endpoints may be included. -/
theorem ratio {C a b eps : ℝ} {N : ℕ} (hd : Dusart56 C) (P : Finset ℕ)
    (hab : a ≤ b) (hbase : 2278383 ≤ a) (hN : 0 < N) (hNa : (N:ℝ) < a)
    (hp : ∀ p ∈ P, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b)
    (heps : 0 ≤ eps) (hbudget : (2/5:ℝ)/(Real.log a)^3 + 2*(N:ℝ)⁻¹ ≤ Real.log (1+eps)) :
    (V P)⁻¹ ≤ (1+eps)*Real.log b/Real.log a := by
  have ap := Real.log_pos (show 1 < a by linarith)
  have bl := (Real.log_le_log (by linarith : 0 < a) hab)
  have ha := (abs_le.mp (hd a hbase)).1
  have hb := (abs_le.mp (hd b (hbase.trans hab))).2
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/5) (pow_pos ap 3)
    (pow_le_pow_left₀ ap.le bl 3)
  have m := mass_inclusive P hab hN hNa.le hp
  have t := extra_tail P hN (fun p h => ⟨(hp p h).1,by exact_mod_cast hNa.trans_le (hp p h).2.1⟩)
  have vpos := V_pos (B := P) (fun p h => (hp p h).1)
  apply (Real.log_le_log_iff (inv_pos.mpr vpos) (div_pos (mul_pos (by linarith) (ap.trans_le bl)) ap)).mp
  rw [Real.log_inv,log_model P (fun p h => (hp p h).1), Real.log_div (mul_pos (by linarith : 0 < 1+eps) (ap.trans_le bl)).ne' ap.ne',
    Real.log_mul (by linarith) (ap.trans_le bl).ne']
  linear_combination m + t + ha + hb + he + hbudget

private theorem exp_fifteen : (3000001:ℝ) < Real.exp 15 := by
  rw [show (15:ℝ) = (15:ℕ)*1 by norm_num, Real.exp_nat_mul]
  exact (by norm_num : (3000001:ℝ) < 2.71^15).trans_le
    (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 15)

/-- The exact BJS multiplication hypothesis for w=exp(15). It follows from
    Dusart 5.6 alone and allows either endpoint to be included. -/
theorem bjs_ratio {C a b : ℝ} (hd : Dusart56 C) (P : Finset ℕ) (ha : Real.exp 15 ≤ a)
    (hab : a ≤ b) (hp : ∀ p ∈ P, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b) :
    (V P)⁻¹ < 1.0001199*Real.log b/Real.log a := by
  have lower := exp_fifteen.trans_le ha
  have hlog : 15 ≤ Real.log a := (Real.le_log_iff_exp_le (by linarith)).mpr ha
  have er := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (2/5:ℝ)) (by norm_num : (0:ℝ)<15^3)
    (pow_le_pow_left₀ (by norm_num) hlog 3)
  have budget : (2/5:ℝ)/(Real.log a)^3+2*((3000000:ℕ):ℝ)⁻¹ ≤ Real.log (1+0.0001195) :=
    (add_le_add_left er _).trans ((by norm_num : (2/5:ℝ)/15^3+2*((3000000:ℕ):ℝ)⁻¹ ≤
      2*0.0001195/(0.0001195+2)).trans (Real.le_log_one_add_of_nonneg (by norm_num)))
  have h := ratio hd P hab (by linarith) (by decide) (show ((3000000:ℕ):ℝ)<a by norm_num; linarith)
    hp (by norm_num : (0:ℝ) ≤ 0.0001195) budget
  apply h.trans_lt
  apply div_lt_div_of_pos_right _ (by linarith)
  apply mul_lt_mul_of_pos_right (by norm_num)
  exact Real.log_pos (by linarith)

/-- Product condition (4) of the explicit linear sieve for all its permitted
    endpoints, including ranges beginning below the pre-sieve threshold. -/
theorem bjs_hypothesis {C a b : ℝ} (hd : Dusart56 C) (P : Finset ℕ) (ha : 1<a) (hab : a<b)
    (hp : ∀ p ∈ P, p.Prime ∧ Real.exp 15 ≤ p ∧ a ≤ (p:ℝ) ∧ (p:ℝ)<b) :
    (V P)⁻¹ < 1.0001199*Real.log b/Real.log a := by
  have ap := Real.log_pos ha
  have bp := Real.log_pos (ha.trans hab)
  by_cases hb : Real.exp 15 ≤ b
  · have h := bjs_ratio hd P (a:=max a (Real.exp 15)) (le_max_right ..) (max_le hab.le hb)
      (fun p hh => ⟨(hp p hh).1,max_le (hp p hh).2.2.1 (hp p hh).2.1,(hp p hh).2.2.2.le⟩)
    exact h.trans_le (div_le_div_of_nonneg_left (by positivity) ap
      (Real.log_le_log (by linarith) (le_max_left ..)))
  · have hP : P=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p h; exact hb ((hp p h).2.1.trans (hp p h).2.2.2.le))
    rw [hP,V,prod_empty,inv_one,lt_div_iff₀ ap,one_mul]
    have h := Real.log_lt_log (by linarith) hab
    linarith only [h,bp]

/-- A single K works for every pair of endpoints and is strictly below 1+ε,
as required in the induction for the explicit sieve remainder. -/
theorem bjs_uniform {C : ℝ} (hd : Dusart56 C) :
    ∃ K : ℝ, 1<K ∧ K<1+0.00012 ∧ ∀ (P : Finset ℕ) (a b : ℝ), 1<a → a<b →
      (∀ p ∈ P, p.Prime ∧ Real.exp 15 ≤ p ∧ a ≤ (p:ℝ) ∧ (p:ℝ)<b) →
      (V P)⁻¹ ≤ K*Real.log b/Real.log a := by
  exact ⟨1.0001199, by norm_num, by norm_num, fun P _ _ ha hab hp => (bjs_hypothesis hd P ha hab hp).le⟩

/-- Absolute density at the nested-sieve cutoff. No independent Mertens
    product theorem is used here. The correction to the reciprocal sum is
    calibrated by the primes 2,3,5,7,11,13. -/
theorem nested_density {C L : ℝ} (hd : Dusart56 C) (hC : C ≤ 0.262)
    (hL : 8900 ≤ L) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Real.exp (0.124*L)) :
    4/L < V P := by
  let t := (0.124:ℝ)*L
  have ht : 1000 ≤ t := by dsimp [t]; linarith
  have hab : 2278383 ≤ Real.exp t := (by linarith only [exp_fifteen] : 2278383 ≤ Real.exp 15).trans
    (Real.exp_le_exp.mpr (by linarith))
  have bound := (abs_le.mp (hd (Real.exp t) hab)).2
  rw [Real.log_exp] at bound
  have sub : P ⊆ (Finset.range (⌊Real.exp t⌋₊ + 1)).filter Nat.Prime := fun p h =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hp p h).2)),(hp p h).1⟩
  have hsum : (∑ p ∈ P,(p:ℝ)⁻¹) ≤ cumulative ⌊Real.exp t⌋₊ := by
    have h := sum_le_sum_of_subset_of_nonneg sub (f:=fun p : ℕ => (p:ℝ)⁻¹) (by intros; positivity)
    simpa only [sum_filter, cumulative,term,one_div] using h
  have err : (1/5:ℝ)/t^3 ≤ 1/1000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1000) ht 3
    linarith only [h]
  have hlg := (MainTerm.log_bounds (125/62) (69/100) 1 10 (by norm_num) (by decide +kernel)
    (by decide +kernel)).1
  push_cast at hlg
  have lx : Real.log (4/L) + Real.log t = -Real.log (125/62) := by
    rw [←Real.log_mul (by positivity) (by dsimp [t]; positivity), ←Real.log_inv]
    congr 1; dsimp [t]; field_simp; ring
  apply (Real.log_lt_log_iff (by positivity) (V_pos (fun p h => (hp p h).1))).mp
  linarith only [global_product_log P (fun p h => (hp p h).1),hsum,bound,err,hC,hlg,lx]

/-- Bound the mass of an arbitrary inclusive prime bin with endpoints exp(iL)
    and exp(jL). This verifies the mass input of every analytic model cell. -/
theorem prime_bin {C L i j : ℝ} (hd : Dusart56 C) (P : Finset ℕ) (hL : 0 < L)
    (hi : 0 < i) (hij : i ≤ j) (ht : 100 ≤ i*L)
    (hp : ∀ p ∈ P, p.Prime ∧ Real.exp (i*L) ≤ p ∧ (p:ℝ) ≤ Real.exp (j*L)) :
    (∑ p ∈ P,(p:ℝ)⁻¹) ≤ (j-i)/i+5/(i*L)^3 := by
  let t := i*L
  let u := j*L
  have tpos : 0 < t := mul_pos hi hL
  have tu : t ≤ u := mul_le_mul_of_nonneg_right hij hL.le
  have hu : 0 < u := tpos.trans_le tu
  have hbase : 2278383 ≤ Real.exp t := (by linarith only [exp_fifteen] : 2278383 ≤ Real.exp 15).trans
    (Real.exp_le_exp.mpr (by change 15 ≤ i*L; linarith))
  let N := ⌈t^3⌉₊
  have hpow : (1:ℝ) ≤ t^3 := one_le_pow₀ (by linarith : 1≤t)
  have hN : 0 < N := Nat.ceil_pos.mpr (pow_pos tpos 3)
  have t4 := Real.pow_div_factorial_le_exp t tpos.le 4
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.reduceMul, Nat.cast_ofNat] at t4
  have Nle : (N:ℝ) ≤ Real.exp t := by
    have ceil := Nat.ceil_lt_add_one (pow_nonneg tpos.le 3)
    change (N:ℝ) < t^3+1 at ceil
    have tt : 100 ≤ t := ht
    nlinarith only [t4,ceil,hpow,mul_nonneg (sub_nonneg.mpr tt) (pow_nonneg tpos.le 3)]
  have bin := mass_inclusive P (Real.exp_le_exp.mpr tu) hN Nle hp
  have lo := (abs_le.mp (hd _ hbase)).1
  have top := (abs_le.mp (hd _ (hbase.trans (Real.exp_le_exp.mpr tu)))).2
  rw [Real.log_exp] at lo top
  have er := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (1/5:ℝ)) (pow_pos tpos 3)
    (pow_le_pow_left₀ tpos.le tu 3)
  have lower := inv_anti₀ (pow_pos tpos 3) (Nat.le_ceil (t^3))
  change (N:ℝ)⁻¹ ≤ (t^3)⁻¹ at lower
  have ratio' : u/t=j/i := by dsimp [u,t]; field_simp
  have logq := Real.log_le_sub_one_of_pos (div_pos hu tpos)
  rw [Real.log_div hu.ne' tpos.ne',ratio'] at logq
  have id : j/i-1=(j-i)/i := by field_simp
  rw [id] at logq
  have slack : (1/5:ℝ)/t^3 + (1/5:ℝ)/t^3 +(t^3)⁻¹ ≤ 5/t^3 := by
    field_simp [tpos.ne']; norm_num
  change _ ≤ (j-i)/i+5/t^3
  linear_combination bin + lo + top + er + lower + logq + slack

/-- The product-ratio correction at log(a)≥130, used for the short marked
    sieve, is verified with the paper's factor 1.000001. -/
theorem ratio_130 {C a b : ℝ} (hd : Dusart56 C) (P : Finset ℕ) (ha : Real.exp 130 ≤ a)
    (hab : a ≤ b) (hp : ∀ p ∈ P, p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b) :
    (V P)⁻¹ ≤ 1.000001*Real.log b/Real.log a := by
  have en : ((10000000:ℕ):ℝ) < Real.exp 130 := by
    have h := Real.pow_div_factorial_le_exp (130:ℝ) (by norm_num) 5
    norm_num [Nat.factorial_succ] at h
    norm_num; linarith
  have lower := en.trans_le ha
  have hlog : 130 ≤ Real.log a := (Real.le_log_iff_exp_le (by linarith)).mpr ha
  have er := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (2/5:ℝ)) (by norm_num : (0:ℝ)<130^3)
    (pow_le_pow_left₀ (by norm_num) hlog 3)
  have budget : (2/5:ℝ)/(Real.log a)^3+2*((10000000:ℕ):ℝ)⁻¹ ≤ Real.log (1+0.000001) :=
    (add_le_add_left er _).trans ((by norm_num : (2/5:ℝ)/130^3+2*((10000000:ℕ):ℝ)⁻¹ ≤
      2*0.000001/(0.000001+2)).trans (Real.le_log_one_add_of_nonneg (by norm_num)))
  convert ratio hd P hab ((by norm_num : (2278383:ℝ) ≤ ((10000000:ℕ):ℝ)).trans lower.le) (by decide) lower hp (by norm_num : (0:ℝ) ≤ 0.000001) budget using 1
  norm_num

end
end LegendreP2.MertensProduct
