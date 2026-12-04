module

public import LegendreP2.PreSieveTail
public import LegendreP2.PrimeMass

@[expose] public section

namespace LegendreP2.PreSieve
open Finset Cutpoints
noncomputable section

/-- Independence of arbitrary functions on disjoint sets of primes. -/
theorem disjoint_expect (B C : Finset ℕ) (h : Disjoint B C) (w : ℕ → ℝ)
    (f g : Finset ℕ → ℝ) :
    expect (B ∪ C) w (fun T => f (T ∩ B)*g (T ∩ C)) =
      expect B w f * expect C w g := by
  classical
  have inverse (T : Finset ℕ) (hT : T ⊆ B ∪ C) : T ∩ B ∪ T ∩ C = T := by
    ext p
    simp only [mem_union,mem_inter]
    grind
  have splits (S T : Finset ℕ) (hs : S ⊆ B) (ht : T ⊆ C) :
      (S ∪ T) ∩ B = S ∧ (S ∪ T) ∩ C = T := by
    have hh := disjoint_left.mp h
    constructor <;> ext p <;> simp only [mem_inter,mem_union] <;> grind
  have probs (S T : Finset ℕ) (hs : S ⊆ B) (ht : T ⊆ C) :
      mass (B ∪ C) (S ∪ T) w = mass B S w * mass C T w := by
    have hd := h.mono hs ht
    have hc : Disjoint (B \ S) (C \ T) := h.mono sdiff_subset sdiff_subset
    have he : (B ∪ C) \ (S ∪ T) = (B \ S) ∪ (C \ T) := by
      have hh := disjoint_left.mp h
      ext p
      simp only [mem_sdiff,mem_union]
      grind
    simp only [mass,he,prod_union hd,prod_union hc]
    ring
  unfold expect
  rw [sum_mul_sum, ←sum_product (f:=fun t : Finset ℕ × Finset ℕ =>
    mass B t.1 w * f t.1 * (mass C t.2 w * g t.2))]
  refine Finset.sum_bij' (fun T _ => (T ∩ B,T ∩ C)) (fun s _ => s.1 ∪ s.2) ?_ ?_ ?_ ?_ ?_
  · intro T _
    simp [inter_subset_right]
  · rintro ⟨S,T⟩ hs
    obtain ⟨hS,hT⟩ := mem_product.mp hs
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hS) (mem_powerset.mp hT))
  · intro T hT
    exact inverse T (mem_powerset.mp hT)
  · rintro ⟨S,T⟩ hs
    obtain ⟨hS,hT⟩ := mem_product.mp hs
    exact Prod.ext (splits S T (mem_powerset.mp hS) (mem_powerset.mp hT)).1
      (splits S T (mem_powerset.mp hS) (mem_powerset.mp hT)).2
  · intro T hT
    have hp := probs (T ∩ B) (T ∩ C) inter_subset_right inter_subset_right
    rw [inverse T (mem_powerset.mp hT)] at hp
    rw [hp]
    ring

/-- A finite set of primes bounded by x has reciprocal mass bounded by
the inclusive cumulative sum at its exact floor. -/
theorem le_cumulative {B : Finset ℕ} {x : ℝ} (hp : ∀ p ∈ B, p.Prime ∧ (p:ℝ) ≤ x) :
    (∑ p ∈ B, (p:ℝ)⁻¹) ≤ cumulative ⌊x⌋₊ := by
  calc
    _ = ∑ p ∈ B, term p := sum_congr rfl (fun p h => by simp [term,(hp p h).1])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun p h => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hp p h).2)))
      (by intro i _ _; unfold term; split <;> positivity)

private theorem exp_hundred : 2278383 ≤ Real.exp 100 := by
  rw [show Real.exp 100 = Real.exp 1^100 by simp]
  calc
    _ ≤ (2:ℝ)^100 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _

theorem small_prime_mass {C : ℝ} (hd : Dusart56 C) (hC : C ≤ 0.262)
    {B : Finset ℕ} (hp : ∀ p ∈ B, p.Prime ∧ (p:ℝ) ≤ Real.exp 100) :
    (∑ p ∈ B, (p:ℝ)⁻¹) < 6 := by
  have h := (abs_le.mp (hd _ exp_hundred)).2
  rw [Real.log_exp] at h
  have hl : Real.log 100 < 5 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    rw [show Real.exp 5 = Real.exp 1^5 by simp]
    calc
      _ < (2.7:ℝ)^5 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  linarith only [h,hl,hC,le_cumulative hp]

/-- The use of a slightly smaller lower endpoint includes a possible prime
exactly equal to z, even though the cumulative sums have inclusive endpoints. -/
theorem marked_prime_mass {C L : ℝ} (hd : Dusart56 C) (hL : 100000000 ≤ L)
    {B : Finset ℕ} (hp : ∀ p ∈ B, p.Prime ∧ Real.exp (L/8) ≤ p ∧ (p:ℝ) ≤ Real.exp (10*L/21)) :
    (∑ p ∈ B, (p:ℝ)⁻¹) < 2 := by
  let a := Real.exp (L/9)
  let b := Real.exp (10*L/21)
  have ha : 2278383 ≤ a := exp_hundred.trans (Real.exp_le_exp.mpr (by linarith))
  have hz : a < Real.exp (L/8) := Real.exp_lt_exp.mpr (by linarith)
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have hsub : B ⊆ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    intro p h
    obtain ⟨hpr,hl,hr⟩ := hp p h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (Real.exp_pos _).le).mpr (hz.trans_le hl),Nat.le_floor hr⟩,hpr⟩
  have hbound : (∑ p ∈ B, (p:ℝ)⁻¹) ≤ cumulative ⌊b⌋₊-cumulative ⌊a⌋₊ := by
    rw [←PrimeMass.bin_eq (Nat.floor_mono hab)]
    simpa only [one_div] using sum_le_sum_of_subset_of_nonneg hsub
      (f:=fun p : ℕ => (p:ℝ)⁻¹) (by intros; positivity)
  have h1 := (abs_le.mp (hd _ ha)).1
  have h2 := (abs_le.mp (hd _ (ha.trans hab))).2
  simp only [a,b,Real.log_exp] at h1 h2
  have err (x : ℝ) (hx : 10 ≤ x) : (1/5:ℝ)/x^3 ≤ 1/100 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hx 3
    linarith
  have hlogeq : Real.log (10*L/21) - Real.log (L/9) = Real.log (30/7) := by
    rw [←Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hlog : Real.log (30/7) < 1.8 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    have h := Real.sum_le_exp_of_nonneg (x:=1.8) (by norm_num) 3
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  linarith only [hbound,h1,h2,err (L/9) (by linarith),err (10*L/21) (by linarith),hlogeq,hlog]

private def correction (p : ℕ) : ℝ := if 2 ≤ p then ((p:ℝ)-1)⁻¹-(p:ℝ)⁻¹ else 0

private theorem correction_nonneg (p : ℕ) : 0 ≤ correction p := by
  unfold correction
  split_ifs with hp
  · have hb : (2:ℝ) ≤ p := by exact_mod_cast hp
    exact sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith))
  · exact le_rfl

private theorem correction_sum (N : ℕ) :
    ∑ p ∈ range (N+2), correction p = 1-((N:ℝ)+1)⁻¹ := by
  induction N with
  | zero => norm_num [sum_range_succ,correction]
  | succ n ih =>
    rw [Nat.succ_add,sum_range_succ,ih]
    simp only [correction,if_pos (by omega : 2 ≤ n+2)]
    push_cast
    ring_nf

/-- The telescoping correction from reciprocal-prime mass to the log
of the sieve product costs at most 1, uniformly in the finite prime set. -/
theorem product_log_upper (B : Finset ℕ) (hp : ∀ p ∈ B, p.Prime) :
    -Real.log (BlockSieve.V B) ≤ (∑ p ∈ B, (p:ℝ)⁻¹)+1 := by
  have pos (p : ℕ) (h : p ∈ B) : 0 < 1-(p:ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hp p h).one_lt))
  have each (p : ℕ) (h : p ∈ B) : -Real.log (1-(p:ℝ)⁻¹) ≤ (p:ℝ)⁻¹+correction p := by
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (pos p h))
    rw [Real.log_inv] at hlog
    calc
      _ ≤ (1-(p:ℝ)⁻¹)⁻¹-1 := hlog
      _ = _ := by
        rw [correction,if_pos (hp p h).two_le]
        field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ)-1 ≠ 0 by linarith]
        ring
  let N := B.sup id
  have hs : B ⊆ range (N+2) := by
    intro p h
    have hl : p ≤ N := le_sup (f:=id) h
    exact mem_range.mpr (by omega)
  have hcorr : (∑ p ∈ B, correction p) ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ range (N+2), correction p := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => correction_nonneg i)
      _ = _ := correction_sum N
      _ ≤ _ := sub_le_self _ (by positivity)
  unfold BlockSieve.V
  rw [Real.log_prod (fun p h => (pos p h).ne'), ←sum_neg_distrib]
  have hm := sum_le_sum each
  rw [sum_add_distrib] at hm
  linarith only [hm,hcorr]

/-- For the range used in the paper the first reciprocal-mass theorem
alone already implies V(z)>1/L; the stronger Mertens-product bound is unnecessary. -/
theorem sieve_product_margin {C L : ℝ} (hd : Dusart56 C) (hC : C ≤ 0.262)
    (hL : 100000000 ≤ L) {B : Finset ℕ}
    (hp : ∀ p ∈ B, p.Prime ∧ (p:ℝ) ≤ Real.exp (L/8)) :
    1/L < BlockSieve.V B := by
  have hpL : 0 < L := by linarith
  have hbase : 2278383 ≤ Real.exp (L/8) :=
    exp_hundred.trans (Real.exp_le_exp.mpr (by linarith))
  have hs := (abs_le.mp (hd _ hbase)).2
  rw [Real.log_exp] at hs
  have herr : (1/5:ℝ)/(L/8)^3 ≤ 1/10 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) (by linarith : 10 ≤ L/8) 3
    linarith only [h]
  have he : 2 < Real.log 8 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    rw [show Real.exp 2 = Real.exp 1^2 by simp]
    calc
      _ ≤ (2.7182818286:ℝ)^2 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
      _ < _ := by norm_num
  have hv : 0 < BlockSieve.V B := prod_pos fun p h => sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hp p h).1.one_lt))
  apply (Real.log_lt_log_iff (by positivity) hv).mp
  rw [one_div, Real.log_inv]
  rw [Real.log_div hpL.ne' (by norm_num)] at hs
  linarith only [product_log_upper B (fun p h => (hp p h).1),le_cumulative hp,hs,hC,herr,he]

/-- Loss after division by H V(z); cancellation of the positive mass H
leaves the scale stated in the paper. -/
theorem normalized_loss {L V δ : ℝ} (hL : 1 ≤ L) (hV : 1/L ≤ V) (_hδ : 0 ≤ δ)
    (herr : δ ≤ Real.exp (-30)*L^(-5/2:ℝ)) :
    4*δ*(1+L)/V ≤ 8*Real.exp (-30)/Real.sqrt L := by
  have hp : 0 < L := by linarith
  have hVp : 0 < V := (by positivity : 0 < 1/L).trans_le hV
  have hinv : V⁻¹ ≤ L := by
    simpa only [one_div,inv_inv] using (inv_anti₀ (by positivity : 0 < 1/L) hV)
  calc
    _ = 4*δ*(1+L)*V⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ 4*(Real.exp (-30)*L^(-5/2:ℝ))*(2*L)*L := by gcongr; linarith
    _ = 8*Real.exp (-30)*(L^(-5/2:ℝ)*L^(2:ℕ)) := by ring
    _ = _ := by
      rw [←Real.rpow_natCast, ←Real.rpow_add hp, Real.sqrt_eq_rpow, div_eq_mul_inv (8*Real.exp (-30)),
        ←Real.rpow_neg hp.le]
      norm_num

end
end LegendreP2.PreSieve
