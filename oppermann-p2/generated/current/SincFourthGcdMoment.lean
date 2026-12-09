import WeightedFrequencyCollision
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Arithmetic of the weighted equal-frequency kernel. The contribution
of distinct multiples already omits the reciprocal square of the first
multiple, which removes the quadratic counting correction. -/

namespace OppermannP2.SincFourthGcdMoment

open Real Finset
open PrefixFrequencyDiagonal (odds mem_odds)
open private weighted_distinct_charge from WeightedFrequencyCollision
open private odd_segment_harmonic from FrequencyCollisionWindow

noncomputable section

theorem odd_gcd_sharp {N a b : ℕ} (al : N ≤ a) (au : a < 2*N)
    (bl : N ≤ b) (bu : b < 2*N) (ao : Odd a) (bo : Odd b) (sep : a ≠ b) :
    Odd (a.gcd b) ∧ 5*(a.gcd b) < 2*N := by
  let g := a.gcd b
  let u := a/g
  let v := b/g
  have ag : u*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have bg : v*g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  obtain ⟨uOdd, gOdd⟩ := Nat.odd_mul.mp (ag ▸ ao : Odd (u*g))
  have vOdd : Odd v := (Nat.odd_mul.mp (bg ▸ bo : Odd (v*g))).1
  refine ⟨gOdd, ?_⟩
  by_contra! large
  have lt5 (z word : ℕ) (eq : z*g = word) (upper : word < 2*N) : z < 5 := by
    by_contra! zg
    have le := Nat.mul_le_mul_right g zg
    rw [eq] at le
    exact (not_lt_of_ge (large.trans le)) upper
  have uc := lt5 u a ag au
  have vc := lt5 v b bg bu
  have us : u = 1 ∨ u = 3 := by obtain ⟨k, hk⟩ := uOdd; omega
  have vs : v = 1 ∨ v = 3 := by obtain ⟨k, hk⟩ := vOdd; omega
  rcases us with us | us <;> rcases vs with vs | vs <;>
    rw [us] at ag <;> rw [vs] at bg <;> omega

def oddDivisors (N : ℕ) : Finset ℕ :=
  (range (2*N)).filter fun c => Odd c ∧ 5*c < 2*N

theorem divisor_card (N : ℕ) : (oddDivisors N).card ≤ (N+2)/5 := by
  have cover : oddDivisors N ⊆ odds ((N+2)/5) := by
    intro d hd
    obtain ⟨_, odd, cap⟩ := mem_filter.mp hd
    refine mem_odds.mpr ⟨?_,odd⟩
    obtain ⟨j, hj⟩ := odd
    omega
  exact (card_le_card cover).trans_eq (by simp [odds])

def pairTerm (w : ℕ → ℝ) (ab : ℕ × ℕ) : ℝ :=
  let c := ab.1.gcd ab.2
  (c:ℝ)/((ab.1:ℝ)*ab.2) * w c

/-- Group the distinct pairs by their true gcd, then enlarge each inner
sum to all distinct pairs divisible by that odd denominator. -/
theorem offdiag_le_weighted_divisors (S : Finset ℕ) {N : ℕ} (np : 0 < N)
    (short : ∀ d ∈ S, N ≤ d ∧ d < 2*N ∧ Odd d) (w : ℕ → ℝ) (wn : ∀ d, 0 ≤ w d) :
    (∑ ab ∈ S.offDiag, pairTerm w ab) ≤ ∑ d ∈ oddDivisors N,
      w d * ((log 2)^2/(4*(d:ℝ))+log 2/(N:ℝ)) := by
  classical
  let fee (d : ℕ) (ab : ℕ × ℕ) : ℝ :=
    if d ∣ ab.1 ∧ d ∣ ab.2 then (d:ℝ)/((ab.1:ℝ)*ab.2) else 0
  have gcd_in (ab : ℕ × ℕ) (hab : ab ∈ S.offDiag) : ab.1.gcd ab.2 ∈ oddDivisors N := by
    obtain ⟨a,b,ne⟩ := mem_offDiag.mp hab
    obtain ⟨al,au,ao⟩ := short _ a
    obtain ⟨bl,bu,bo⟩ := short _ b
    obtain ⟨odd,cap⟩ := odd_gcd_sharp al au bl bu ao bo ne
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), odd, cap⟩
  calc
    _ ≤ ∑ ab ∈ S.offDiag, ∑ d ∈ oddDivisors N,w d * fee d ab := by
      apply sum_le_sum
      intro ab hab
      have bound := single_le_sum (f := fun d => w d * fee d ab)
        (fun d _ => mul_nonneg (wn d) (by unfold fee; split <;> positivity)) (gcd_in ab hab)
      simpa [pairTerm, fee, Nat.gcd_dvd_left, Nat.gcd_dvd_right, mul_comm (w _)] using bound
    _ = ∑ d ∈ oddDivisors N, w d * ∑ ab ∈ S.offDiag, fee d ab := by
      simp only [mul_sum]
      exact sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have dp : 0 < d := by
        obtain ⟨j,hj⟩ := (mem_filter.mp hd).2.1
        omega
      exact mul_le_mul_of_nonneg_left (weighted_distinct_charge S np dp short) (wn d)

theorem odd_interval_reciprocal (D : Finset ℕ) {a b : ℝ} (ap : 0 < a)
    (support : ∀ d ∈ D, Odd d ∧ a ≤ (d:ℝ) ∧ (d:ℝ) ≤ b) :
    (∑ d ∈ D, (1:ℝ)/d) ≤ 1/a + max 0 (log (b/a))/2 := by
  classical
  by_cases nonempty : D.Nonempty
  · let m := D.min' nonempty
    let v := D.max' nonempty
    have hm : m ∈ D := min'_mem D nonempty
    have hv : v ∈ D := max'_mem D nonempty
    obtain ⟨lo,loEq⟩ := (support m hm).1
    obtain ⟨hi,hiEq⟩ := (support v hv).1
    have mv : m ≤ v := min'_le D v hv
    have lh : lo ≤ hi := by omega
    let emb : ℕ ↪ ℕ := ⟨fun j => 2*(lo+j)+1, by
      intro j k eq
      change 2*(lo+j)+1 = 2*(lo+k)+1 at eq
      omega⟩
    have point (j : ℕ) : emb j = 2*(lo+j)+1 := rfl
    have contains : D ⊆ (range (hi-lo+1)).map emb := by
      intro d hd
      obtain ⟨j,jEq⟩ := (support d hd).1
      have lower : m ≤ d := min'_le D d hd
      have upper : d ≤ v := le_max' D d hd
      refine mem_map.mpr ⟨j-lo,mem_range.mpr (by omega),?_⟩
      rw [point]
      omega
    have cap := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (1:ℝ)/d)
      contains (fun d _ _ => by positivity)
    rw [sum_map] at cap
    have compare := odd_segment_harmonic lo (hi-lo)
    have endpoint : (lo:ℝ)+((hi-lo:ℕ):ℝ)=hi := by exact_mod_cast Nat.add_sub_of_le lh
    have mR : (m:ℝ)=2*(lo:ℝ)+1 := by exact_mod_cast loEq
    have vR : (v:ℝ)=2*(hi:ℝ)+1 := by exact_mod_cast hiEq
    have mp : 0 < (m:ℝ) := ap.trans_le (support m hm).2.1
    have vp : 0 < (v:ℝ) := ap.trans_le (support v hv).2.1
    have bp : 0 < b := vp.trans_le (support v hv).2.2
    have logs : log (v:ℝ)-log (m:ℝ) ≤ max 0 (log (b/a)) := by
      rw [← log_div vp.ne' mp.ne']
      have logBound := log_le_log (div_pos vp mp) (div_le_div_of_nonneg_left vp.le ap
        (support m hm).2.1)
      have upper := log_le_log (div_pos vp ap)
        (div_le_div_of_nonneg_right (support v hv).2.2 ap.le)
      exact logBound.trans (upper.trans (le_max_right _ _))
    have first : (1:ℝ)/m ≤ 1/a := one_div_le_one_div_of_le ap (support m hm).2.1
    calc
      _ ≤ ∑ j ∈ range (hi-lo+1), (1:ℝ)/(2*((lo:ℝ)+j)+1) := by
        simpa only [point,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using cap
      _ ≤ _ := compare.trans (by rw [endpoint, ←mR, ←vR]; linarith only [first,logs])
  · rw [not_nonempty_iff_eq_empty.mp nonempty, sum_empty]
    exact add_nonneg (by positivity) (div_nonneg (le_max_left _ _) (by norm_num))

theorem sum_squared_le_cube (D : Finset ℕ) {b : ℝ} (b0 : 0 ≤ b)
    (support : ∀ d ∈ D, (d:ℝ) ≤ b) :
    (∑ d ∈ D, (d:ℝ)^2) ≤ (b+1)^3/3 := by
  let m := ⌊b⌋₊ + 1
  have subset : D ⊆ range m := fun d hd => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor (support d hd)))
  have h := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d:ℝ)^2) subset
    (fun d _ _ => sq_nonneg _)
  have telescoping : (∑ d ∈ range m, (d:ℝ)^2) ≤ (m:ℝ)^3/3 := by
    have each (d : ℕ) : (d:ℝ)^2 ≤ (((d:ℝ)+1)^3-(d:ℝ)^3)/3 := by
      nlinarith only [Nat.cast_nonneg (α:=ℝ) d, sq_nonneg (d:ℝ)]
    have summed := sum_le_sum (s:=range m) (fun d _ => each d)
    have telescope : (∑ d ∈ range m, (((d:ℝ)+1)^3-(d:ℝ)^3)/3) = (m:ℝ)^3/3 := by
      rw [← sum_div]
      simp only [← Nat.cast_succ]
      rw [sum_range_sub (fun d : ℕ => (d:ℝ)^3)]
      norm_num
    exact summed.trans_eq telescope
  have mBound : (m:ℝ) ≤ b+1 := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le b0]
  exact h.trans (telescoping.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) mBound 3) (by norm_num)))

#print axioms offdiag_le_weighted_divisors
#print axioms odd_interval_reciprocal

end
end OppermannP2.SincFourthGcdMoment
