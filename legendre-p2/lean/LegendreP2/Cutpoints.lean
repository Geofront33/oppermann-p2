module

public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section

namespace LegendreP2.Cutpoints

noncomputable section

def term (p : ℕ) : ℝ := if p.Prime then 1/p else 0

def cumulative (n : ℕ) := ∑ p ∈ Finset.range (n+1), term p

def mass (base n : ℕ) := cumulative n - cumulative base

private theorem term_nonneg (p : ℕ) : 0 ≤ term p := by
  unfold term; split <;> positivity

private theorem cumulative_mono : Monotone cumulative := by
  intro i j h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun x _ _ => term_nonneg x)

theorem exists_mass_ge (base : ℕ) (t : ℝ) : ∃ n : ℕ, base ≤ n ∧ t ≤ mass base n := by
  by_contra! h
  apply not_summable_one_div_on_primes
  have eqn : Set.indicator {p : ℕ | p.Prime} (fun p : ℕ => (1:ℝ)/p) = term := by
    funext p
    by_cases h : p.Prime <;> simp [term, Set.indicator, h]
  rw [eqn]
  apply summable_of_sum_range_le term_nonneg (c := cumulative base + t)
  intro n
  let k := max base n
  have hl := h k (le_max_left ..)
  have hs : ∑ i ∈ Finset.range n, term i ≤ cumulative k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by dsimp [k]; omega))
      (fun x _ _ => term_nonneg x)
  unfold mass at hl; linarith

/-- The first integer at or above base where the actual prime mass reaches t. -/
def cut (base : ℕ) (t : ℝ) := Nat.find (exists_mass_ge base t)

def excess (base : ℕ) (t : ℝ) := mass base (cut base t) - t

private theorem cut_spec (base : ℕ) (t : ℝ) :
    base ≤ cut base t ∧ t ≤ mass base (cut base t) := Nat.find_spec (exists_mass_ge base t)

private theorem cut_min {base m : ℕ} {t : ℝ} (hb : base ≤ m) (ht : t ≤ mass base m) :
    cut base t ≤ m := Nat.find_min' (exists_mass_ge base t) ⟨hb,ht⟩

theorem cut_mono (base : ℕ) : Monotone (cut base) := by
  intro s t h
  exact cut_min (cut_spec base t).1 (h.trans (cut_spec base t).2)

@[simp] theorem cut_zero (base : ℕ) : cut base 0 = base :=
  le_antisymm (cut_min le_rfl (by simp [mass])) (cut_spec base 0).1

/-- Every positive cut is genuinely a prime. Its jump above the target is
    strictly smaller than that prime's reciprocal. -/
theorem cut_prime_and_excess (base : ℕ) {t : ℝ} (ht : 0 < t) :
    (cut base t).Prime ∧ 0 ≤ excess base t ∧ excess base t < 1/(cut base t:ℝ) := by
  have hs := cut_spec base t
  have hne : cut base t ≠ base := by
    rintro h; rw [h] at hs; simp [mass] at hs; linarith
  have hgt : base < cut base t := by omega
  have prev : mass base (cut base t-1) < t := by
    by_contra! hn
    have := cut_min (by omega : base ≤ cut base t-1) hn
    omega
  have add : mass base (cut base t) = mass base (cut base t-1) + term (cut base t) := by
    have eqn : cut base t-1+1 = cut base t := by omega
    unfold mass cumulative
    rw [eqn, Finset.sum_range_succ]
    ring
  have hp : (cut base t).Prime := by
    by_contra h
    simp [term,h] at add
    linarith [hs.2]
  refine ⟨hp, sub_nonneg.mpr hs.2, ?_⟩
  simp only [term, if_pos hp] at add
  unfold excess; linarith

/-- This equality is about actual prime reciprocals between two successive
    mass thresholds. It also covers the sentinel at t=0. -/
theorem actual_mass_between (base : ℕ) {s t : ℝ} (hst : s ≤ t) :
    (∑ p ∈ (Finset.Ioc (cut base s) (cut base t)).filter Nat.Prime, (1:ℝ)/p) =
      t-s + excess base t - excess base s := by
  have hst' := cut_mono base hst
  have ei : Finset.Ioc (cut base s) (cut base t) =
      Finset.Ico (cut base s+1) (cut base t+1) := by ext i; simp
  rw [Finset.sum_filter, ei]
  change (∑ p ∈ Finset.Ico (cut base s+1) (cut base t+1), term p) = _
  rw [Finset.sum_Ico_eq_sub _ (by omega)]
  unfold excess mass cumulative
  ring

/-- A lower and upper comparison for the cumulative mass locates the actual
    prime, including when one of the real comparison endpoints is an integer. -/
theorem locate {base : ℕ} {t lo hi : ℝ} (hbase : (base:ℝ) ≤ hi)
    (hl : mass base ⌊lo⌋₊ < t) (hu : t ≤ mass base ⌊hi⌋₊) :
    lo < cut base t ∧ (cut base t:ℝ) ≤ hi := by
  constructor
  · apply Nat.lt_of_floor_lt
    by_contra! h
    have hs := cumulative_mono h
    have hspec := (cut_spec base t).2
    unfold mass at hl hspec; linarith
  · exact (Nat.cast_le.mpr (cut_min (Nat.le_floor hbase) hu)).trans
      (Nat.floor_le ((Nat.cast_nonneg base).trans hbase))

/-- Dusart 5.6 in precisely the convention used by the finite-volume code. -/
def Dusart56 (C : ℝ) : Prop := ∀ x : ℝ, 2278383 ≤ x →
  |cumulative ⌊x⌋₊ - Real.log (Real.log x) - C| ≤ (1/5:ℝ)/(Real.log x)^3

def edge (u : ℝ) := (2:ℝ)^(u/128)
def target (u : ℝ) := Real.log (u/3200)

private theorem edge_base : edge 3200 = (2^25:ℕ) := by
  norm_num [edge, show (3200:ℝ)/128=(25:ℕ) by norm_num, Real.rpow_natCast]

private theorem edge_mono : Monotone edge := fun _ _ h =>
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right h (by norm_num))

/-- Convert the published pointwise estimate to the uniform mass error used to
    choose all implicit blocks, with the base endpoint contribution included. -/
theorem mass_edge {C : ℝ} (dusart : Dusart56 C) {u : ℝ} (hu : 3200 ≤ u) :
    |mass (2^25) ⌊edge u⌋₊ - target u| < 1/12001 := by
  have R : 0 < Real.log 2 := by positivity
  have hlog (v : ℝ) : Real.log (edge v) = v/128 * Real.log 2 :=
    Real.log_rpow (by norm_num) _
  have hmin (v : ℝ) (hv : 3200 ≤ v) : 25*(0.69:ℝ) ≤ Real.log (edge v) := by
    rw [hlog]
    have h := mul_le_mul_of_nonneg_right (show (25:ℝ) ≤ v/128 by linarith) R.le
    linarith [Real.log_two_gt_d9]
  have bound (v : ℝ) (hv : 3200 ≤ v) :
      (1/5:ℝ)/(Real.log (edge v))^3 ≤ (1/5:ℝ)/(25*0.69)^3 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact pow_le_pow_left₀ (by norm_num) (hmin v hv) 3
  have estimate (v : ℝ) (hv : 3200 ≤ v) :
      |cumulative ⌊edge v⌋₊ - Real.log (Real.log (edge v)) - C| ≤
        (1/5:ℝ)/(25*0.69)^3 := by
    apply (dusart _ _).trans (bound v hv)
    have := edge_mono hv
    rw [edge_base] at this; exact le_trans (by norm_num) this
  have hdiff : Real.log (Real.log (edge u)) - Real.log (Real.log (edge 3200)) = target u := by
    rw [hlog, hlog, ← Real.log_div (by positivity) (by positivity)]
    unfold target
    congr 1
    field_simp
  have h1 := abs_le.mp (estimate u hu)
  have h2 := abs_le.mp (estimate 3200 le_rfl)
  rw [edge_base, Nat.floor_natCast] at h2
  rw [edge_base] at hdiff
  unfold mass
  have err : 2*((1/5:ℝ)/(25*0.69)^3) < 1/12001 := by norm_num
  rw [← hdiff]
  apply abs_lt.mpr
  constructor
  · linear_combination h1.1 + h2.2 + err
  · linear_combination h1.2 + h2.1 + err

/-- A multiplicative displacement of 1/12000 in score gives more than the
    1/12001 error budget on both sides of the threshold. -/
theorem locate_score {C : ℝ} (dusart : Dusart56 C) {v b : ℝ}
    (hbase : 3200 ≤ v-b) (hpos : 0 < v) (hstep : v/12000 ≤ b) :
    edge (v-b) < cut (2^25) (target v) ∧ (cut (2^25) (target v):ℝ) ≤ edge (v+b) := by
  have hb : 0 < b := by linarith
  have hm : 0 < v-b := by linarith
  have hp : 0 < v+b := by linarith
  have hbh : 3200 ≤ v+b := by linarith
  have el := abs_lt.mp (mass_edge dusart hbase)
  have er := abs_lt.mp (mass_edge dusart hbh)
  have hlog_frac {x : ℝ} (hx : 0 < x) (hlt : x < 1) :
      Real.log x < x-1 := Real.log_lt_sub_one_of_pos hx hlt.ne
  have hlo := hlog_frac (div_pos hm hpos) ((div_lt_one hpos).mpr (by linarith))
  have hhi := hlog_frac (div_pos hpos hp) ((div_lt_one hp).mpr (by linarith))
  have hl' : (v-b)/v - 1 ≤ -(1/12001:ℝ) := by
    have h : (v-b)/v ≤ 1-1/12001 := (div_le_iff₀ hpos).mpr (by linarith)
    linarith
  have hr' : v/(v+b) - 1 ≤ -(1/12001:ℝ) := by
    have h : v/(v+b) ≤ 1-1/12001 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  rw [Real.log_div hm.ne' hpos.ne'] at hlo
  rw [Real.log_div hpos.ne' hp.ne'] at hhi
  apply locate
  · rw [← edge_base]; exact edge_mono hbh
  · unfold target at *
    rw [Real.log_div hm.ne' (by norm_num)] at el
    rw [Real.log_div hpos.ne' (by norm_num)]
    linear_combination el.2 + hlo + hl'
  · unfold target at *
    rw [Real.log_div hp.ne' (by norm_num)] at er
    rw [Real.log_div hpos.ne' (by norm_num)]
    exact le_of_lt (by linear_combination er.1 + hhi + hr')

/-- The literal block of primes represented by two successive implicit scores. -/
def block (u v : ℝ) : Finset ℕ :=
  (Finset.Ioc (cut (2^25) (target u)) (cut (2^25) (target v))).filter Nat.Prime

private theorem score_nonneg {u : ℝ} (hu : 3200 ≤ u) : 0 ≤ target u :=
  Real.log_nonneg (by linarith : (1:ℝ) ≤ u/3200)

private theorem excess_le {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ excess (2^25) t ∧ excess (2^25) t ≤ 1 / (cut (2^25) t : ℝ) := by
  rcases ht.eq_or_lt with h | h
  · subst t; simp [excess, mass]
  · obtain ⟨_,h₁,h₂⟩ := cut_prime_and_excess (2^25) h
    exact ⟨h₁,h₂.le⟩

/-- Log-free bounds for the mass of each actual prime block. The left
    sentinel has precisely zero excess, as used in the first program row. -/
theorem block_mass_bounds {u v X Y : ℝ} (hu : 3200 ≤ u) (hv : u ≤ v)
    (hx : 0 < X) (hy : 0 < Y)
    (hX : X ≤ cut (2^25) (target u)) (hY : Y ≤ cut (2^25) (target v)) :
    let δ := (v-u)/u
    let E := ∑ p ∈ block u v, (1:ℝ)/p
    δ - δ^2/2 - (if u=3200 then 0 else 1/X) ≤ E ∧ E ≤ δ + 1/Y := by
  dsimp only
  have up : 0 < u := by linarith
  have vp : 0 < v := up.trans_le hv
  let δ := (v-u)/u
  have dpos : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hv) up.le
  have htarget : target u ≤ target v :=
    Real.log_le_log (div_pos up (by norm_num)) (div_le_div_of_nonneg_right hv (by norm_num))
  have hdiff : target v-target u = Real.log (1+δ) := by
    simp only [target, Real.log_div vp.ne' (by norm_num : (3200:ℝ) ≠ 0),
      Real.log_div up.ne' (by norm_num : (3200:ℝ) ≠ 0)]
    rw [sub_sub_sub_cancel_right, ← Real.log_div vp.ne' up.ne']
    congr 1
    dsimp [δ]; field_simp; ring
  have hm := actual_mass_between (2^25) htarget
  rw [hdiff] at hm
  change (∑ p ∈ block u v, (1:ℝ)/p) = _ at hm
  have eu := excess_le (score_nonneg hu)
  have ev := excess_le (score_nonneg (hu.trans hv))
  have el : excess (2^25) (target u) ≤ (if u=3200 then 0 else 1/X) := by
    split_ifs with he
    · rw [he]; norm_num [target, excess, mass]
    · exact eu.2.trans (one_div_le_one_div_of_le hx hX)
  have er := ev.2.trans (one_div_le_one_div_of_le hy hY)
  have lw : δ-δ^2/2 ≤ Real.log (1+δ) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg dpos)
    apply (le_div_iff₀ (by linarith : 0 < δ+2)).mpr
    nlinarith [pow_nonneg dpos 3]
  have hi : Real.log (1+δ) ≤ δ := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1+δ)
  change δ-δ^2/2-_ ≤ _ ∧ _ ≤ δ+1/Y
  constructor
  · linear_combination lw + el + ev.1 - hm
  · linear_combination hi + eu.1 + er + hm

/-- Consecutive intervals have no shared prime, even if cuts coincide. -/
theorem block_disjoint (u v w : ℝ) : Disjoint (block u v) (block v w) := by
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  exact (not_lt_of_ge (Finset.mem_Ioc.mp (Finset.mem_filter.mp h₁).1).2)
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp h₂).1).1

end
end LegendreP2.Cutpoints
