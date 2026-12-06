import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! The diagonal in the two-frequency Cauchy expansion depends only on
reduced fractions. Its average size follows by counting odd multiples. -/

namespace OppermannP2.PrefixFrequencyDiagonal

open Finset
open scoped BigOperators

theorem reduced_numerator_dvd {a b k l : ℕ} (ap : 0 < a)
    (equal : k * b = l * a) : a / a.gcd b ∣ k := by
  let d := a.gcd b
  have dp : 0 < d := Nat.gcd_pos_of_pos_left b ap
  have da : d ∣ a := Nat.gcd_dvd_left a b
  have db : d ∣ b := Nat.gcd_dvd_right a b
  have normal : k * (b / d) = l * (a / d) := by
    apply Nat.mul_right_cancel dp
    simpa only [Nat.mul_assoc, Nat.div_mul_cancel da, Nat.div_mul_cancel db] using equal
  apply (Nat.coprime_div_gcd_div_gcd dp).dvd_of_dvd_mul_right
  rw [normal]
  exact dvd_mul_left _ _

/-- Positive frequency matches inject into the multiples of the reduced numerator. -/
theorem matching_pairs (F G : Finset ℕ) {a b T : ℕ} (ap : 0 < a)
    (positive : ∀ k ∈ F, 0 < k) (bounded : ∀ k ∈ F, k ≤ T) :
    ((F ×ˢ G).filter (fun kl => kl.1 * b = kl.2 * a)).card ≤ T / (a / a.gcd b) := by
  let u := a / a.gcd b
  have divides (kl : ℕ × ℕ) (h : kl ∈ (F ×ˢ G).filter (fun kl => kl.1 * b = kl.2 * a)) :
      u ∣ kl.1 := reduced_numerator_dvd ap (mem_filter.mp h).2
  have up : 0 < u := Nat.div_pos (Nat.gcd_le_left b ap) (Nat.gcd_pos_of_pos_left b ap)
  have count := card_le_card_of_injOn (t := Icc 1 (T / u)) (s := (F ×ˢ G).filter
    (fun kl => kl.1 * b = kl.2 * a)) (fun kl => kl.1 / u)
    (fun kl hk => by
      have hf := (mem_product.mp (mem_filter.mp hk).1).1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (positive _ hf) (divides _ hk)) up,
        Nat.div_le_div_right (bounded _ hf)⟩)
    (fun kl hk xy hx eq => by
      have first : kl.1 = xy.1 := by
        simpa only [Nat.div_mul_cancel (divides _ hk), Nat.div_mul_cancel (divides _ hx)] using
          congrArg (fun t : ℕ => t * u) eq
      refine Prod.ext first (Nat.mul_right_cancel ap ?_)
      rw [← (mem_filter.mp hk).2, ← (mem_filter.mp hx).2, first])
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using count

def odds (N : ℕ) : Finset ℕ := (range N).map ⟨fun i => 2 * i + 1, by
  intro i j h
  change 2 * i + 1 = 2 * j + 1 at h
  omega⟩

theorem mem_odds {N n : ℕ} : n ∈ odds N ↔ n < 2 * N ∧ Odd n := by
  simp only [odds, mem_map, mem_range]
  change (∃ k : ℕ, k < N ∧ 2 * k + 1 = n) ↔ _
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨by omega, ⟨k, by omega⟩⟩
  · rintro ⟨hn, k, hk⟩
    exact ⟨k, by omega, by omega⟩

private theorem odd_multiples {N d : ℕ} (dp : 0 < d) :
    ((odds N).filter (fun n => d ∣ n)).card ≤ N / d + 1 := by
  have quotient_odd {n : ℕ} (hn : n ∈ (odds N).filter (fun n => d ∣ n)) : Odd (n / d) := by
    have h := (mem_odds.mp (mem_filter.mp hn).1).2
    rw [← Nat.div_mul_cancel (mem_filter.mp hn).2] at h
    exact (Nat.odd_mul.mp h).1
  have count := card_le_card_of_injOn (t := range (N / d + 1))
    (s := (odds N).filter (fun n => d ∣ n)) (fun n => (n / d) / 2)
    (fun n hn => by
      have h : ((n / d) / 2) * 2 ≤ n / d := Nat.div_mul_le_self _ _
      have mul := Nat.mul_le_mul_right d h
      rw [Nat.div_mul_cancel (mem_filter.mp hn).2, Nat.mul_assoc, Nat.mul_comm 2 d,
        ← Nat.mul_assoc] at mul
      have upper := (mem_odds.mp (mem_filter.mp hn).1).1
      have bound : ((n / d) / 2) * d ≤ N := by omega
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le dp).mpr bound)))
    (fun n hn m hm eq => by
      change n / d / 2 = m / d / 2 at eq
      obtain ⟨i, hi⟩ := quotient_odd hn
      obtain ⟨j, hj⟩ := quotient_odd hm
      have same : n / d = m / d := by omega
      simpa only [Nat.div_mul_cancel (mem_filter.mp hn).2,
        Nat.div_mul_cancel (mem_filter.mp hm).2] using congrArg (fun t : ℕ => t * d) same)
  simpa only [card_range] using count

private theorem odd_harmonic_succ (N : ℕ) :
    (∑ i ∈ range (N + 1), (1 : ℝ) / (2 * i + 1)) ≤ 1 + Real.log (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have tp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have nextp : (0 : ℝ) < (N : ℝ) + 1 + 1 := by positivity
    have quotient : (1 : ℝ) + 1 / ((N : ℝ) + 1) = ((N : ℝ) + 1 + 1) / ((N : ℝ) + 1) := by
      field_simp
    have step : (1 : ℝ) / (2 * ((N : ℝ) + 1) + 1) ≤
        (Real.log ((N : ℝ) + 1 + 1) - Real.log ((N : ℝ) + 1)) / 2 := by
      have lower := Real.lt_log_one_add_of_pos (one_div_pos.mpr tp)
      have identity : 2 * (1 / ((N : ℝ) + 1)) / (1 / ((N : ℝ) + 1) + 2) =
          2 * (1 / (2 * ((N : ℝ) + 1) + 1)) := by field_simp; ring
      rw [identity, quotient, Real.log_div nextp.ne' tp.ne'] at lower
      linarith
    rw [sum_range_succ]
    push_cast
    linarith

private theorem odd_harmonic {N : ℕ} (p : 0 < N) :
    (∑ d ∈ odds N, (1 : ℝ) / d) ≤ 1 + Real.log N / 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [odds, sum_map]
  change (∑ i ∈ range (n + 1), (1 : ℝ) / (↑(2 * i + 1 : ℕ))) ≤ _
  simpa using odd_harmonic_succ n

private theorem odd_sum (N : ℕ) : (∑ d ∈ odds N, (d : ℝ)) = (N : ℝ)^2 := by
  rw [odds, sum_map]
  change (∑ i ∈ range N, (↑(2 * i + 1 : ℕ) : ℝ)) = _
  push_cast
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- A uniform real bound for the diagonal gcd moment. The factor one half
in the logarithm comes from summing only over odd common divisors. -/
theorem odd_gcd_sum {N : ℕ} (p : 0 < N) :
    (∑ a ∈ odds N, ∑ b ∈ odds N, (a.gcd b : ℝ)) ≤
      (N : ℝ)^2 * (4 + Real.log N / 2) := by
  let D := odds N
  let fee (a b d : ℕ) : ℝ := if d ∣ a ∧ d ∣ b then (d : ℝ) else 0
  have gcd_mem {a b : ℕ} (ha : a ∈ D) : a.gcd b ∈ D := by
    obtain ⟨small, odd⟩ := mem_odds.mp ha
    have ap : 0 < a := by obtain ⟨i, hi⟩ := odd; omega
    have hd : Odd (a.gcd b) := by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left a b)] at odd
      exact (Nat.odd_mul.mp odd).2
    exact mem_odds.mpr ⟨(Nat.gcd_le_left b ap).trans_lt small, hd⟩
  have charge {a b : ℕ} (aD : a ∈ D) : (a.gcd b : ℝ) ≤ ∑ d ∈ D, fee a b d := by
    have face := single_le_sum (f := fee a b) (fun k _ => by unfold fee; split <;> positivity)
      (gcd_mem (b := b) aD)
    simpa [fee, Nat.gcd_dvd_left, Nat.gcd_dvd_right] using face
  have interchange : (∑ a ∈ D, ∑ b ∈ D, ∑ d ∈ D, fee a b d) =
      ∑ d ∈ D, ∑ a ∈ D, ∑ b ∈ D, fee a b d := by
    calc
      _ = ∑ a ∈ D, ∑ d ∈ D, ∑ b ∈ D, fee a b d := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  have fibre (d : ℕ) (hd : d ∈ D) : (∑ a ∈ D, ∑ b ∈ D, fee a b d) ≤
      (N : ℝ)^2 / d + 2 * N + d := by
    have dp : 0 < d := by obtain ⟨i, hi⟩ := (mem_odds.mp hd).2; omega
    have dr : (0 : ℝ) < d := by exact_mod_cast dp
    let C := D.filter (fun n => d ∣ n)
    have equality : (∑ a ∈ D, ∑ b ∈ D, fee a b d) = (d : ℝ) * (C.card : ℝ)^2 := by
      have rewrite (a b : ℕ) : fee a b d = (d : ℝ) * (if d ∣ a then 1 else 0) *
          (if d ∣ b then 1 else 0) := by unfold fee; split_ifs <;> simp_all
      have factors : (∑ n ∈ D, if d ∣ n then (1 : ℝ) else 0) = C.card := by
        rw [← sum_filter]
        simp [C]
      simp_rw [rewrite, ← mul_sum, ← sum_mul, ← mul_sum, factors]
      ring
    have cast_bound : (C.card : ℝ) ≤ (N : ℝ) / d + 1 := by
      have hc : C.card ≤ N / d + 1 := odd_multiples dp
      have cast : (C.card : ℝ) ≤ (↑(N / d) : ℝ) + 1 := by exact_mod_cast hc
      have quot : (↑(N / d) : ℝ) ≤ (N : ℝ) / d := by
        apply (le_div_iff₀ dr).mpr
        exact_mod_cast Nat.div_mul_le_self N d
      linarith
    rw [equality]
    calc
      _ ≤ (d : ℝ) * ((N : ℝ) / d + 1)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cast_bound 2) dr.le
      _ = _ := by field_simp; ring
  have release : (∑ d ∈ D, ((N : ℝ)^2 / d + 2 * N + d)) =
      (N : ℝ)^2 * (∑ d ∈ D, (1 : ℝ) / d) + 3 * (N : ℝ)^2 := by
    have dc : D.card = N := by simp [D, odds]
    rw [sum_add_distrib, sum_add_distrib]
    simp only [sum_const, nsmul_eq_mul, dc, D, odd_sum]
    rw [mul_sum]
    have same : (∑ d ∈ odds N, (N : ℝ)^2 / d) =
        ∑ d ∈ odds N, (N : ℝ)^2 * (1 / d) := sum_congr rfl fun _ _ => by ring
    rw [same]
    ring
  calc
    _ ≤ (∑ a ∈ D, ∑ b ∈ D, ∑ d ∈ D, fee a b d) := sum_le_sum fun a ha =>
      sum_le_sum fun _ _ => charge ha
    _ = _ := interchange
    _ ≤ (∑ d ∈ D, ((N : ℝ)^2 / d + 2 * N + d)) := sum_le_sum fibre
    _ = _ := release
    _ ≤ _ := by
      have cap := mul_le_mul_of_nonneg_left (odd_harmonic p) (sq_nonneg (N : ℝ))
      linarith

private theorem matching_pairs_cast (F : Finset ℕ) {a b T : ℕ} (ap : 0 < a)
    (positive : ∀ k ∈ F, 0 < k) (bounded : ∀ k ∈ F, k ≤ T) :
    (↑(((F ×ˢ F).filter (fun kl => kl.1 * b = kl.2 * a)).card) : ℝ) ≤
      (T : ℝ) / a * (a.gcd b : ℝ) := by
  let u := a / a.gcd b
  have up : 0 < u := Nat.div_pos (Nat.gcd_le_left b ap) (Nat.gcd_pos_of_pos_left b ap)
  have ur : (0 : ℝ) < u := by exact_mod_cast up
  have ar : (0 : ℝ) < a := by exact_mod_cast ap
  have bound := matching_pairs (b := b) F F ap positive bounded
  have count : (↑(((F ×ˢ F).filter (fun kl => kl.1 * b = kl.2 * a)).card) : ℝ) ≤
      (↑(T / u) : ℝ) := by exact_mod_cast bound
  have divide : (↑(T / u) : ℝ) ≤ (T : ℝ) / u := by
    apply (le_div_iff₀ ur).mpr
    exact_mod_cast Nat.div_mul_le_self T u
  have exact_division : (u : ℝ) * (a.gcd b : ℝ) = (a : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have equality : (T : ℝ) / u = (T : ℝ) / a * (a.gcd b : ℝ) := by
    field_simp
    rw [← exact_division]
    ring
  exact (count.trans divide).trans_eq equality

/-- Total matches of `k/a = l/b` with odd `a,b` in a short box.
`T` is an upper bound on the positive frequencies in `F`. -/
theorem box_matches (S F : Finset ℕ) {N T : ℕ} (np : 0 < N)
    (short : ∀ a ∈ S, N ≤ a ∧ a < 2 * N ∧ Odd a)
    (positive : ∀ k ∈ F, 0 < k) (bounded : ∀ k ∈ F, k ≤ T) :
    (↑((((S ×ˢ F) ×ˢ (S ×ˢ F)).filter
      (fun p => p.1.2 * p.2.1 = p.2.2 * p.1.1)).card) : ℝ) ≤
      (T : ℝ) * N * (4 + Real.log N / 2) := by
  let count (a b : ℕ) := ((F ×ˢ F).filter (fun kl => kl.1 * b = kl.2 * a)).card
  have equality : (((S ×ˢ F) ×ˢ (S ×ˢ F)).filter
      (fun p => p.1.2 * p.2.1 = p.2.2 * p.1.1)).card = ∑ a ∈ S, ∑ b ∈ S, count a b := by
    simp_rw [count, card_eq_sum_ones, sum_filter, sum_product]
    apply sum_congr rfl
    intro a _
    exact sum_comm
  have nr : (0 : ℝ) < N := by exact_mod_cast np
  have per_pair (a : ℕ) (ha : a ∈ S) (b : ℕ) : (count a b : ℝ) ≤
      ((T : ℝ) / N) * (a.gcd b : ℝ) := by
    have lower := (short a ha).1
    have ar : (N : ℝ) ≤ a := by exact_mod_cast lower
    apply (matching_pairs_cast F (np.trans_le lower) positive bounded).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg T) nr ar)
      (Nat.cast_nonneg _)
  have incl : S ⊆ odds N := fun a ha => mem_odds.mpr (short a ha).2
  have all : (∑ a ∈ S, ∑ b ∈ S, (a.gcd b : ℝ)) ≤
      ∑ a ∈ odds N, ∑ b ∈ odds N, (a.gcd b : ℝ) := by
    apply (sum_le_sum (fun a _ => sum_le_sum_of_subset_of_nonneg incl
      (fun b _ _ => Nat.cast_nonneg (a.gcd b)))).trans
    exact sum_le_sum_of_subset_of_nonneg incl fun _ _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [equality]
  push_cast
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ((T : ℝ) / N) * (a.gcd b : ℝ) :=
      sum_le_sum fun a ha => sum_le_sum fun b _ => per_pair a ha b
    _ = ((T : ℝ) / N) * ∑ a ∈ S, ∑ b ∈ S, (a.gcd b : ℝ) := by simp_rw [mul_sum]
    _ ≤ ((T : ℝ) / N) * ((N : ℝ)^2 * (4 + Real.log N / 2)) :=
      mul_le_mul_of_nonneg_left (all.trans (odd_gcd_sum np)) (by positivity)
    _ = _ := by field_simp

#print axioms matching_pairs
#print axioms odd_gcd_sum
#print axioms box_matches

end OppermannP2.PrefixFrequencyDiagonal
