module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic

@[expose] public section

namespace LegendreP2

/-- Unnormalised triangular mass of a translated lattice of spacing `d`. -/
noncomputable def latticeTent (A d b : ℝ) : ℝ :=
  ∑' k : ℤ, max 0 (A - |(k : ℝ) * d + b|)

private def halfTent (A d b : ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (q + 1), max 0 (A - b - (j : ℝ) * d)

private theorem halfTent_step {A d b : ℝ} (hab : 0 ≤ A + d - b) (q : ℕ) :
    halfTent (A + d) d b (q + 1) = halfTent A d b q + (A + d - b) := by
  unfold halfTent
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right hab]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  congr 1
  ring

private theorem tent_formula {d b r : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (hb' : b ≤ d)
    (hr : 0 ≤ r) (q : ℕ) :
    d * (halfTent ((q : ℝ) * d + r) d b q +
         halfTent ((q : ℝ) * d + r) d (d - b) q) - ((q : ℝ) * d + r)^2 =
      d * (max 0 (r - b) + max 0 (r - (d - b))) - r^2 := by
  induction q with
  | zero => simp [halfTent]
  | succ q ih =>
    have hq : 0 ≤ (q : ℝ) * d := mul_nonneg (by positivity) hd
    have eq' : ((q + 1 : ℕ) : ℝ) * d + r = ((q : ℝ) * d + r) + d := by
      push_cast
      ring
    rw [eq', halfTent_step (by linarith), halfTent_step (by linarith)]
    linarith only [ih]

private theorem sum_halfTent {d b r : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (hr : r ≤ d)
    (q : ℕ) : HasSum (fun j : ℕ => max 0 (((q : ℝ) * d + r) - b - (j : ℝ) * d))
      (halfTent ((q : ℝ) * d + r) d b q) := by
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  simp only [Finset.mem_range, not_lt] at hj
  have h : (q : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
  exact max_eq_left (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) hd, hb, hr])

private theorem latticeTent_formula {d b r : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (hb' : b ≤ d)
    (hr : 0 ≤ r) (hr' : r ≤ d) (q : ℕ) :
    d * latticeTent ((q : ℝ) * d + r) d b - ((q : ℝ) * d + r)^2 =
      d * (max 0 (r - b) + max 0 (r - (d - b))) - r^2 := by
  let A : ℝ := (q : ℝ) * d + r
  let f (i : ℤ) := max 0 (A - |(i : ℝ) * d + b|)
  have hp : HasSum (fun j : ℕ => f j) (halfTent A d b q) := by
    convert sum_halfTent hd hb hr' q using 1
    funext j
    dsimp [f, A]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    congr 1
    ring
  have hn : HasSum (fun j : ℕ => f (-(j + 1))) (halfTent A d (d-b) q) := by
    convert sum_halfTent hd (sub_nonneg.mpr hb') hr' q using 1
    funext j
    dsimp [f, A]
    push_cast
    rw [abs_of_nonpos (by nlinarith only [hb', mul_nonneg (Nat.cast_nonneg j) hd])]
    congr 1
    ring
  have h := (hp.of_nat_of_neg_add_one hn).tsum_eq
  change latticeTent A d b = _ at h
  rw [show (q : ℝ) * d + r = A from rfl, h]
  exact tent_formula hd hb hb' hr q

private theorem tent_sides {d b r : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (hb' : b ≤ d)
    (hr : 0 ≤ r) (hr' : r ≤ d) :
    let err := d * (max 0 (r-b) + max 0 (r-(d-b))) - r^2;
    -(min r (d-r))^2 ≤ err ∧ err ≤ r*(d-r) := by
  let t := max 0 (r-b) + max 0 (r-(d-b))
  have htop : t ≤ r := by dsimp [t]; (repeat' rw [max_def]); split_ifs <;> linarith
  have hbot : 2*r-d ≤ t := by
    dsimp [t]
    linarith only [le_max_right 0 (r-b), le_max_right 0 (r-(d-b))]
  have hzero : 0 ≤ t := add_nonneg (le_max_left ..) (le_max_left ..)
  change -(min r (d-r))^2 ≤ d*t-r^2 ∧ d*t-r^2 ≤ r*(d-r)
  constructor
  · by_cases h : r ≤ d-r
    · rw [min_eq_left h]
      linarith only [mul_nonneg hd hzero]
    · rw [min_eq_right (le_of_not_ge h)]
      nlinarith only [mul_nonneg hd (sub_nonneg.mpr hbot)]
  · nlinarith only [mul_nonneg hd (sub_nonneg.mpr htop)]

/-- For a radius of `q` complete periods plus `r`, the two one-sided error
bounds are uniform in the lattice shift. This is the finite-band certificate's
single-modulus estimate before normalization. -/
theorem latticeTent_signed_discrepancy {d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hr' : r ≤ d)
    (q : ℕ) (c : ℝ) :
    let A := (q : ℝ)*d + r;
    -(min r (d-r))^2 ≤ d * latticeTent A d c - A^2 ∧
      d * latticeTent A d c - A^2 ≤ r*(d-r) := by
  let A := (q : ℝ)*d + r
  let k := ⌊c/d⌋
  let b := c-(k : ℝ)*d
  have hb : 0 ≤ b := sub_nonneg.mpr ((le_div_iff₀ hd).mp (Int.floor_le (c/d)))
  have hb' : b ≤ d := by
    have h := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (c/d))
    dsimp [b,k]; linarith
  have shift : latticeTent A d c = latticeTent A d b := by
    let f (i : ℤ) := max 0 (A - |(i : ℝ)*d+b|)
    unfold latticeTent
    calc
      _ = ∑' i : ℤ, f ((Equiv.addRight k) i) := by
        apply tsum_congr
        intro i
        dsimp [f,b]
        push_cast
        congr 3
        ring
      _ = _ := (Equiv.addRight k).tsum_eq f
  have h := latticeTent_formula hd.le hb hb' hr hr' q
  change d * latticeTent A d b - A^2 = _ at h
  change -(min r (d-r))^2 ≤ d*latticeTent A d c - A^2 ∧ _
  rw [shift, h]
  exact tent_sides hd.le hb hb' hr hr'

/-- The manuscript's bound `min(1,d/(4A))` for the discrepancy of a triangle
of peak one against multiples of `d`, valid for every real translation. -/
theorem latticeTent_discrepancy {A d : ℝ} (hA : 0 < A) (hd : 0 < d) (c : ℝ) :
    |latticeTent A d c / A - A / d| ≤ min 1 (d / (4*A)) := by
  let q := ⌊A/d⌋₊
  let r : ℝ := A-(q : ℝ)*d
  have hr : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hA.le hd.le)))
  have hr' : r ≤ d := by
    have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (A/d))
    dsimp [r,q]; linarith
  have hrA : r ≤ A := sub_le_self _ (mul_nonneg (Nat.cast_nonneg q) hd.le)
  have h := latticeTent_signed_discrepancy hd hr hr' q c
  dsimp only at h
  rw [show (q : ℝ)*d+r = A by dsimp [r]; ring] at h
  have hm := le_min hr (sub_nonneg.mpr hr')
  have hm₁ : min r (d-r) ≤ r := min_le_left _ _
  have hm₂ : min r (d-r) ≤ d-r := min_le_right _ _
  have hm₃ : 2 * min r (d-r) ≤ d := by linarith
  have hprod : min r (d-r) * min r (d-r) ≤ A*d :=
    mul_le_mul (hm₁.trans hrA) (hm₁.trans hr') hm hA.le
  apply le_min
  · rw [abs_le]
    constructor <;> field_simp [hA.ne', hd.ne'] <;>
      nlinarith only [h.1, h.2, hprod, mul_le_mul_of_nonneg_right hrA hd.le, sq_nonneg r]
  · rw [abs_le]
    have hs := mul_self_le_mul_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm) hm₃
    constructor <;> field_simp [hA.ne', hd.ne'] <;>
      nlinarith only [h.1, h.2, hs, sq_nonneg (d-2*r)]

/-- The direct signed remainder for any finite collection of sieve moduli.
The coefficients can include marks or a sieve sign. -/
theorem latticeTent_modulus_sum {A : ℝ} (hA : 0 < A) (c : ℝ)
    (moduli : Finset ℕ) (pos : ∀ d ∈ moduli, 0 < d) (w : ℕ → ℝ) :
    |∑ d ∈ moduli, w d * (latticeTent A d c / A - A / d)| ≤
      (∑ d ∈ moduli, |w d| * d) / (4*A) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro d hd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast pos d hd
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((latticeTent_discrepancy hA hd' c).trans (min_le_right ..)) (abs_nonneg _)

end LegendreP2
