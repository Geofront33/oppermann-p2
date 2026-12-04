module

public import LegendreP2.WindowMass

@[expose] public section

namespace LegendreP2.FiniteTriangle
open Finset
noncomputable section

def H (n : ℕ) : ℝ := 2*(n:ℝ)+1
def radius (n : ℕ) : ℝ := H n/2
def center (n : ℕ) : ℝ := (n:ℝ)^2+radius n
def tent (n : ℕ) (m : ℤ) : ℝ := max 0 (radius n - |(m:ℝ)-center n|)
def g (n m : ℕ) : ℝ := 2 * tent n m / radius n

def error (n d : ℕ) : ℝ :=
  (d:ℝ)/H n * (∑ m ∈ WindowMass.interval n, if d ∣ m then g n m else 0) - 1

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius H; positivity

theorem g_eq_manuscript (n m : ℕ) :
    g n m = 2 * max 0 (1 - 2*|(m:ℝ)-center n|/H n) := by
  have h := radius_pos n
  rw [g,tent,mul_div_assoc, ← max_div_div_right h.le, zero_div, sub_div, div_self h.ne']
  simp only [Int.cast_natCast]
  unfold radius
  congr 3
  ring

private theorem outside {n : ℕ} {m : ℤ} (hm : ¬((n:ℤ)^2<m ∧ m<((n:ℤ)+1)^2)) :
    tent n m = 0 := by
  unfold tent
  apply max_eq_left
  by_cases hl : (n:ℤ)^2 < m
  · have hh : ((n:ℤ)+1)^2 ≤ m := le_of_not_gt (fun h => hm ⟨hl,h⟩)
    have hh' : ((n:ℝ)+1)^2 ≤ (m:ℝ) := by exact_mod_cast hh
    have ht := le_abs_self ((m:ℝ)-center n)
    unfold center radius H at *
    linarith
  · have hh : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast le_of_not_gt hl
    have ht := neg_le_abs ((m:ℝ)-center n)
    unfold center radius H at *
    linarith

/-- The actual peak-two triangular sum on the strict square interval. -/
theorem divisor_mass (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ m ∈ WindowMass.interval n, if d ∣ m then g n m else 0) =
      2*latticeTent (radius n) d (-center n)/radius n := by
  classical
  let f : ℤ → ℝ := fun m => if (d:ℤ) ∣ m then tent n m else 0
  have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hi : Function.Injective (fun k : ℤ => (d:ℤ)*k) := fun _ _ h => mul_left_cancel₀ hd' h
  have hs : Function.support f ⊆ Set.range (fun k : ℤ => (d:ℤ)*k) := by
    intro k hk
    by_contra h
    have h' : ¬(d:ℤ) ∣ k := fun ⟨u,hu⟩ => h ⟨u,hu.symm⟩
    exact hk (by simp [f,h'])
  have hs' : Function.support f ⊆ Set.range (fun k : ℕ => (k:ℤ)) := by
    intro k hk
    refine ⟨k.toNat,Int.toNat_of_nonneg ?_⟩
    by_contra! hn
    have h := outside (n:=n) (m:=k) (fun h => (not_lt_of_ge (hn.le.trans (sq_nonneg _))) h.1)
    exact hk (by simp [f,h])
  have h := calc
    latticeTent (radius n) d (-center n) = ∑' k : ℤ, f ((d:ℤ)*k) := by
      apply tsum_congr
      intro k
      simp [f,tent,mul_comm,sub_eq_add_neg]
    _ = ∑' k : ℤ, f k := hi.tsum_eq hs
    _ = ∑' k : ℕ, f k := (Nat.cast_injective (R := ℤ) |>.tsum_eq hs').symm
    _ = ∑ k ∈ WindowMass.interval n, f k := by
      apply tsum_eq_sum
      intro k hk
      have hh : ¬((n:ℤ)^2 < k ∧ (k:ℤ) < ((n:ℤ)+1)^2) := by
        intro ⟨lo,up⟩
        exact hk (Finset.mem_Ioo.mpr ⟨by exact_mod_cast lo,by exact_mod_cast up⟩)
      simp [f,outside hh]
  rw [h, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : d ∣ m <;> simp [g,f,Int.natCast_dvd_natCast,hm]

theorem normalized (n : ℕ) {d : ℕ} (hd : 0 < d) :
    error n d = ((d:ℝ)*latticeTent (radius n) d (-center n) - (radius n)^2) / (radius n)^2 := by
  rw [error,divisor_mass n hd,show H n = 2*radius n by unfold radius; ring]
  field_simp [(radius_pos n).ne']

def upper (j t : ℝ) := t*(1-t)/(j+t)^2
def lower (j t : ℝ) := (min t (1-t))^2/(j+t)^2

/-- Write H/(2d)=j+t. The exact two-sided discrepancy bound for any
integer modulus, retaining the fractional part of this ratio. -/
theorem modulus_bounds (n : ℕ) {d : ℕ} (hd : 0 < d) (j : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : radius n/(d:ℝ) = (j:ℝ)+t) :
    -lower j t ≤ error n d ∧ error n d ≤ upper j t := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hA := (div_eq_iff hd'.ne').mp he
  have hp : 0 < (j:ℝ)+t := he ▸ div_pos (radius_pos n) hd'
  have hrem := latticeTent_signed_discrepancy hd' (mul_nonneg ht hd'.le)
    (mul_le_of_le_one_left hd'.le ht') j (-center n)
  dsimp only at hrem
  rw [← add_mul, ← hA] at hrem
  rw [show (d:ℝ)-t*d = (1-t)*d by ring, ← min_mul_of_nonneg _ _ hd'.le] at hrem
  rw [normalized n hd]
  unfold lower upper
  generalize latticeTent (radius n) d (-center n) = W at *
  rw [hA] at hrem ⊢
  constructor
  · rw [← neg_div,div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos (mul_pos hp hd'))]
    nlinarith only [mul_le_mul_of_nonneg_right hrem.1 (sq_nonneg ((j:ℝ)+t))]
  · rw [div_le_div_iff₀ (sq_pos_of_pos (mul_pos hp hd')) (sq_pos_of_pos hp)]
    nlinarith only [mul_le_mul_of_nonneg_right hrem.2 (sq_nonneg ((j:ℝ)+t))]

/-- For each full period j≥1 the upper error peaks at j/(2j+1). -/
theorem upper_peak {j t : ℝ} (hj : 0 < j) (ht : 0 ≤ t) :
    upper j t ≤ 1/(4*j*(j+1)) := by
  rw [upper, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq_nonneg ((2*j+1)*t-j)]

theorem upper_peak_attained {j : ℝ} (hj : 0 < j) :
    upper j (j/(2*j+1)) = 1/(4*j*(j+1)) := by
  unfold upper
  field_simp [show 0 < 2*j+1 by positivity, hj.ne',show 0<j+1 by positivity]; ring

/-- In the part of a period after its stationary point, the upper
envelope decreases. Includes j=0, where decreasing holds throughout. -/
theorem upper_after_peak {j u t : ℝ} (hj : 0 ≤ j) (hu : 0 ≤ u) (hut : u ≤ t)
    (hpos : 0 < j+u) (hp : j ≤ (2*j+1)*u) : upper j t ≤ upper j u := by
  rw [upper,upper,div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hpos)]
  have h₂ := add_nonneg (mul_nonneg hpos.le (sub_nonneg.mpr hp))
    (mul_nonneg (add_nonneg (sq_nonneg j) (mul_nonneg (show 0≤2*j+1 by linarith) hu)) (sub_nonneg.mpr hut))
  nlinarith only [mul_nonneg (sub_nonneg.mpr hut) h₂]

theorem lower_peak {j t : ℝ} (hj : 0 ≤ j) (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : 0 < j+t) :
    lower j t ≤ 1/(2*j+1)^2 := by
  have hu : 0 ≤ min t (1-t) := le_min ht (sub_nonneg.mpr ht')
  have h₁ := min_le_left t (1-t)
  have h₂ := min_le_right t (1-t)
  have hh : 2*min t (1-t) ≤ 1 := by linarith
  have hmul : min t (1-t) * (2*j+1) ≤ j+t := by
    nlinarith only [mul_le_mul_of_nonneg_right hh hj,h₁]
  have hj' : 0 < 2*j+1 := by linarith
  rw [lower,div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos hj')]
  nlinarith only [sq_le_sq' (by linarith [mul_nonneg hu hj'.le]) hmul]

theorem lower_peak_attained {j : ℝ} (hj : 0 ≤ j) : lower j (1/2) = 1/(2*j+1)^2 := by
  unfold lower
  norm_num
  field_simp [show 0 < 2*j+1 by linarith, show 0 < j+1/2 by linarith]; ring

theorem lower_after_peak {j u t : ℝ} (hj : 0 ≤ j) (hu : 1/2 ≤ u) (hut : u ≤ t) (ht : t ≤ 1) :
    lower j t ≤ lower j u := by
  have h₀ : 0 ≤ (1-t)/(j+t) := div_nonneg (by linarith) (by linarith)
  have h : (1-t)/(j+t) ≤ (1-u)/(j+u) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hut) (show 0 ≤ j+1 by linarith)]
  rw [lower,lower,min_eq_right (show 1-t ≤ t by linarith),min_eq_right (show 1-u ≤ u by linarith),
    ← div_pow, ← div_pow]
  exact pow_le_pow_left₀ h₀ h _


def upperEnvelope (j : ℕ) (t : ℝ) :=
  max (1/(4*((j:ℝ)+1)*((j:ℝ)+2)))
    (if 0 < j ∧ t*(2*j+1) ≤ j then 1/(4*(j:ℝ)*(j+1)) else upper j t)

def lowerEnvelope (j : ℕ) (t : ℝ) :=
  max (1/(2*(j:ℝ)+3)^2)
    (if 2*t ≤ 1 then 1/(2*(j:ℝ)+1)^2 else lower j t)

/-- The first incomplete period and the peak of the next full period
dominate every larger radius. -/
theorem envelope {k j : ℕ} {u t : ℝ} (hu : 0 ≤ u) (_hu : u < 1) (ht : 0 ≤ t) (ht' : t < 1)
    (h0 : 0 < (k:ℝ)+u) (h : (k:ℝ)+u ≤ (j:ℝ)+t) :
    lower j t ≤ lowerEnvelope k u ∧ upper j t ≤ upperEnvelope k u := by
  have hkj : k ≤ j := by
    by_contra! hj
    have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
    linarith
  rcases eq_or_lt_of_le hkj with he | hes
  · subst j
    have hut : u ≤ t := by linarith
    have hp : 0 < (k:ℝ)+t := h0.trans_le h
    constructor
    · apply le_trans _ (le_max_right ..)
      change lower k t ≤ (if 2*u ≤ 1 then _ else _)
      split
      · exact lower_peak (Nat.cast_nonneg _) ht ht'.le hp
      · exact lower_after_peak (Nat.cast_nonneg _) (by linarith) hut ht'.le
    · apply le_trans _ (le_max_right ..)
      change upper k t ≤ (if 0 < k ∧ u*(2*k+1) ≤ k then _ else _)
      split
      · rename_i hh
        exact upper_peak (by exact_mod_cast hh.1) ht
      · rename_i hh
        apply upper_after_peak (Nat.cast_nonneg _) hu hut h0
        by_cases hk : 0 < k
        · have hf : ¬(u*(2*(k:ℝ)+1) ≤ k) := fun h => hh ⟨hk,h⟩
          linarith
        · have he : k = 0 := by omega
          simpa [he] using hu
  · have hj : (k:ℝ)+1 ≤ j := by exact_mod_cast hes
    have hkp : 0 < (k:ℝ)+1 := by positivity
    have hjp : 0 < (j:ℝ) := hkp.trans_le hj
    constructor
    · apply le_trans (lower_peak hjp.le ht ht'.le (by positivity)) _
      apply le_trans _ (le_max_left ..)
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    · apply le_trans (upper_peak hjp ht) _
      apply le_trans _ (le_max_left ..)
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num)) (by linarith)
        (by positivity) (by positivity)

/-- Actual finite-square discrepancy with only a lower bound on its scaled
radius, as in the arguments of the table generator. -/
theorem uniform_modulus_bounds (n : ℕ) {d : ℕ} (hd : 0 < d) {k : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (hu' : u < 1) (h0 : 0 < (k:ℝ)+u)
    (h : (k:ℝ)+u ≤ radius n / d) :
    -lowerEnvelope k u ≤ error n d ∧ error n d ≤ upperEnvelope k u := by
  let r := radius n / (d:ℝ)
  let j := ⌊r⌋₊
  let t := r - (j:ℝ)
  have hr : 0 ≤ r := div_nonneg (radius_pos n).le (Nat.cast_nonneg d)
  have ht : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hr)
  have ht' : t < 1 := by dsimp only [t,j]; linarith only [Nat.lt_floor_add_one r]
  have he : r = (j:ℝ)+t := by dsimp only [t]; ring
  have ⟨lo,hi⟩ := modulus_bounds n hd j ht ht'.le he
  have he' := envelope (j := j) hu hu' ht ht' h0 (by simpa only [←he] using h)
  exact ⟨(neg_le_neg he'.1).trans lo, hi.trans he'.2⟩

/-- The inexpensive bound used at very small d/H. -/
theorem small_modulus (n : ℕ) {d : ℕ} (hd : 0 < d) :
    |error n d| ≤ ((d:ℝ)/H n)^2 := by
  have hA := radius_pos n
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := (latticeTent_discrepancy hA hd' (-center n)).trans (min_le_right ..)
  have he : error n d = (d:ℝ)/radius n *
      (latticeTent (radius n) d (-center n)/radius n-radius n/d) := by
    rw [normalized n hd]
    field_simp [hd'.ne',hA.ne']
  rw [he, abs_mul, abs_of_nonneg (div_nonneg hd'.le hA.le)]
  apply (mul_le_mul_of_nonneg_left h (div_nonneg hd'.le hA.le)).trans
  rw [show H n = 2*radius n by unfold radius; ring]
  apply le_of_eq
  ring

end
end LegendreP2.FiniteTriangle
