import OppermannP2.Analytic.HalfTentRectangle

/-! On odd moduli the odd-multiple tent is a single translated lattice of
spacing twice the modulus. Translation multiplies each mode by a unit
phase independent of the modulus. -/

namespace OppermannP2.ScoreSieveOddTent

open Finset LegendreP2.Bilinear
open scoped ComplexConjugate

noncomputable section

def discrepancy (width A d : ℕ) : ℝ :=
  (∑ m ∈ Ioo A (A + 2 * halfRadius width),
    if d ∣ m ∧ Odd m then halfTent width A m else 0) -
      (halfRadius width : ℝ) / (2*d : ℕ)

private theorem odd_multiple {m d : ℕ} (odd : Odd d) :
    d ∣ m + d ∧ Odd (m + d) ↔ 2*d ∣ m := by
  constructor
  · rintro ⟨⟨k, hk⟩, hm⟩
    have ok : Odd k := (Nat.odd_mul.mp (hk ▸ hm)).2
    obtain ⟨t, ht⟩ := ok
    have shifted : m + d = (2*d)*t + d := calc
      m + d = d*k := hk
      _ = (2*d)*t + d := by rw [ht]; ring
    exact ⟨t, Nat.add_right_cancel shifted⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨2*k+1, by ring⟩, ?_⟩
    rw [mul_assoc]
    exact (even_two_mul (d*k)).add_odd odd

/-- The discrepancy on odd multiples equals the ordinary tent discrepancy
after shifting the left endpoint by one modulus and doubling the spacing. -/
theorem discrepancy_eq {width A d : ℕ} (odd : Odd d) (fits : d ≤ A) :
    discrepancy width A d = halfTentDivisorDiscrepancy width (A-d) (2*d) := by
  unfold discrepancy halfTentDivisorDiscrepancy
  congr 1
  symm
  refine sum_nbij' (fun m => m + d) (fun m => m - d) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_Ioo] at hm ⊢
    omega
  · intro m hm
    simp only [mem_Ioo] at hm ⊢
    omega
  · intro m _
    omega
  · intro m hm
    have lo := (mem_Ioo.mp hm).1
    omega
  · intro m _
    have weight : halfTent width (A-d) m = halfTent width A (m+d) := by
      simp only [halfTent, Nat.cast_add, Nat.cast_sub fits]
      rw [show (m:ℝ) - ((A:ℝ)-d+halfRadius width) =
          (m:ℝ)+d-((A:ℝ)+halfRadius width) by ring]
    simp only [odd_multiple odd, weight]

theorem abs_discrepancy_le {width A d : ℕ} (widthTwo : 2 ≤ width) (odd : Odd d)
    (dPos : 0 < d) (fits : d ≤ A) : |discrepancy width A d| ≤
      min 1 ((d : ℝ) / (2 * halfRadius width)) := by
  rw [discrepancy_eq odd fits]
  have bound := halfTent_discrepancy_bound (A := A-d) widthTwo (show 0 < 2*d by omega)
  change |halfTentDivisorDiscrepancy width (A-d) (2*d)| ≤
    min 1 (((2*d:ℕ):ℝ) / (4 * halfRadius width)) at bound
  have radius : 0 < halfRadius width := by unfold halfRadius; omega
  have radiusNe : (halfRadius width : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr radius.ne'
  rw [show (((2*d:ℕ):ℝ) / (4 * halfRadius width)) =
      (d:ℝ) / (2 * halfRadius width) by push_cast; field_simp [radiusNe]; ring] at bound
  exact bound

private theorem mode_translate (r d : ℕ) (c : ℝ) (k : ℤ) (dPos : 0 < d) :
    halfTentHighMode r (2*d) (c-d) k =
      conj (phase ((k:ℝ)/2)) * halfTentHighMode r (2*d) c k := by
  have factor (x : ℝ) :
      phase ((k:ℝ) * ((x-d)/((2*d:ℕ):ℝ))) =
        phase ((k:ℝ) * (x/((2*d:ℕ):ℝ))) * conj (phase ((k:ℝ)/2)) := by
    rw [phase_difference]
    congr 1
    push_cast
    field_simp [show (d:ℝ) ≠ 0 by positivity]
  unfold halfTentHighMode
  rw [show c-d+r = c+r-d by ring, show c-d-r = c-r-d by ring]
  simp_rw [factor]
  ring

/-- Each signed mode is weighted by the same phase for every rectangle
cell. In particular the norm bound for that mode needs no triangle
inequality between separate even and unrestricted lattice sums. -/
theorem discrepancy_series {width A d : ℕ} (widthTwo : 2 ≤ width)
    (odd : Odd d) (dPos : 0 < d) (fits : d ≤ A) :
    HasSum (fun k : ℤ => conj (phase ((k:ℝ)/2)) *
      halfTentHighMode (halfRadius width) (2*d) ((A:ℝ) + halfRadius width) k)
      (discrepancy width A d : ℂ) := by
  rw [discrepancy_eq odd fits]
  have sum := halfTent_discrepancy_series (A := A-d) widthTwo (show 0 < 2*d by omega)
  change HasSum (fun k : ℤ => halfTentHighMode (halfRadius width) (2*d)
      (((A-d:ℕ):ℝ) + halfRadius width) k)
      (halfTentDivisorDiscrepancy width (A-d) (2*d) : ℂ) at sum
  rw [Nat.cast_sub fits, show (A:ℝ) - d + halfRadius width = (A:ℝ) + halfRadius width - d by ring]
    at sum
  simpa only [mode_translate _ _ _ _ dPos] using sum

def scaledMode (scale radius : ℕ) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (center : ℝ) (k : ℤ) : ℂ :=
  ∑ m ∈ I, ∑ n ∈ J, a m * b n * halfTentHighMode radius (scale*(m*n)) center k

def rectangle (width A fold : ℕ) (I J : Finset ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ m ∈ I, ∑ n ∈ J, a m * b n * (discrepancy width A (fold*(m*n)):ℂ)

/-- The coprimality fold supplies a common dilation to all cells. The odd
mode factor remains independent of both axes after the fold. -/
theorem rectangle_series {width A fold : ℕ} (widthTwo : 2 ≤ width)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ A) :
    HasSum (fun k : ℤ => conj (phase ((k:ℝ)/2)) *
      scaledMode (2*fold) (halfRadius width) I J a b ((A:ℝ) + halfRadius width) k)
      (rectangle width A fold I J a b) := by
  have series : HasSum (fun k : ℤ => ∑ m ∈ I, ∑ n ∈ J,
      conj (phase ((k:ℝ)/2)) *
        (a m * b n * halfTentHighMode (halfRadius width) ((2*fold)*(m*n))
          ((A:ℝ) + halfRadius width) k)) (rectangle width A fold I J a b) := by
    unfold rectangle
    apply hasSum_sum
    intro m hm
    apply hasSum_sum
    intro n hn
    obtain ⟨pos, odd, inrange⟩ := fits m hm n hn
    simpa only [mul_left_comm, mul_comm, mul_assoc] using
      (discrepancy_series widthTwo odd pos inrange).mul_left (a m*b n)
  simpa only [scaledMode, mul_sum] using series

#print axioms discrepancy_eq
#print axioms abs_discrepancy_le
#print axioms discrepancy_series

end
end OppermannP2.ScoreSieveOddTent
