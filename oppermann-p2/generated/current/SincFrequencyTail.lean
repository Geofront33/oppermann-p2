import SincFrequencyMoments
import OppermannP2.Analytic.HalfTentFourier

namespace OppermannP2.SincFrequencyTail

open Finset Real LegendreP2.Bilinear

noncomputable section

private theorem positive_tail (I : Finset ℕ) {K : ℕ} (kp : 0 < K)
    (outside : ∀ k ∈ I, K < k) :
    (∑ k ∈ I, 1/(k : ℝ)^2) ≤ 1/(K : ℝ) := by
  let J := I.image fun k => k-1
  let B := max K (J.sup id + 1)
  have inject : Set.InjOn (fun k => k-1) (↑I : Set ℕ) := by
    intro k hk l hl eq
    have hk' := outside k hk
    have hl' := outside l hl
    change k-1 = l-1 at eq
    omega
  have range : J ⊆ Ico K B := by
    intro j hj
    have hi : j ≤ J.sup id := le_sup (f := id) hj
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    exact mem_Ico.mpr ⟨by have := outside k hk; omega,
      (Nat.lt_succ_of_le hi).trans_le (le_max_right _ _)⟩
  have cell (j : ℕ) (hj : j ∈ Ico K B) :
      1/(((j+1 : ℕ) : ℝ)^2) ≤ 1/(j : ℝ)-1/((j+1 : ℕ) : ℝ) := by
    have jp : (0 : ℝ) < j := by exact_mod_cast kp.trans_le (mem_Ico.mp hj).1
    rw [Nat.cast_succ]
    calc
      _ ≤ 1/((j : ℝ)*((j : ℝ)+1)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [jp])
      _ = _ := by
        have addp : (j : ℝ)+1 ≠ 0 := by positivity
        field_simp [jp.ne', addp]
        ring
  calc
    _ = ∑ j ∈ J, 1/(((j+1 : ℕ) : ℝ)^2) := by
      rw [sum_image inject]
      apply sum_congr rfl
      intro k hk
      rw [show k-1+1 = k by have := outside k hk; omega]
    _ ≤ ∑ j ∈ Ico K B, 1/(((j+1 : ℕ) : ℝ)^2) :=
      sum_le_sum_of_subset_of_nonneg range (fun _ _ _ => by positivity)
    _ ≤ ∑ j ∈ Ico K B, (1/(j : ℝ) - 1/((j+1 : ℕ) : ℝ)) := sum_le_sum cell
    _ = 1/(K : ℝ)-1/(B : ℝ) := by
      have telescope := sum_Ico_sub (f := fun j : ℕ => 1/(j : ℝ)) (le_max_left K (J.sup id+1))
      calc
        _ = -(∑ j ∈ Ico K B, (1/((j+1 : ℕ) : ℝ)-1/(j : ℝ))) := by
          rw [← sum_neg_distrib]
          apply sum_congr rfl
          intro j _
          ring
        _ = _ := by
          rw [show (∑ j ∈ Ico K B, (1/((j+1 : ℕ) : ℝ)-1/(j : ℝ))) =
            1/(B : ℝ)-1/(K : ℝ) from telescope]
          ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- The absolute inverse-square price of any finite piece of the signed
Fourier tail strictly beyond the integer cutoff. -/
theorem finite_square_tail (F : Finset ℤ) {K : ℕ} (kp : 0 < K) :
    (∑ k ∈ F.filter (fun k => K < k.natAbs), 1/(k.natAbs : ℝ)^2) ≤ 2/(K : ℝ) := by
  let I := F.filter fun k => K < k.natAbs
  have nz (k : ℤ) (hk : k ∈ I) : k ≠ 0 := by
    intro e
    have h := (mem_filter.mp hk).2
    simp [e] at h
  have h := SincFrequencyMoments.signed_abs_sum_le_two I nz
    (fun k => if K < k then 1/(k : ℝ)^2 else 0)
    (B := 1/(K : ℝ)) (fun J _ => by
      rw [← sum_filter]
      exact positive_tail _ kp (fun _ h => (mem_filter.mp h).2))
  have eq : (∑ k ∈ I, (if K < k.natAbs then 1/(k.natAbs : ℝ)^2 else 0)) =
      ∑ k ∈ I, 1/(k.natAbs : ℝ)^2 := by
    apply sum_congr rfl
    intro k hk
    exact ite_eq_left (mem_filter.mp hk).2
  rw [eq] at h
  exact h.trans_eq (by ring)

/-- Absolute convergence and a bound for an actual truncated complex
series, provided its modes have the inverse-square majorant. -/
theorem norm_tail {K : ℕ} (kp : 0 < K) {A : ℝ} (A0 : 0 ≤ A) (f : ℤ → ℂ)
    (mode : ∀ k : ℤ, K < k.natAbs → ‖f k‖ ≤ A/(k.natAbs : ℝ)^2) :
    ‖∑' k : ℤ, if K < k.natAbs then f k else 0‖ ≤ 2*A/(K : ℝ) := by
  let g (k : ℤ) := if K < k.natAbs then f k else 0
  have bound (F : Finset ℤ) : (∑ k ∈ F, ‖g k‖) ≤ 2*A/(K : ℝ) := by
    have rel (k : ℤ) : ‖g k‖ ≤ (if K < k.natAbs then A*(1/(k.natAbs : ℝ)^2) else 0) := by
      by_cases h : K < k.natAbs
      · simpa [g, h, div_eq_mul_inv] using mode k h
      · simp [g, h]
    calc
      _ ≤ ∑ k ∈ F, (if K < k.natAbs then A*(1/(k.natAbs : ℝ)^2) else 0) :=
        sum_le_sum (fun k _ => rel k)
      _ = A*∑ k ∈ F.filter (fun k => K < k.natAbs), 1/(k.natAbs : ℝ)^2 := by
        rw [← sum_filter, mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (finite_square_tail F kp) A0).trans_eq (by ring)
  exact (norm_tsum_le_tsum_norm
    (summable_of_sum_le (fun k => norm_nonneg (g k)) bound)).trans
    (Real.tsum_le_of_sum_le (fun k => norm_nonneg (g k)) bound)

private theorem half_tent_mode_norm {n d : ℕ} {c : ℝ} {k : ℤ} :
    ‖halfTentHighMode n d c k‖ ≤
      ((d : ℝ)/(π^2*(n : ℝ)))/(k.natAbs : ℝ)^2 := by
  let x := phase ((k : ℝ)*(c/(d : ℝ)))
  let y := phase ((k : ℝ)*((c+n)/(d : ℝ)))
  let z := phase ((k : ℝ)*((c-n)/(d : ℝ)))
  have abs_cast : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  have amp : ‖(2 : ℂ)*x-y-z‖ ≤ 4 := calc
    _ ≤ ‖(2 : ℂ)*x-y‖ + ‖z‖ := norm_sub_le _ _
    _ ≤ ‖(2 : ℂ)*x‖ + ‖y‖ + ‖z‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ = _ := by simp [x, y, z, phase_norm]; norm_num
  change ‖((d : ℂ)/(4*(π : ℂ)^2*(k : ℂ)^2*n))*((2 : ℂ)*x-y-z)‖ ≤ _
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_intCast,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, Complex.norm_ofNat, abs_cast]
  exact (mul_le_mul_of_nonneg_left amp (by positivity)).trans_eq (by ring)

/-- Absolute Fourier tail of the actual half-tent mode. For a term on
odd physical modulus `2*m*d`, the cost divided by the radius is
`4*m*d/(π²*r²*K)`. -/
theorem half_tent_tail {n d K : ℕ} (kp : 0 < K) (c : ℝ) :
    ‖∑' k : ℤ, if K < k.natAbs then halfTentHighMode n d c k else 0‖ ≤
      2*(d : ℝ)/(π^2*(n : ℝ)*(K : ℝ)) := by
  exact (norm_tail kp (by positivity) (halfTentHighMode n d c)
    (fun _ _ => half_tent_mode_norm)).trans_eq (by ring)

/-- The signed finite interval and its complement split any summed
Fourier series at the integer cutoff. -/
theorem hasSum_sub_truncation {f : ℤ → ℂ} {z : ℂ} (Fourier : HasSum f z) (K : ℕ) :
    z - (∑ k ∈ Icc (-(K : ℤ)) (K : ℤ), f k) =
      ∑' k : ℤ, if K < k.natAbs then f k else 0 := by
  let F := Icc (-(K : ℤ)) (K : ℤ)
  have inside (k : ℤ) : k ∈ F ↔ k.natAbs ≤ K := by
    rw [show k ∈ F ↔ |k| ≤ (K : ℤ) by simp only [F, mem_Icc, abs_le]]
    rw [← Int.natCast_natAbs]
    norm_cast
  have part := Fourier.summable.sum_add_tsum_subtype_compl F
  rw [Fourier.tsum_eq] at part
  let S : Set ℤ := (↑F : Set ℤ)ᶜ
  change (∑ k ∈ F, f k) + (∑' k : S, f k) = z at part
  rw [_root_.tsum_subtype S f] at part
  have complement : S.indicator f =
      fun k => if K < k.natAbs then f k else 0 := by
    funext k
    have iffOut : k ∈ S ↔ K < k.natAbs := by
      simp only [S, Set.mem_compl_iff, Finset.mem_coe, inside, not_le]
    simp only [Set.indicator_apply, iffOut]
  rw [complement] at part
  rw [← part, add_sub_cancel_left]

/-- Truncate the physical half-tent discrepancy at `|k|≤K` with the
same absolute error. The zero mode of the finite high-form sum is zero. -/
theorem half_tent_truncation {n A d K : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (kp : 0 < K) :
    let r := halfRadius n
    let c := (A : ℝ) + r
    ‖(((∑ m ∈ Ioo A (A+2*r), if d ∣ m then halfTent n A m else 0) -
        (r : ℝ)/d : ℝ) : ℂ) -
      ∑ k ∈ Icc (-(K : ℤ)) (K : ℤ), halfTentHighMode r d c k‖ ≤
      2*(d : ℝ)/(π^2*(r : ℝ)*(K : ℝ)) := by
  intro r c
  have Fourier : HasSum (halfTentHighMode r d c)
      (((∑ m ∈ Ioo A (A+2*r), if d ∣ m then halfTent n A m else 0) -
        (r : ℝ)/d : ℝ) : ℂ) := halfTent_discrepancy_series hn hd
  rw [hasSum_sub_truncation Fourier K]
  exact half_tent_tail kp c

end

end OppermannP2.SincFrequencyTail
