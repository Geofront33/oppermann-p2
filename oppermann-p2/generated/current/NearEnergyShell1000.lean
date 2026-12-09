import MonotoneAreaSum

/-! Real-height shells have a common finite geometric moment. The
outer endpoint is paid by the far estimate, including integer phase. -/

namespace OppermannP2.NearEnergyShell1000

open Finset
open PrefixCrossedMomentsAudit (dyad)
open private dyad_order dyad_pos from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit
open scoped Classical

noncomputable section

def longLoss (B : ℝ) (i : ℕ) : ℕ := ⌊B-(i : ℝ)⌋₊

theorem long_loss_lt {B : ℝ} {i cutoff : ℕ} (cutoff0 : 0 < cutoff)
    (near : B-cutoff < (i : ℝ)) :
    longLoss B i < cutoff := by
  rw [longLoss]
  exact (Nat.floor_lt' cutoff0.ne').mpr (by linarith only [near])

theorem shell_long_floor {h h₀ b : ℝ} {i endLoss : ℕ}
    (anchor : 0 < h₀) (height : h₀ ≤ h)
    (shell : longLoss (b*h) i < endLoss) : (b-endLoss/h₀)*h ≤ (i : ℝ) := by
  have diff : b*h-(i : ℝ) < endLoss :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt shell)
  have scaled : (endLoss : ℝ) ≤ endLoss/h₀*h := by
    have d := mul_le_mul_of_nonneg_left height
      (div_nonneg (Nat.cast_nonneg (α := ℝ) endLoss) anchor.le)
    rwa [div_mul_cancel₀ _ anchor.ne'] at d
  nlinarith only [diff,scaled]

theorem shell_sum (I : Finset ℕ) {B : ℝ} {startLoss endLoss : ℕ}
    (top : ∀ i ∈ I, (i : ℝ) ≤ B)
    (shell : ∀ i ∈ I, longLoss B i ∈ Ico startLoss endLoss) :
    (∑ i ∈ I, dyad (((i : ℝ)-B)/2)) ≤
      ∑ u ∈ Ico startLoss endLoss, dyad (-(u : ℝ)/2) := by
  have inj : Set.InjOn (longLoss B) (↑I : Set ℕ) := by
    intro i hi j hj eq
    have hiB : i ≤ ⌊B⌋₊ := Nat.le_floor (top _ hi)
    have hjB : j ≤ ⌊B⌋₊ := Nat.le_floor (top _ hj)
    simp only [longLoss,Nat.floor_sub_natCast] at eq
    omega
  have sub : I.image (longLoss B) ⊆ Ico startLoss endLoss := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact shell i hi
  calc
    _ ≤ ∑ i ∈ I, dyad (-(longLoss B i : ℝ)/2) := by
      exact sum_le_sum (fun i hi => dyad_order (by
        have bound := Nat.floor_le (sub_nonneg.mpr (top i hi))
        change (longLoss B i : ℝ) ≤ B-i at bound
        linarith only [bound]))
    _ = ∑ u ∈ I.image (longLoss B), dyad (-(u : ℝ)/2) :=
      (sum_image (f := fun u : ℕ => dyad (-(u : ℝ)/2)) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (dyad_pos _).le)

/-- In a shell, summing by area keeps the finite long-axis geometric
factor, and real area endpoints add only one boundary price. -/
theorem sum_shell_area (T : Finset (ℕ × ℕ)) {B top step : ℝ}
    {bins startLoss endLoss : ℕ} (wp : 0 < step) (bp : 0 < bins)
    (support : ∀ k ∈ T, (k.1 : ℝ) ≤ B ∧ longLoss B k.1 ∈ Ico startLoss endLoss ∧
      top-(bins : ℝ)*step ≤ ((k.1+k.2 : ℕ) : ℝ) ∧ ((k.1+k.2 : ℕ) : ℝ) ≤ top)
    (price : ℕ → ℝ) (nn : 0 ≤ price) (anti : AntitoneOn price (Set.Iio bins)) :
    (∑ k ∈ T, dyad (((k.1 : ℝ)-B)/2)*
      price (MonotoneAreaSum.bucket top step bins (k.1+k.2))) ≤
      (∑ u ∈ Ico startLoss endLoss, dyad (-(u : ℝ)/2))*
        (step*(∑ i ∈ range bins,price i)+price 0) := by
  let area (k : ℕ×ℕ) := k.1+k.2
  let w (a : ℕ) := price (MonotoneAreaSum.bucket top step bins a)
  let G := ∑ u ∈ Ico startLoss endLoss, dyad (-(u : ℝ)/2)
  have gp : 0 ≤ G := sum_nonneg (fun _ _ => (dyad_pos _).le)
  have fibre (a : ℕ) :
      (∑ k ∈ T.filter (fun k => area k=a), dyad (((k.1 : ℝ)-B)/2)) ≤ G := by
    let F := T.filter (fun k => area k=a)
    have inj : Set.InjOn (Prod.fst : ℕ×ℕ → ℕ) (↑F : Set (ℕ×ℕ)) := by
      intro x hx y hy eq
      have xA : x.1+x.2 = a := (mem_filter.mp hx).2
      have yA : y.1+y.2 = a := (mem_filter.mp hy).2
      exact Prod.ext eq (by omega)
    have topF (i : ℕ) (hi : i ∈ F.image Prod.fst) : (i : ℝ) ≤ B := by
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact (support _ (mem_filter.mp hk).1).1
    have shellF (i : ℕ) (hi : i ∈ F.image Prod.fst) :
        longLoss B i ∈ Ico startLoss endLoss := by
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact (support _ (mem_filter.mp hk).1).2.1
    have main := shell_sum (F.image Prod.fst) topF shellF
    rw [sum_image inj] at main
    exact main
  have area_support (a : ℕ) (ha : a ∈ T.image area) :
      top-(bins : ℝ)*step ≤ (a : ℝ) ∧ (a : ℝ) ≤ top := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    exact (support k hk).2.2
  calc
    _ = ∑ a ∈ T.image area,
        (∑ k ∈ T.filter (fun k => area k=a), dyad (((k.1 : ℝ)-B)/2))*w a := by
      rw [← sum_fiberwise_of_maps_to (t := T.image area) (fun k hk => mem_image_of_mem area hk)]
      apply sum_congr rfl
      intro a _
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      have ex : k.1+k.2 = a := (mem_filter.mp hk).2
      rw [ex]
    _ ≤ ∑ a ∈ T.image area, G*w a :=
      sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (fibre a) (nn _))
    _ = G*(∑ a ∈ T.image area,w a) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (MonotoneAreaSum.sum_mesh _ wp bp area_support price nn anti) gp

#print axioms long_loss_lt
#print axioms shell_long_floor
#print axioms sum_shell_area

end
end OppermannP2.NearEnergyShell1000
