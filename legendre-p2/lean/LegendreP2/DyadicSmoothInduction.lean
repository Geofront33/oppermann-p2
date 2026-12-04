module

public import LegendreP2.DyadicSmoothCertificate

@[expose] public section

namespace LegendreP2.DyadicSmooth.Mesh
open Finset Real

/-- Kernel-checked local inequalities give an actual density bound, with
children covered by the same hypothesis at a lower remaining depth. -/
theorem checked_sound {g : Config} {data : ℕ → ℕ → ℚ} (hcheck : checked g data = true)
    (step_pos : 0<g.h) (cut : g.first≤24) {P : Finset ℕ} (pr : ∀p∈P,p.Prime)
    {τ : ℝ} (ht : 1≤τ) (cov : ∀p∈P, log p≤τ*(g.W:ℝ))
    (full : ∑ p∈P, weight τ p ≤ (g.full:ℝ))
    (tail : ∀ i<g.n, ∑ p∈P.filter (fun (p : ℕ) => τ*(g.t i:ℝ)<log p), weight τ p ≤ (g.tail i:ℝ))
    {d s : ℕ} (hd : d≤6) (hs : s+24*d≤144) (hy : 0<g.y s) :
    Valid P τ (g.y s:ℝ) (data d s:ℝ) := by
  induction d generalizing s with
  | zero =>
    have ok := List.all_eq_true.mp (List.all_eq_true.mp hcheck 0 (by simp)) s
      (List.mem_range.mpr (by omega))
    have le : g.base s ≤ data 0 s := by
      by_contra! hh
      simp [cell,not_le.mpr hy,not_le.mpr hh] at ok
    intro M hp hh
    apply (initial ht (Rat.cast_nonneg.mpr hy.le) M hp hh).trans
    have eb := expUpper_sound hy.le
    have casted : (g.base s:ℝ) ≤ data 0 s := Rat.cast_le.mpr le
    norm_num [Config.base] at casted
    linarith
  | succ d ih =>
    have ok := List.all_eq_true.mp (List.all_eq_true.mp hcheck (d+1)
      (List.mem_range.mpr (by omega))) s (List.mem_range.mpr (by omega))
    by_cases le : g.base s ≤ data (d+1) s
    · intro M hp hh
      apply (initial ht (Rat.cast_nonneg.mpr hy.le) M hp hh).trans
      have eb := expUpper_sound hy.le
      have casted : (g.base s:ℝ) ≤ data (d+1) s := Rat.cast_le.mpr le
      norm_num [Config.base] at casted
      linarith
    simp only [cell,not_le.mpr hy,le,or_self,if_false,decide_eq_true_eq] at ok
    let c := cof g data d s
    obtain ⟨wlt,cpos,budget⟩ := ok
    have nsum : g.first+g.n=24 := by dsimp [Config.n]; omega
    have last : g.t g.n=g.W := by simp only [Config.t,Config.W, ←Nat.cast_add,nsum,Nat.cast_ofNat]
    have shift (i : ℕ) : g.y (s+g.first+i) = g.y s - g.t i := by
      simp [Config.y,Config.t]; ring
    have localBound (i : ℕ) (hi : i≤g.n) : Valid P τ ((g.y s:ℝ) - (g.t i:ℝ)) (c i:ℝ) := by
      have small : g.t i ≤ g.W := by
        rw [←last]
        unfold Config.t
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hi g.first) step_pos.le
      have hpos : 0<g.y (s+g.first+i) := by rw [shift]; linarith
      have next := ih (by omega) (s:=s+g.first+i) (by omega) hpos
      have upper : data d (s+g.first+i) ≤ c i := le_envelope _ i
      intro M hp hm
      apply (next M hp _).trans (Rat.cast_le.mpr upper)
      rwa [shift,Rat.cast_sub]
    have one := step (t:=fun i => (g.t i : ℝ)) (U:=fun i => (g.tail i:ℝ)) (c:=fun i => (c i:ℝ))
      g.n pr ht (Rat.cast_pos.mpr hy) (Rat.cast_nonneg.mpr cpos)
      (fun i _ => Rat.cast_le.mpr (le_max_left ..)) full tail localBound (by simpa [last] using cov)
    intro M hp hm
    apply (one M hp hm).trans
    apply (div_le_iff₀ (Rat.cast_pos.mpr hy)).mpr
    have casted := Rat.cast_le (K:=ℝ) |>.mpr budget
    simpa [weighted,c,Rat.cast_sum] using casted

end LegendreP2.DyadicSmooth.Mesh
