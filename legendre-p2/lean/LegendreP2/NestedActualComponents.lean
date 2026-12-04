module

public import LegendreP2.NestedLayerContraction
public import LegendreP2.NestedLayerInduction

@[expose] public section

namespace LegendreP2.NestedLayers
open Set Real MeasureTheory NestedBJS

noncomputable section

theorem one_eq_fOne {s : ℝ} (hs : 1≤s) : fn 1 s = fOne s := by
  rw [one_eq hs, fOne]
  have sp : 0 < s := by linarith
  by_cases hi : 3 ≤ s
  · rw [max_eq_left (by linarith : 3-s ≤ 0), zero_div, max_eq_left]
    exact sub_nonpos.mpr ((div_le_one sp).mpr hi)
  · rw [max_eq_right (by linarith : 0 ≤ 3-s), max_eq_right (by
        have := (one_le_div sp).mpr (by linarith : s ≤ 3)
        linarith : 0 ≤ 3/s-1)]
    field_simp

theorem componentBounds {C : ℕ→ℝ} (bounds : ∀ n, 1≤n → UniformBound n (C (n-1))) :
    ComponentBounds fn C where
  first := fun _ hs => one_eq_fOne hs
  positive := fun k s _ _ => nonneg k s
  decreases := fun k s _ hs => (antitone k).mono (Ici_subset_Ici.mpr ((start_iff k s).mpr hs))
  integrable := fun k s _ _ => shifted_integrable k s
  ordinary := by
    intro k s hk h2 h3
    have valid : start (k+1)≤s := (start_iff _ _).mpr ⟨by linarith,fun _ => h2⟩
    have eqA : A (k+1) s = s := by
      unfold A
      split_ifs with ho
      · have hk' := Nat.odd_iff.not.mp (Nat.odd_add_one.mp ho)
        exact max_eq_right (h3 (by omega))
      · rfl
    simpa only [eqA] using (step_shifted hk valid).symm
  low := by
    intro k s hk he h1 h3
    have ho : Odd (k+1) := Nat.odd_add_one.mpr (by rw [Nat.odd_iff, he]; decide)
    have valid : start (k+1)≤s := by simpa only [start, if_pos ho] using h1
    simpa only [A, if_pos ho, max_eq_left h3] using (step_shifted hk valid).symm
  bound := by
    intro k s hk hs
    have b := bounds k hk s ((start_iff k s).mpr hs)
    rw [←damping_eq_h7 hs.1]
    linarith only [b]

end
end LegendreP2.NestedLayers
