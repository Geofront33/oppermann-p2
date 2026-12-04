/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in LegendreP2/Salt/LICENSE.
The monotone-fibre partition adapts Salt/ExpSum/VdCorput2.lean,
4fe793a542a0955b9bbd1794104bc39089c823a8, using the actual range of
first differences and the sharpened small-angle estimate.
-/
module

public import LegendreP2.DyadicSharpKusmin
public import LegendreP2.Salt.VdCorput2

@[expose] public section

namespace LegendreP2.TruncatedDifference
open Salt.ExpSum Real Finset
noncomputable section

theorem small_spread {f : ℕ→ℝ} {a b : ℕ} {lam δ V : ℝ} (haltb : a<b) (hlam : 0<lam)
    (hδpos : 0<δ) (hδsmall : δ≤1/16)
    (h2nd_lb : ∀n,a<n→n<b→lam≤(f (n+1+1)-f (n+1))-(f (n+1)-f n))
    (span : (f (b+1)-f b)-(f (a+1+1)-f (a+1))≤V) :
    ‖∑n∈Ioc a b,eK (f n)‖ ≤ (V+2)*(2/(3*δ)+2*(δ/lam)+2) := by
  set g : ℕ→ℝ:=fun n=>f (n+1)-f n with hgdef
  have hstep_lb : ∀n,a<n→n<b→lam≤g (n+1)-g n:=h2nd_lb
  have hacc_lo : ∀ p q, a < p → p ≤ q → q ≤ b → ((q : ℝ) - p) * lam ≤ g q - g p := by
    intro p q hp hpq hqb
    have hstep' : ∀ n, a < n → n < b → (fun m => -g m) (n + 1) - (fun m => -g m) n ≤ -lam := by
      intro n hn1 hn2; dsimp only; linarith [hstep_lb n hn1 hn2]
    have key : -g q - -g p ≤ ((q : ℝ) - p) * (-lam) :=
      step_accum (g := fun m => -g m) hstep' p hp q hpq hqb
    rw [mul_neg] at key; linarith
  have hstrictmono : ∀ p q, a < p → p < q → q ≤ b → g p < g q := by
    intro p q hp hpq hqb
    have h := hacc_lo p q hp (le_of_lt hpq) hqb
    have hpos : (0 : ℝ) < ((q : ℝ) - p) * lam := by
      apply mul_pos _ hlam
      have : (p : ℝ) < q := by exact_mod_cast hpq
      linarith
    linarith
  set φ : ℕ → ℤ := fun n => ⌊g n⌋ with hφdef
  set K := (Finset.Ioc a b).image φ with hKdef
  have hmaps : ∀ n ∈ Finset.Ioc a b, φ n ∈ K := fun n hn => Finset.mem_image_of_mem φ hn
  -- STEP 1: triangle over fibres
  have hStep1 : ‖∑ n ∈ Finset.Ioc a b, eK (f n)‖
      ≤ ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => eK (f n))]
    exact norm_sum_le _ _
  -- PER-FIBRE bound
  have hfibre : ∀ k ∈ K,
      ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖ ≤ 2/(3*δ)+2*(δ/lam)+2 := by
    intro k _
    set Fk := (Finset.Ioc a b).filter (fun n => φ n = k) with hFkdef
    set Gk := (Finset.Ioc a b).filter
      (fun n => (k : ℝ) + δ ≤ g n ∧ g n ≤ (k : ℝ) + 1 - δ) with hGkdef
    have hGsub : Gk ⊆ Fk := by
      intro n hn
      rw [hGkdef, Finset.mem_filter] at hn
      obtain ⟨hnIoc, hlb, hub⟩ := hn
      rw [hFkdef, Finset.mem_filter]
      refine ⟨hnIoc, ?_⟩
      rw [hφdef]
      exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hsplit : ∑ n ∈ Fk, eK (f n)
        = (∑ n ∈ Fk \ Gk, eK (f n)) + (∑ n ∈ Gk, eK (f n)) :=
      (Finset.sum_sdiff hGsub).symm
    rw [hsplit]
    refine le_trans (norm_add_le _ _) ?_
    -- good part via kusmin
    have hgood : ‖∑ n ∈ Gk, eK (f n)‖ ≤ 2/(3*δ) := by
      obtain ⟨a', b', ha', hb', hGeq⟩ :=
        fibre_is_interval hstrictmono ((k : ℝ) + δ) ((k : ℝ) + 1 - δ)
      have hGkeq : Gk = Finset.Ioc a' b' := by rw [hGkdef]; exact hGeq
      rw [hGkeq]
      apply kusmin_small hδpos hδsmall
      · intro n hn1 hn2
        have hnmem : n ∈ Gk := by rw [hGkeq]; exact Finset.mem_Ioc.mpr ⟨hn1, hn2⟩
        rw [hGkdef, Finset.mem_filter] at hnmem
        exact hnmem.2.1
      · intro n hn1 hn2
        have hnmem : n ∈ Gk := by rw [hGkeq]; exact Finset.mem_Ioc.mpr ⟨hn1, hn2⟩
        rw [hGkdef, Finset.mem_filter] at hnmem
        exact hnmem.2.2
      · intro n hn1 hn2
        exact le_of_lt (hstrictmono n (n + 1) (by omega) (by omega) (by omega))
    -- bad part via count_window
    have hbad : ‖∑ n ∈ Fk \ Gk, eK (f n)‖ ≤ 2*(δ/lam)+2 := by
      have hcardbound : ((Fk \ Gk).card : ℝ) ≤ 2*(δ/lam)+2 := by
        set Left := (Finset.Ioc a b).filter
          (fun n => (k : ℝ) ≤ g n ∧ g n < (k : ℝ) + δ) with hLeftdef
        set Right := (Finset.Ioc a b).filter
          (fun n => (k : ℝ) + 1 - δ ≤ g n ∧ g n < (k : ℝ) + 1 - δ + δ) with hRightdef
        have hsubLR : Fk \ Gk ⊆ Left ∪ Right := by
          intro n hn
          rw [Finset.mem_sdiff] at hn
          obtain ⟨hnFk, hnGk⟩ := hn
          rw [hFkdef, Finset.mem_filter] at hnFk
          obtain ⟨hnIoc, hφk⟩ := hnFk
          rw [hφdef] at hφk
          obtain ⟨hgk1, hgk2⟩ := Int.floor_eq_iff.mp hφk
          rw [hGkdef, Finset.mem_filter, not_and] at hnGk
          have hnotpred := hnGk hnIoc
          rw [not_and_or] at hnotpred
          rw [Finset.mem_union]
          rcases hnotpred with h | h
          · left
            rw [hLeftdef, Finset.mem_filter]
            rw [not_le] at h
            exact ⟨hnIoc, hgk1, h⟩
          · right
            rw [hRightdef, Finset.mem_filter]
            rw [not_le] at h
            refine ⟨hnIoc, le_of_lt h, ?_⟩
            have he : (k : ℝ) + 1 - δ + δ = (k : ℝ) + 1 := by ring
            rw [he]; exact hgk2
        have hcLR : (Fk \ Gk).card ≤ Left.card + Right.card :=
          le_trans (Finset.card_le_card hsubLR) (Finset.card_union_le Left Right)
        have hLeftC : (Left.card : ℝ) ≤ δ / lam + 1 :=
          count_window hlam hacc_lo (k : ℝ) δ (le_of_lt hδpos)
        have hRightC : (Right.card : ℝ) ≤ δ / lam + 1 :=
          count_window hlam hacc_lo ((k : ℝ) + 1 - δ) δ (le_of_lt hδpos)
        have hcast : ((Fk \ Gk).card : ℝ) ≤ (Left.card : ℝ) + (Right.card : ℝ) := by
          exact_mod_cast hcLR
        linarith only [hcast,hLeftC,hRightC]
      calc ‖∑ n ∈ Fk \ Gk, eK (f n)‖
          ≤ ∑ n ∈ Fk \ Gk, ‖eK (f n)‖ := norm_sum_le _ _
        _ = ∑ n ∈ Fk \ Gk, (1 : ℝ) := by simp [eK_norm]
        _ = ((Fk \ Gk).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 2*(δ/lam)+2 := hcardbound
    linarith only [hgood,hbad]
  -- STEP 2: sum the fibre bounds
  have hStep2 : ∑ k ∈ K,
      ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖
      ≤ (K.card : ℝ) * (2/(3*δ)+2*(δ/lam)+2) := by
    calc ∑ k ∈ K, ‖∑ n ∈ (Finset.Ioc a b).filter (fun n => φ n = k), eK (f n)‖
        ≤ ∑ _k ∈ K, (2/(3*δ)+2*(δ/lam)+2) := Finset.sum_le_sum hfibre
      _ = (K.card : ℝ) * (2/(3*δ)+2*(δ/lam)+2) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- fibre count K ≤ c·lam·L + 2
  have hKcard : (K.card : ℝ) ≤ V+2 := by
    have hφmono : ∀ n ∈ Finset.Ioc a b, φ (a + 1) ≤ φ n ∧ φ n ≤ φ b := by
      intro n hn
      obtain ⟨hna, hnb⟩ := Finset.mem_Ioc.mp hn
      simp only [hφdef]
      refine ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hna) with h | h
        · exact le_of_eq (congrArg g h)
        · exact le_of_lt (hstrictmono (a + 1) n (by omega) h hnb)
      · rcases eq_or_lt_of_le hnb with h | h
        · exact le_of_eq (congrArg g h)
        · exact le_of_lt (hstrictmono n b hna h (le_refl b))
    have hKsub : K ⊆ Finset.Icc (φ (a + 1)) (φ b) := by
      intro z hz
      rw [hKdef, Finset.mem_image] at hz
      obtain ⟨n, hn, rfl⟩ := hz
      rw [Finset.mem_Icc]
      exact hφmono n hn
    have hmemA : a + 1 ∈ Finset.Ioc a b :=
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hφab : φ (a + 1) ≤ φ b := (hφmono (a + 1) hmemA).2
    have hcardZ : (K.card : ℤ) ≤ φ b + 1 - φ (a + 1) := by
      have h1 : K.card ≤ (Finset.Icc (φ (a + 1)) (φ b)).card := Finset.card_le_card hKsub
      have h2 : ((Finset.Icc (φ (a + 1)) (φ b)).card : ℤ) = φ b + 1 - φ (a + 1) := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (show (0 : ℤ) ≤ φ b + 1 - φ (a + 1) by omega)]
      calc (K.card : ℤ) ≤ ((Finset.Icc (φ (a + 1)) (φ b)).card : ℤ) := by exact_mod_cast h1
        _ = φ b + 1 - φ (a + 1) := h2
    have hKR : (K.card : ℝ) ≤ (φ b : ℝ) + 1 - (φ (a + 1) : ℝ) := by
      calc (K.card : ℝ) = ((K.card : ℤ) : ℝ) := by push_cast; ring
        _ ≤ ((φ b + 1 - φ (a + 1) : ℤ) : ℝ) := by exact_mod_cast hcardZ
        _ = (φ b : ℝ) + 1 - (φ (a + 1) : ℝ) := by push_cast; ring
    have hfb : (φ b : ℝ) ≤ g b := by rw [hφdef]; exact Int.floor_le (g b)
    have hfa : g (a + 1) - 1 < (φ (a + 1) : ℝ) := by
      rw [hφdef]; exact Int.sub_one_lt_floor (g (a + 1))
    change g b-g (a+1)≤V at span
    linarith only [hKR,hfb,hfa,span]
  exact hStep1.trans (hStep2.trans (mul_le_mul_of_nonneg_right hKcard (by positivity)))

end
end LegendreP2.TruncatedDifference
