import OppermannP2.Analytic.WeightedMarkedRectangle

/-! Price squarefree modulus lags by their common interval density. -/

namespace OppermannP2.BrunLag

open Finset Real
open private negative_nonnegative negative_antitone from OppermannP2.Analytic.BrunLagWeights

private theorem count_of_injective_squarefree_image
    {a : Finset ℕ} {i j x y : ℕ} {f : ℕ → ℕ}
    (ordered : i ≤ j) (within : x ≤ y) (length : y-x=j-i)
    (injective : Set.InjOn f ↑(a ∩ Icc i j))
    (lands : ∀ k∈a∩Icc i j, f k ∈ Icc x y ∧ Squarefree (f k)) :
    ((a∩Icc i j).card:ℝ) ≤ 0.622*((Icc i j).card:ℝ)+32 := by
  have counted := LegendreP2.DyadicSquarefree.squarefree_interval
    (a := (x:ℝ)) (b := ((y+1:ℕ):ℝ)) (by positivity) (Nat.cast_le.mpr (by omega))
  rw [Nat.ceil_natCast,Nat.ceil_natCast] at counted
  have subset : (a∩Icc i j).image f ⊆ (Ico x (y+1)).filter Squarefree := by
    intro item member
    obtain ⟨k,hk,rfl⟩ := mem_image.mp member
    obtain ⟨located,squarefree⟩ := lands k hk
    obtain ⟨lo,hi⟩ := mem_Icc.mp located
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,squarefree⟩
  have sameCard : (Icc x y).card = (Icc i j).card := by
    simp only [Nat.card_Icc]
    omega
  have span : ((y+1:ℕ):ℝ)-(x:ℝ) = ((Icc x y).card:ℝ) := by
    rw [Nat.card_Icc,Nat.cast_sub (by omega : x ≤ y+1)]
  rw [span,sameCard] at counted
  have images := card_image_of_injOn injective
  rw [←images]
  exact (Nat.cast_le.mpr (card_le_card subset)).trans counted

theorem forward_squarefree_count {D : Finset ℕ} {u R i j : ℕ}
    (sq : ∀ d∈D, Squarefree d) (ordered : i ≤ j) :
    ((BrunRectangle.forwardLags D R u∩Icc i j).card:ℝ) ≤ 0.622*((Icc i j).card:ℝ)+32 := by
  apply count_of_injective_squarefree_image (f:=fun k => u+k) (x:=u+i) (y:=u+j)
    ordered (by omega) (by omega) (fun _ _ _ _ equal => Nat.add_left_cancel equal)
  intro k member
  obtain ⟨lag,inRange⟩ := mem_inter.mp member
  obtain ⟨lo,hi⟩ := mem_Icc.mp inRange
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,sq _ (mem_filter.mp lag).2⟩

theorem backward_squarefree_count {D : Finset ℕ} {u R i j : ℕ}
    (sq : ∀ d∈D, Squarefree d) (ordered : i ≤ j) (room : j ≤ u) :
    ((WeightedBrunLags.backwardLags D R u∩Icc i j).card:ℝ) ≤ 0.622*((Icc i j).card:ℝ)+32 := by
  refine count_of_injective_squarefree_image (f:=fun k => u-k) (x:=u-j) (y:=u-i)
    ordered (by omega) (by omega) ?_ ?_
  · intro k hk l hl equal
    have kLive := (mem_filter.mp (mem_inter.mp hk).1).2.1
    have lLive := (mem_filter.mp (mem_inter.mp hl).1).2.1
    dsimp only at equal
    omega
  · intro k member
    obtain ⟨lag,inRange⟩ := mem_inter.mp member
    obtain ⟨lo,hi⟩ := mem_Icc.mp inRange
    exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,sq _ (mem_filter.mp lag).2.2⟩

private theorem negative_weight_le_one {R k : ℕ} (hk : 1 ≤ k) :
    negativeWeight R k ≤ 1 := by
  have root : (1:ℝ) ≤ sqrt k := by
    have bound : (1:ℝ) ≤ k := by exact_mod_cast hk
    simpa only [sqrt_one] using sqrt_le_sqrt bound
  unfold negativeWeight
  exact (div_le_one (lt_of_lt_of_le zero_lt_one root)).2
    ((sub_le_self _ (by positivity)).trans root)

theorem squarefree_weighted_lags {a : Finset ℕ} {R : ℕ} (hR : 0 < R) (lags : a ⊆ Icc 1 R)
    (count : ∀ i j, 1 ≤ i → i ≤ j → j ≤ R →
      ((a ∩ Icc i j).card:ℝ) ≤ 0.622*((Icc i j).card:ℝ)+32) :
    (∑ k∈a,positiveWeight R k) ≤ 0.622*((4/15)*R)+32*(385/1000) ∧
    (∑ k∈a,negativeWeight R k) ≤ 0.622*((4/3)*sqrt R)+32 := by
  refine ⟨positive_weighted_count_le hR lags (by norm_num) (by norm_num) count,?_⟩
  have radius : 0 < (R:ℝ) := by exact_mod_cast hR
  have weighted := weighted_count_interval_le a (fun k => negativeWeight R k) lags (M:=1)
    (by norm_num) (by norm_num)
    (fun k hk => ⟨negative_nonnegative radius (by exact_mod_cast (mem_Icc.mp hk).2),
      negative_weight_le_one (mem_Icc.mp hk).1⟩)
    (fun {i j k} first last ij jk => (min_le_right _ _).trans (negative_antitone radius
      ⟨by exact_mod_cast (show 0 < j by omega),by exact_mod_cast (jk.trans last)⟩
      ⟨by exact_mod_cast (show 0 < k by omega),by exact_mod_cast last⟩ (by exact_mod_cast jk))) count
  have sumBound := mul_le_mul_of_nonneg_left (sum_negative_weight_le (Nat.zero_le R) hR)
    (by norm_num : (0:ℝ) ≤ 0.622)
  simp only [Nat.zero_add] at sumBound
  linarith only [weighted,sumBound]

#print axioms squarefree_weighted_lags

end OppermannP2.BrunLag
