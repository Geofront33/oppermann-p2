import OppermannP2.Analytic.AdaptiveD9CompactPhysical

/-! Physical refund growth over a fixed set of boxes in one parity. -/

namespace OppermannP2.AdaptiveD9BandFixedPhysical

open Finset HalfTable FineD9 AdaptiveD9CompactPhysical

def Fits (K J Y : ℕ) (b : ℕ×ℕ) : Prop :=
  16*(b.2+1) ≤ 4*Y ∧
    16*(b.1+1)+16*(b.2+1) < K ∧
    16*(b.1+1)+16*(b.2+1) < 4*(J-Y)

instance (K J Y : ℕ) (b : ℕ×ℕ) : Decidable (Fits K J Y b) := by
  unfold Fits
  infer_instance

def initialGap (J Y : ℕ) (b : ℕ×ℕ) : ℕ :=
  4*(J-Y)-16*(b.1+b.2)-2

noncomputable def growth (J₀ Y₀ J Y : ℕ) (b : ℕ×ℕ) : ℝ :=
  1+(4*((J-Y)-(J₀-Y₀)):ℕ)/(initialGap J₀ Y₀ b:ℕ)

private theorem tiles_card_le (K Z J Y : ℕ) (b : ℕ×ℕ) :
    (localFineTiles K 0 Z J Y 252 b).card ≤ 256 := by
  unfold localFineTiles
  refine (card_filter_le ..).trans ?_
  rw [card_product,Nat.card_Ico,Nat.card_Ico]
  exact Nat.mul_le_mul (by omega : _ ≤ 16) (by omega : _ ≤ 16)

theorem box_grows {K₀ K Z J₀ Y₀ J Y : ℕ} (t₀ t : ℕ → Table) (b : ℕ×ℕ)
    (shape : Fits K₀ J₀ Y₀ b) (width_le : K₀ ≤ K) (trims : Y₀ ≤ Y) (yp : 0 < Y)
    (later : J₀-Y₀ ≤ J-Y)
    (readouts : ∀ v∈Icc (Z+1) 252, ∀ s<K₀, t v false s ≤ t₀ v false s)
    {paid : ℕ} (first : paid ≤ boxWord t₀ K₀ Z J₀ Y₀ b) :
    growth J₀ Y₀ J Y b*((Y₀:ℝ)*paid) ≤ (Y:ℝ)*boxWord t K Z J Y b+256*Y := by
  obtain ⟨right,room,gap⟩ := shape
  have pos : 0 < initialGap J₀ Y₀ b := by unfold initialGap; omega
  have fixed : localFineTiles K₀ 0 Z J₀ Y₀ 252 b = localFineTiles K₀ 0 Z J Y 252 b := by
    obtain ⟨p,q⟩ := b
    rw [AdaptiveD9BandPhysical.fixed_pair_tiles right room gap]
    rw [AdaptiveD9BandPhysical.fixed_pair_tiles (by omega) room (by omega)]
  have grows := boxWord_grows_from_initial t₀ (K:=K₀) (Z:=Z) b pos yp later fixed
    (fun i live => by
      change i∈localFineTiles K₀ 0 Z J₀ Y₀ 252 b at live
      simp only [localFineTiles,mem_filter,mem_product,mem_Ico] at live
      have l := live.1.1.1
      have r := live.1.2.1
      simp only [max_le_iff] at l r
      unfold initialGap
      omega)
  have compare : boxWord t₀ K₀ Z J Y b ≤ boxWord t K Z J Y b := by
    apply boxWord_mono width_le
    intro i live
    change i∈localFineTiles K₀ 0 Z J Y 252 b at live
    simp only [localFineTiles,mem_filter,mem_product,mem_Ico] at live
    have lo := live.1.1.1
    have hi := live.1.1.2
    simp only [max_le_iff] at lo
    simp only [lt_min_iff] at hi
    apply readouts _ _ _ live.2.2.1
    unfold pairCutoff rangePairCutoff
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have count : ((localFineTiles K₀ 0 Z J₀ Y₀ 252 b).card:ℝ) ≤ 256 := by
    exact_mod_cast tiles_card_le K₀ Z J₀ Y₀ b
  have paid' : (paid:ℝ) ≤ (boxWord t₀ K₀ Z J₀ Y₀ b:ℝ) := by exact_mod_cast first
  have compare' : (boxWord t₀ K₀ Z J Y b:ℝ) ≤ (boxWord t K Z J Y b:ℝ) := by exact_mod_cast compare
  calc
    _ ≤ growth J₀ Y₀ J Y b*((Y₀:ℝ)*boxWord t₀ K₀ Z J₀ Y₀ b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid' (by positivity))
        (by unfold growth; positivity)
    _ ≤ _ := grows
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left compare' (by positivity))
      (mul_le_mul_of_nonneg_right count (by positivity))

theorem sum_boxes_grows {K₀ K Z J₀ Y₀ J Y : ℕ}
    (t₀ t : ℕ → Table) (boxes : Finset (ℕ×ℕ)) (paid : (ℕ×ℕ)→ℕ)
    (shapes : ∀ b∈boxes, Fits K₀ J₀ Y₀ b) (width_le : K₀ ≤ K) (trims : Y₀ ≤ Y) (yp : 0 < Y)
    (later : J₀-Y₀ ≤ J-Y)
    (readouts : ∀ v∈Icc (Z+1) 252, ∀ s<K₀, t v false s ≤ t₀ v false s)
    (first : ∀ b∈boxes, paid b≤boxWord t₀ K₀ Z J₀ Y₀ b) :
    (∑ b∈boxes, growth J₀ Y₀ J Y b*((Y₀:ℝ)*paid b))-((boxes.card:ℝ)*256)*Y ≤
      (Y:ℝ)*∑ b∈boxes, (boxWord t K Z J Y b:ℝ) := by
  have each := sum_le_sum (s:=boxes) (fun b hb =>
    box_grows t₀ t b (shapes b hb) width_le trims yp later readouts (first b hb))
  rw [sum_add_distrib,←mul_sum] at each
  have rounding : (∑ _b∈boxes, (256:ℝ)*Y) = ((boxes.card:ℝ)*256)*Y := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [rounding] at each
  linarith only [each]

#print axioms box_grows
#print axioms sum_boxes_grows

end OppermannP2.AdaptiveD9BandFixedPhysical
