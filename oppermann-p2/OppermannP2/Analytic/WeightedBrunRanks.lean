import OppermannP2.Analytic.WeightedBrunLags
import Mathlib.Data.Finset.Sort

/-! Weighted complete differencing via the ranks of distinct positive gaps. -/

namespace OppermannP2.WeightedBrunRanks

open Finset Real BrunRectangle WeightedBrunLags

noncomputable section

private def K (d : ℕ) : ℝ := (sqrt (d:ℝ))⁻¹

private theorem inverse_prefix (n : ℕ) : (∑ v ∈ range n, K (v+1)) ≤ 2*sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have rn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have p : 0 < sqrt ((n:ℝ)+1) := sqrt_pos.mpr (by positivity)
    have mono : sqrt (n:ℝ) ≤ sqrt ((n:ℝ)+1) := sqrt_le_sqrt (by linarith)
    have inc : (sqrt ((n:ℝ)+1))⁻¹ ≤ 2*(sqrt ((n:ℝ)+1)-sqrt n) := by
      rw [←one_div]
      apply (div_le_iff₀ p).mpr
      have ss := mul_self_sqrt (show (0:ℝ)≤(n:ℝ)+1 by positivity)
      have sn := mul_self_sqrt rn
      nlinarith only [ss,sn,sq_nonneg (sqrt ((n:ℝ)+1)-sqrt (n:ℝ))]
    have h := add_le_add ih inc
    simpa only [K,Nat.cast_succ,Nat.cast_add,Nat.cast_one] using
      h.trans_eq (show (2*sqrt n+2*(sqrt ((n:ℝ)+1)-sqrt n)) =
        2*sqrt ((n:ℝ)+1) by ring)

private theorem inverse_rank (D : Finset ℕ) (positive : ∀ d ∈ D, 0 < d) :
    (∑ d ∈ D, K d) ≤ 2*sqrt (D.card:ℝ) := by
  let e := D.orderEmbOfFin (k := D.card) rfl
  have ep (k : Fin D.card) : 0 < e k := positive _ (D.orderEmbOfFin_mem rfl k)
  have he (k : ℕ) (hk : k < D.card) : k+1 ≤ e ⟨k,hk⟩ := by
    induction k with
    | zero => exact ep _
    | succ k ih =>
      apply lt_of_le_of_lt (ih (by omega))
      exact e.strictMono (by simp)
  have hh : (∑ k : Fin D.card, K (e k)) ≤ ∑ k : Fin D.card, K ((k:ℕ)+1) := by
    apply sum_le_sum
    intro k _
    unfold K
    exact inv_anti₀ (sqrt_pos.mpr (by positivity))
      (sqrt_le_sqrt (Nat.cast_le.mpr (he k.val k.isLt)))
  rw [← sum_image (f := K) (fun _ _ _ _ eq => e.injective eq), image_orderEmbOfFin_univ] at hh
  rw [Fin.sum_univ_eq_sum_range (fun k => K (k+1)) D.card] at hh
  exact hh.trans (inverse_prefix D.card)

private theorem gap_card {B : Finset ℕ} {R u : ℕ} :
    (forwardLags B R u).card + (backwardLags B R u).card ≤ B.card := by
  let F := forwardLags B R u
  let C := backwardLags B R u
  have fwd : F.image (u+·) ⊆ B.filter (u < ·) := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨(mem_filter.mp hd).2,by have := (mem_Ico.mp (mem_filter.mp hd).1).1; omega⟩
  have bwd : C.image (u-·) ⊆ B.filter (· ≤ u) := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨(mem_filter.mp hd).2.2,Nat.sub_le _ _⟩
  have fCount := card_le_card fwd
  have bCount := card_le_card bwd
  rw [card_image_of_injOn (fun _ _ _ _ h => by omega)] at fCount
  rw [card_image_of_injOn (fun a ha b hb h => by
    have p := (mem_filter.mp ha).2.1
    have q := (mem_filter.mp hb).2.1
    omega)] at bCount
  have counts : (B.filter (u < ·)).card+(B.filter (· ≤ u)).card = B.card := by
    simpa only [not_lt] using card_filter_add_card_filter_not (s := B) (p := fun v => u < v)
  exact (Nat.add_le_add fCount bCount).trans_eq counts

/-- In the complete reciprocal rectangle, every retained positive gap is
paid once from each endpoint. -/
theorem gap_budgets (B : Finset ℕ) (R u : ℕ) :
    ((∑ _d ∈ forwardLags B R u, (1:ℝ)) + (∑ _d ∈ backwardLags B R u, (1:ℝ)) ≤ B.card) ∧
    ((∑ d ∈ forwardLags B R u, K d) + (∑ d ∈ backwardLags B R u, K d) ≤
      2*sqrt (2*(B.card:ℝ))) := by
  have cnt : ((forwardLags B R u).card:ℝ)+(backwardLags B R u).card ≤ B.card := by
    exact_mod_cast (gap_card (B:=B) (R:=R) (u:=u))
  constructor
  · simpa using cnt
  have one := inverse_rank (forwardLags B R u) (fun d hd=> (mem_Ico.mp (mem_filter.mp hd).1).1)
  have two := inverse_rank (backwardLags B R u) (fun d hd=> (mem_Ico.mp (mem_filter.mp hd).1).1)
  let V := ((forwardLags B R u).card:ℝ)
  let W := ((backwardLags B R u).card:ℝ)
  have root : sqrt V+sqrt W ≤ sqrt (2*(B.card:ℝ)) := by
    apply (le_sqrt (by positivity) (by positivity)).mpr
    have hv := sq_sqrt (show 0≤V by dsimp [V]; positivity)
    have hw := sq_sqrt (show 0≤W by dsimp [W]; positivity)
    nlinarith only [sq_nonneg (sqrt V-sqrt W),hv,hw,cnt]
  exact (add_le_add one two).trans (by nlinarith only [root])

/-- All ordered positive pairs in a dyadic block satisfy the complete
weighted D6 estimates. -/
theorem full (B : Finset ℕ) {P : ℕ} (inside : B ⊆ Ico P (2*P)) (a : ℕ → ℝ) :
    (2*(∑ u ∈ B, ∑ v ∈ B.filter (u<·), a u*a v) ≤ (B.card:ℝ)*(∑ u ∈ B, (a u)^2)) ∧
    (2*(∑ u ∈ B, ∑ v ∈ B.filter (u<·), a u*a v*K (v-u)) ≤
      (2*sqrt (2*(B.card:ℝ)))*(∑ u ∈ B, (a u)^2)) := by
  have change_of_index (u : ℕ) (hu : u ∈ B) (W : ℕ → ℝ) :
      (∑ v ∈ B.filter (u<·), a u*a v*W (v-u)) =
      ∑ d ∈ forwardLags B P u, a u*a (u+d)*W d := by
    apply sum_bij (fun v _ => v-u)
    · intro v hv
      obtain ⟨vB,lt⟩ := mem_filter.mp hv
      have lo := (mem_Ico.mp (inside hu)).1
      have hi := (mem_Ico.mp (inside vB)).2
      exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), by simpa only [Nat.add_sub_of_le lt.le] using vB⟩
    · intro v hv w hw eq
      have vp := (mem_filter.mp hv).2
      have wp := (mem_filter.mp hw).2
      omega
    · intro d hd
      obtain ⟨dR,member⟩ := mem_filter.mp hd
      exact ⟨u+d,mem_filter.mpr ⟨member,by have := (mem_Ico.mp dR).1; omega⟩,by omega⟩
    · intro v hv
      simp only [Nat.add_sub_of_le (mem_filter.mp hv).2.le]
  have positive := norm_lags_combined B P a (fun _ => 1) (fun _ _=>zero_le_one)
    (fun u _=>(gap_budgets B P u).1)
  have negative := norm_lags_combined B P a K (fun _ _=>inv_nonneg.mpr (sqrt_nonneg _))
    (fun u _=>(gap_budgets B P u).2)
  rw [←sum_congr rfl (fun u hu=>change_of_index u hu (fun _=>1))] at positive
  simp only [mul_one] at positive
  rw [←sum_congr rfl (fun u hu=>change_of_index u hu K)] at negative
  exact ⟨positive,negative⟩

end
end OppermannP2.WeightedBrunRanks
