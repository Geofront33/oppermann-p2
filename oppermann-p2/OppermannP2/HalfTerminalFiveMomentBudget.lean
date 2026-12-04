import OppermannP2.HalfTerminalFiveMomentReceipts

/-! Use the 11 checked words of one shared tail in every compatible row. -/

namespace OppermannP2.HalfTerminalFive

open Finset
open LegendreP2.Elementary (up)
open HalfTerminalQuadratic (centeredFee)
open private sum_range_eq_word from OppermannP2.HalfTerminalFiveMomentReceipts

set_option maxRecDepth 18000

private def receiptWord (words : List ℕ) (i : ℕ) : ℕ := words[i]?.getD 0

private theorem momentWord_read {n r : ℕ} {c : ℕ → ℕ} {words : List ℕ}
    (verified : momentAndVariationWords n c=words) (live : r<9) :
    receiptWord words r=momentWord n c r := by
  rw [←verified]
  unfold receiptWord momentAndVariationWords
  rw [List.getElem?_append_left (by simpa using live), List.getElem?_map, List.getElem?_range live]
  rfl

private theorem variationWord_read {n : ℕ} {c : ℕ → ℕ} {words : List ℕ}
    (verified : momentAndVariationWords n c=words) :
    receiptWord words 9=variationWord n c true ∧ receiptWord words 10=variationWord n c false := by
  rw [←verified]
  unfold receiptWord momentAndVariationWords
  rw [List.getElem?_append_right (by simp),List.getElem?_append_right (by simp)]
  exact ⟨rfl,rfl⟩

noncomputable def momentBudget (words : List ℕ) (d : ℝ) : ℝ :=
  let m := fun r => (receiptWord words r:ℝ)/momentScale
  m 0-d*m 1+d^2*m 2-d^3*m 3+d^4*m 4-d^5*m 5+d^6*m 6-d^7*m 7+d^8*m 8

theorem momentBoundAt_le_budget {firstScore n : ℕ} {c : ℕ → ℕ} {words : List ℕ} {d : ℝ}
    (positive : 0<firstScore)
    (verified : ∀ r<9, receiptWord words r=momentWordAt firstScore n c r) (shift : 0≤d) :
    sharedMomentBound (range n) (fun j => (firstScore+j:ℕ)) (fun j => c j) d ≤ momentBudget words d := by
  have upper (r : ℕ) (live : r<9) (even : r%2=0) :
      tailMoment (range n) (fun j => (firstScore+j:ℕ)) (fun j => c j) r ≤ (receiptWord words r:ℝ)/momentScale := by
    rw [verified r live]
    exact momentAt_le_word positive n c even
  have lower (r : ℕ) (live : r<9) (odd : r%2=1) :
      (receiptWord words r:ℝ)/momentScale ≤ tailMoment (range n) (fun j => (firstScore+j:ℕ)) (fun j => c j) r := by
    rw [verified r live]
    exact word_le_momentAt positive n c odd
  unfold sharedMomentBound momentBudget
  dsimp only
  gcongr
  all_goals first | exact upper _ (by decide) (by decide) | exact lower _ (by decide) (by decide)

private theorem momentBound_le_budget {n : ℕ} {c : ℕ → ℕ} {words : List ℕ} {d : ℝ}
    (verified : momentAndVariationWords n c=words) (shift : 0 ≤ d) :
    sharedMomentBound (range n) (fun j => (7921+j:ℕ)) (fun j => c j) d ≤ momentBudget words d :=
  momentBoundAt_le_budget (by decide : 0<7921) (fun _ live => momentWord_read verified live) shift

noncomputable def sharedTailBudget (words : List ℕ) (n h d : ℕ) : ℝ :=
  momentBudget words d/h+(receiptWord words 9:ℝ)/h*((21107000:ℝ)/10^12)+
  (receiptWord words 10:ℝ)/h/12001+6*n

theorem sharedTailCost_le_budget {n d h : ℕ} {c : ℕ → ℕ} {words : List ℕ}
    (verified : momentAndVariationWords n c=words) (height : 0 < h)
    (room : 7921+n+d≤29088) :
    (∑ j∈range n, (centeredFee (7921+j+d) (up (c j) h) (up (c (j+1)) h):ℝ)) ≤
      sharedTailBudget words n h d := by
  have domain (j : ℕ) (live : j∈range n) : 7921≤7921+j+d ∧ 7921+j+d<29088 ∧
      (0:ℝ)<((7921+j:ℕ):ℝ) ∧ ((7921+j+d:ℕ):ℝ)=((7921+j:ℕ):ℝ)+d := by
    have before := mem_range.mp live
    exact ⟨by omega,by omega,by positivity,by push_cast; rfl⟩
  have upper := shared_centeredFee_sum_le (range n) (fun j => 7921+j+d) c
    (fun j => c (j+1)) (fun j => (7921+j:ℕ)) height (Nat.cast_nonneg (α:=ℝ) d) domain
  have decreases : (∑ j∈range n, ((c j-c (j+1):ℕ):ℝ))=(receiptWord words 9:ℝ) := by
    rw [←Nat.cast_sum,sum_range_eq_word,(variationWord_read verified).1]
    rfl
  have increases : (∑ j∈range n, ((c (j+1)-c j:ℕ):ℝ))=(receiptWord words 10:ℝ) := by
    rw [←Nat.cast_sum,sum_range_eq_word,(variationWord_read verified).2]
    rfl
  rw [decreases,increases,card_range] at upper
  refine upper.trans ?_
  have polynomial := div_le_div_of_nonneg_right (momentBound_le_budget verified (Nat.cast_nonneg d))
    (Nat.cast_nonneg (α:=ℝ) h)
  unfold sharedTailBudget
  linarith only [polynomial]

#print axioms sharedTailCost_le_budget
#print axioms momentBoundAt_le_budget

end OppermannP2.HalfTerminalFive
