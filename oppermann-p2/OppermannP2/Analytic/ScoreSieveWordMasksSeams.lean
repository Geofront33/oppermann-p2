import OppermannP2.Analytic.ScoreSieveWordMasks
import OppermannP2.Analytic.ScoreTieSeams

/-! Exact front and mixed masks with tied Euler-score keys. -/

namespace OppermannP2.ScoreSieveWordMasks

open LegendreP2.NestedWeights LegendreP2.NestedGeometry
open ScoreSieveScoreGeometry (Pieces Envelope Route scoreSum scaledIntCharge)
open scoped Classical

noncomputable section

def top (key : ℕ → ℕ) (xs : List ℕ) : ℕ := (xs.head?).elim 0 key
def bot (key : ℕ → ℕ) (xs : List ℕ) : ℕ := (xs.getLast?).elim 0 key

private theorem top_eq {key : ℕ → ℕ} {xs : List ℕ} (nonempty : xs ≠ []) : top key xs = key (xs.head nonempty) := by
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons p xs => rfl

private theorem bot_eq {key : ℕ → ℕ} {xs : List ℕ} (nonempty : xs ≠ []) : bot key xs = key (xs.getLast nonempty) := by
  simp [bot,List.getLast?_eq_some_getLast nonempty]

private theorem seam_iff {key : ℕ → ℕ} {s c : List ℕ} (ns : s≠[]) (nc : c≠[])
    (os : s.Pairwise fun p q => key q ≤ key p) (oc : c.Pairwise fun p q => key q ≤ key p) :
    (∀ p ∈ s, ∀ q ∈ c, key q ≤ key p) ↔ top key c ≤ bot key s := by
  rw [top_eq nc,bot_eq ns]
  constructor
  · intro ordered
    exact ordered _ (List.getLast_mem ns) _ (List.head_mem nc)
  · intro middle p hp q hq
    exact (oc.rel_head hq).trans (middle.trans (os.rel_getLast hp))

theorem front_order {key : ℕ → ℕ} {s c : List ℕ} (ns : s≠[])
    (os : s.Pairwise fun p q => key q ≤ key p) (oc : c.Pairwise fun p q => key q ≤ key p) :
    (s++c).Pairwise (fun p q => key q ≤ key p) ↔ top key c ≤ bot key s := by
  by_cases nc : c=[]
  · simp [nc,top,os]
  · rw [List.pairwise_append,←seam_iff ns nc os oc]
    simp [os,oc]

theorem mixed_order {key : ℕ → ℕ} {s c h : List ℕ} (ns : s≠[]) (nc : c≠[]) (nh : h≠[])
    (os : s.Pairwise fun p q => key q ≤ key p) (oc : c.Pairwise fun p q => key q ≤ key p)
    (oh : h.Pairwise fun p q => key q ≤ key p) :
    (s++c++h).Pairwise (fun p q => key q ≤ key p) ↔
      top key c ≤ bot key s ∧ top key h ≤ bot key c := by
  rw [←seam_iff ns nc os oc,←seam_iff nc nh oc oh,List.pairwise_append,List.pairwise_append]
  constructor
  · intro ordered
    exact ⟨ordered.1.2.2,fun p hp q hq => ordered.2.2 p (List.mem_append_right s hp) q hq⟩
  · rintro ⟨first,second⟩
    refine ⟨⟨os,oc,first⟩,oh,?_⟩
    intro p hp q hq
    rcases List.mem_append.mp hp with before | middle
    · have inColumn := List.head_mem nc
      exact (second _ inColumn q hq).trans (first p before _ inColumn)
    · exact second p middle q hq

def seamWeight (lo hi : ℕ) (tied : ℂ) : ℂ := bit (lo<hi)+bit (lo=hi)*tied

theorem seamWeight_eq (lo hi : ℕ) (tied : ℂ) :
    seamWeight lo hi tied = if lo ≤ hi then (if lo=hi then tied else 1) else 0 := by
  rcases lt_trichotomy lo hi with less | rfl | greater
  · simp [seamWeight,bit,less,less.le,less.ne]
  · simp [seamWeight,bit]
  · simp [seamWeight,bit,greater.not_gt,greater.not_ge,greater.ne']

/-- If a front row is split at its last key, one ordered seam and the two
level cuts recover the exact tie-weighted accepted indicator. -/
theorem front_mask_exact {terminal charge : ℕ → ℤ} {J level : ℕ} (fits : level ≤ J)
    {key : ℕ → ℕ} {b bC : Bool} {s c : List ℕ} (ns : s≠[])
    (os : s.Pairwise fun p q => key q ≤ key p) (oc : c.Pairwise fun p q => key q ≤ key p)
    (afterPrefix : «after» b s = bC)
    (scores : ∀ p ∈ s++c, 0 ≤ charge p ∧ 0 ≤ terminal p) (tied : ℂ) :
    seamWeight (top key c) (bot key s) tied *
      (bit (prefixLeft terminal charge J b s < levelRight J level) *
       bit (middleLeft charge J s < middleRight terminal charge J level bC c)) =
      if (s++c).Pairwise (fun p q => key q ≤ key p) ∧
        accepted (fun l p => l-charge p) (fun l p => terminal p < l) (level:ℤ) b (s++c)
      then (if top key c=bot key s then tied else 1) else 0 := by
  rw [levelMask_front fits afterPrefix scores,seamWeight_eq]
  simp only [front_order ns os oc]
  unfold bit
  split_ifs <;> simp_all

def mixedOrderWeight (q u v w threshold qScore : ℕ) (firstTie secondTie jointTie : ℂ) : ℂ :=
  bit (q<u)*bit (v<w) + (bit (q=u)*firstTie)*bit (v<w) +
    bit (q<u)*(bit (v=w)*secondTie) + (bit (q=u)*bit (v=w))*jointTie -
    bit (qScore<threshold)*seamWeight v w secondTie

/-- The lower-score subtraction lies in the strict first-seam branch.
The joint term is therefore used exactly when both seams tie. -/
theorem mixedOrderWeight_eq {q u v w threshold qScore uScore : ℕ}
    (rowGate : threshold ≤ uScore) (order : qScore<uScore → q<u) (firstTie secondTie jointTie : ℂ) :
    mixedOrderWeight q u v w threshold qScore firstTie secondTie jointTie =
      if threshold≤qScore ∧ q≤u ∧ v≤w then
        (if q=u then if v=w then jointTie else firstTie else if v=w then secondTie else 1) else 0 := by
  by_cases admitted : threshold ≤ qScore
  · have first : q < u ↔ q≤u ∧ q≠u := by omega
    have second : v < w ↔ v≤w ∧ v≠w := by omega
    simp only [mixedOrderWeight,seamWeight,bit,first,second]
    by_cases hq : q≤u <;> by_cases hw : v≤w <;> by_cases eq₁ : q=u <;> by_cases eq₂ : v=w <;>
      simp_all [admitted.not_gt,not_le_of_gt]
  · have low := Nat.lt_of_not_ge admitted
    have first := order (low.trans_le rowGate)
    simp [mixedOrderWeight,seamWeight,bit,admitted,low,first,first.ne]

/-- The two strict-or-equal seams and the three parity-adjusted level cuts
form the complete mixed mask once the two local row and column tests hold. -/
theorem mixed_masks_exact {terminal charge : ℕ → ℤ} {J level : ℕ} (fits : level ≤ J)
    {key : ℕ → ℕ} {b bC bH : Bool} {s c h : List ℕ}
    (ns : s≠[]) (nc : c≠[]) (nh : h≠[])
    (os : s.Pairwise fun p q => key q ≤ key p) (oc : c.Pairwise fun p q => key q ≤ key p)
    (oh : h.Pairwise fun p q => key q ≤ key p)
    (afterPrefix : «after» b s = bC) (afterMiddle : «after» bC c = bH)
    (scores : ∀ p ∈ s++c++h, 0 ≤ charge p ∧ 0 ≤ terminal p)
    {threshold qScore uScore : ℕ} (rowGate : threshold ≤ uScore)
    (order : qScore<uScore → top key c<bot key s) (firstTie secondTie jointTie : ℂ) :
    mixedOrderWeight (top key c) (bot key s) (top key h) (bot key c) threshold qScore firstTie secondTie jointTie *
      levelMask terminal charge J level b bC bH s c h =
      if threshold ≤ qScore ∧ (s++c++h).Pairwise (fun p q => key q ≤ key p) ∧
        accepted (fun l p => l-charge p) (fun l p => terminal p < l) (level:ℤ) b (s++c++h)
      then (if top key c=bot key s then if top key h=bot key c then jointTie else firstTie
        else if top key h=bot key c then secondTie else 1) else 0 := by
  rw [mixedOrderWeight_eq rowGate order,levelMask_exact fits afterPrefix afterMiddle scores]
  simp only [mixed_order ns nc nh os oc oh]
  unfold bit
  split_ifs <;> simp_all

#print axioms front_mask_exact
#print axioms mixed_masks_exact

end
end OppermannP2.ScoreSieveWordMasks
