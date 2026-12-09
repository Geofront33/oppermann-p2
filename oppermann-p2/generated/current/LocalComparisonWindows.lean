import OppermannP2.Analytic.ScoreSieveLocalOrder
import OppermannP2.Analytic.ScoreSieveWordMasksTransport
import OppermannP2.Analytic.HeadTail.HeadTailIntervalTransportAudit
import Batteries.Tactic.OpenPrivate

/-! Restrict a comparison to the range actually occupied by its row key.
Column cutoffs outside that range are clamped before taking Fourier cost. -/

namespace OppermannP2.LocalComparisonWindows

open Finset LegendreP2.Comparison ScoreSieveWordMasks
open scoped Classical
open private bounded_sub bounded_ext bit_norm from OppermannP2.Analytic.ScoreSieveWordMasksTransport

noncomputable section

def clamp (origin span key : ℕ) : ℕ := min (key-origin) (span+1)

theorem clamp_le (origin span key : ℕ) : clamp origin span key ≤ span+1 := min_le_right ..

theorem lt_clamp {origin span key endpoint : ℕ}
    (left : origin ≤ key) (right : key ≤ origin+span) :
    (clamp origin span key < clamp origin span endpoint) ↔ key < endpoint := by
  unfold clamp
  omega

theorem transport_less {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S : ℝ} (h : Bounded A B K S) (hS : 0 ≤ S)
    {D : ℕ} [NeZero D] (hD : 5000 ≤ D)
    (origin span : ℕ) (fit : span+1 < D) (key : α → ℕ) (endpoint : β → ℕ)
    (occ : ∀ i ∈ A, origin ≤ key i ∧ key i ≤ origin+span) :
    Bounded A B (fun i j => bit (key i < endpoint j)*K i j)
      ((1.018+0.32*Real.log (D:ℝ))*S) := by
  let code := clamp origin span
  have localBound := ScoreTie.transport_less_local A B h hS hD
    (fun i => code (key i)) (fun j => code (endpoint j))
    (fun i => (clamp_le origin span (key i)).trans_lt fit)
    (fun j => (clamp_le origin span (endpoint j)).trans_lt fit)
  intro a b ha hb
  have exactSum :
      (∑ i ∈ A, ∑ j ∈ B, a i*b j*(bit (key i < endpoint j)*K i j)) =
      ∑ i ∈ A, ∑ j ∈ B, a i*b j*((if code (key i) < code (endpoint j) then 1 else 0)*K i j) := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j _
    by_cases lt : key i < endpoint j <;> simp [code, lt_clamp (occ i hi).1 (occ i hi).2, bit, lt]
  rw [exactSum]
  exact localBound a b ha hb

theorem transport_interval {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S : ℝ} (h : Bounded A B K S) (hS : 0 ≤ S)
    {D : ℕ} [NeZero D] (hD : 5000 ≤ D)
    (origin span : ℕ) (fit : span+1 < D) (key : α → ℕ) (low high : β → ℕ)
    (occ : ∀ i ∈ A, origin ≤ key i ∧ key i ≤ origin+span) :
    Bounded A B (fun i j => bit (low j ≤ key i ∧ key i < high j)*K i j)
      (2*(1.018+0.32*Real.log (D:ℝ))*S) := by
  have lower := transport_less h hS hD origin span fit key low occ
  have upper := transport_less h hS hD origin span fit key high occ
  have order := transport_local (bounded_sub upper lower) (fun _ => 1)
    (fun j => bit (low j ≤ high j)) (by simp) (fun _ => bit_norm _)
  rw [show 2*(1.018+0.32*Real.log (D:ℝ))*S =
    (1.018+0.32*Real.log (D:ℝ))*S+(1.018+0.32*Real.log (D:ℝ))*S by ring]
  apply bounded_ext order
  intro i j
  by_cases ordered : low j ≤ high j
  · by_cases left : key i < low j
    · simp [bit, ordered, left, left.trans_le ordered, Nat.not_le_of_lt left]
    · simp [bit, ordered, left, Nat.le_of_not_gt left]
  · have empty : ¬(low j ≤ key i ∧ key i < high j) := by omega
    simp [bit, ordered, empty]

#print axioms transport_less
#print axioms transport_interval

/-- A tested suffix rank pays its full deterministic charge and at
most one terminal charge, even when later positions attain the rank. -/
theorem word_rank_le (terminal charge : ℕ → ℤ) (checked : Bool) (word : List ℕ) (cap : ℕ)
    (terms : ∀ p ∈ word, (terminal p).toNat ≤ cap) :
    rank terminal charge checked word ≤ score charge word+cap+1 := by
  induction word generalizing checked with
  | nil => simp [rank, score]
  | cons p rest ih =>
    have first := terms p List.mem_cons_self
    have tail := ih (!checked) (fun q hq => terms q (List.mem_cons_of_mem p hq))
    rw [rank, max_le_iff, show score charge (p::rest) = (charge p).toNat+score charge rest by rfl]
    constructor
    · cases checked
      · exact Nat.zero_le _
      · change (terminal p).toNat+1 ≤ _
        omega
    · unfold addRank
      split_ifs <;> omega

theorem suffix_left_le (terminal charge : ℕ → ℤ) (J : ℕ) (checked : Bool)
    (head tail : List ℕ) (cap : ℕ) (terms : ∀ p ∈ tail, (terminal p).toNat ≤ cap) :
    suffixLeft terminal charge J checked head tail ≤ score charge (head++tail)+cap+1 := by
  unfold suffixLeft
  apply (min_le_left _ _).trans
  have bound := word_rank_le terminal charge checked tail cap terms
  rw [score_append]
  unfold addRank
  split_ifs <;> omega

/-- In a descending word with at least two factors, the pivot is at
most the square root of the product; each later factor is no larger. -/
theorem pivot_square_le {head pivot : ℕ} {tail : List ℕ}
    (order : pivot ≤ head) (positive : 0 < tail.prod) :
    pivot^2 ≤ (head::pivot::tail).prod := by
  simp only [pow_two, List.prod_cons]
  calc
    pivot*pivot ≤ head*pivot := Nat.mul_le_mul_right pivot order
    _ ≤ head*(pivot*tail.prod) := by
      apply Nat.mul_le_mul_left
      simpa using Nat.mul_le_mul_left pivot (Nat.succ_le_of_lt positive)

#print axioms suffix_left_le
#print axioms pivot_square_le

/-- Localize the three strict comparisons. The old tie normalization
is used on the two seam boundaries without changing their kernels. -/
theorem transport_tail {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} (h : Bounded A B K S) (hS : 0 ≤ S)
    {D Dh Dp Dr : ℕ} [NeZero D] [NeZero Dh] [NeZero Dp] [NeZero Dr]
    (pad : Padding D y) (hhsize : 5000 ≤ Dh) (hpsize : 5000 ≤ Dp) (hrsize : 5000 ≤ Dr)
    (left right rankLeft : α → ℕ)
    (seamLeft seamRight loLeft hiLeft loRight hiRight rankRight : β → ℕ)
    (hleft : ∀ i : α, left i < D) (hright : ∀ i : α, right i < D)
    (sleft : ∀ j : β, seamLeft j+1 < D) (sright : ∀ j : β, seamRight j < D)
    (lleft : ∀ j : β, loLeft j < D) (uleft : ∀ j : β, hiLeft j < D)
    (lright : ∀ j : β, loRight j < D)
    (kLeft kRight kJoint : α → ℕ) (nLeft nRight nJoint : β → ℕ)
    (eligibleLeft eligibleRight : α → Prop)
    (oLeft wLeft oRight wRight oRank wRank : ℕ)
    (leftFit : wLeft+1 < Dh) (rightFit : wRight+1 < Dp) (rankFit : wRank+1 < Dr)
    (leftOcc : ∀ i ∈ A, oLeft ≤ left i ∧ left i ≤ oLeft+wLeft)
    (rightOcc : ∀ i ∈ A, oRight ≤ right i ∧ right i ≤ oRight+wRight)
    (rankOcc : ∀ i ∈ A, oRank ≤ rankLeft i ∧ rankLeft i ≤ oRank+wRank) :
    let Jh := 1.018+0.32*Real.log (Dh:ℝ)
    let Jp := 1.018+0.32*Real.log (Dp:ℝ)
    let Jr := 1.018+0.32*Real.log (Dr:ℝ)
    Bounded A B (fun i j => bit (rankLeft i < rankRight j) *
      (bit (loLeft j ≤ left i ∧ left i < hiLeft j) *
       bit (loRight j ≤ right i ∧ right i < hiRight j) *
       twoSeamWeight (seamLeft j) (left i) (right i) (seamRight j)
        (bit (eligibleLeft i)*tieWeight (kLeft i) (nLeft j))
        (bit (eligibleRight i)*tieWeight (kRight i) (nRight j))
        (bit (eligibleLeft i)*bit (eligibleRight i)*
          jointTie (left i) (right i) (kLeft i) (kRight i) (kJoint i) (nLeft j) (nRight j) (nJoint j)) * K i j))
      (Jr*(4*Jh*Jp+4*comparisonCost y+1)*S) := by
  intro Jh Jp Jr
  have jhn : 0 ≤ Jh := by
    have log := Real.log_nonneg (show (1:ℝ) ≤ Dh by exact_mod_cast (show 1 ≤ Dh by omega))
    dsimp [Jh]
    linarith
  have jpn : 0 ≤ Jp := by
    have log := Real.log_nonneg (show (1:ℝ) ≤ Dp by exact_mod_cast (show 1 ≤ Dp by omega))
    dsimp [Jp]
    linarith
  have upper := transport_interval h hS hpsize oRight wRight rightFit right loRight
    (fun j => min (seamRight j) (hiRight j)) rightOcc
  have both := transport_interval upper (show 0 ≤ 2*Jp*S by positivity) hhsize oLeft wLeft leftFit
    left (fun j => max (seamLeft j+1) (loLeft j)) hiLeft leftOcc
  have allSeams := HeadTailIntervalTransport.transport_cut_seams h hS pad
    left right seamLeft seamRight loLeft hiLeft loRight hiRight
    hleft hright sleft sright lleft uleft lright
    kLeft kRight kJoint nLeft nRight nJoint eligibleLeft eligibleRight both
  have result := transport_less allSeams
    (show 0 ≤ 2*Jh*(2*Jp*S)+(4*comparisonCost y+1)*S from by
      have := pad.nonneg
      positivity) hrsize oRank wRank rankFit rankLeft rankRight rankOcc
  have fee : Jr*(2*Jh*(2*Jp*S)+(4*comparisonCost y+1)*S) =
      Jr*(4*Jh*Jp+4*comparisonCost y+1)*S := by ring
  change Bounded A B _ (Jr*(2*Jh*(2*Jp*S)+(4*comparisonCost y+1)*S)) at result
  rw [fee] at result
  exact result

#print axioms transport_tail

end
end OppermannP2.LocalComparisonWindows
