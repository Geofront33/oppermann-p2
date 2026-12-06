import OppermannP2.Analytic.ScoreSieveWordMasksTransport
import Batteries.Tactic.OpenPrivate

/-! An upper and a lower test on the same row coordinate cost an
interval comparison. Tied seams retain their existing normalization. -/

namespace OppermannP2.HeadTailIntervalTransport

open LegendreP2.Comparison ScoreSieveWordMasks
open private transport_lt bit_norm bounded_add bounded_sub bounded_ext
  transport_weighted_eq transport_joint from OppermannP2.Analytic.ScoreSieveWordMasksTransport
open scoped Classical

noncomputable section

private theorem guard_column {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S : ℝ} (bound : Bounded A B K S) (ok : β → Prop) :
    Bounded A B (fun i j => bit (ok j) * K i j) S := by
  simpa only [one_mul] using transport_local bound (fun _ => 1) (fun j => bit (ok j))
    (by simp) (fun _ => bit_norm _)

/-- Two comparisons on one coordinate can use a difference of cuts
instead of a product. -/
theorem transport_interval {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D : ℕ} [NeZero D]
    (bound : Bounded A B K S) (S0 : 0 ≤ S) (pad : Padding D y)
    (x : α → ℕ) (lo hi : β → ℕ)
    (hx : ∀ i, x i < D) (hl : ∀ j, lo j < D) (hh : ∀ j, hi j < D) :
    Bounded A B (fun i j => bit (lo j ≤ x i ∧ x i < hi j) * K i j)
      ((2 * comparisonCost y) * S) := by
  have lower := transport_lt bound S0 pad x lo hx hl
  have upper := transport_lt bound S0 pad x hi hx hh
  have cut := guard_column (bounded_sub upper lower) (fun j => lo j ≤ hi j)
  rw [show (2 * comparisonCost y) * S = comparisonCost y * S + comparisonCost y * S by ring]
  apply bounded_ext cut
  intro i j
  by_cases order : lo j ≤ hi j
  · by_cases low : x i < lo j
    · have high := low.trans_le order
      simp [bit, order, low, high, Nat.not_le_of_lt low]
    · simp [bit, order, low, Nat.le_of_not_gt low]
  · have empty : ¬(lo j ≤ x i ∧ x i < hi j) := by omega
    simp [bit, order, empty]

private theorem bit_and (P Q : Prop) : (bit (P ∧ Q) : ℂ) = bit P * bit Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [bit, hp, hq]

/-- A single descending seam with both extra tests on its row
coordinate. On the tied seam the tests only depend on the column. -/
theorem transport_cut_seam {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y : ℝ} {D : ℕ} [NeZero D]
    (bound : Bounded A B K S) (S0 : 0 ≤ S) (pad : Padding D y)
    (x : α → ℕ) (seam lo hi : β → ℕ)
    (hx : ∀ i, x i < D) (hs : ∀ j, seam j + 1 < D)
    (hl : ∀ j, lo j < D) (hh : ∀ j, hi j < D)
    (k : α → ℕ) (n : β → ℕ) (eligible : α → Prop) :
    Bounded A B (fun i j => bit (lo j ≤ x i ∧ x i < hi j) *
      seamWeight (seam j) (x i) (bit (eligible i) * tieWeight (k i) (n j)) * K i j)
      ((2 * comparisonCost y + 1) * S) := by
  have strict := transport_interval bound S0 pad x (fun j => max (seam j + 1) (lo j))
    hi hx (fun j => max_lt (hs j) (hl j)) hh
  have tied := transport_local
    (transport_weighted_eq bound x seam hx (fun j => (Nat.lt_succ_self _).trans (hs j)) k n)
    (fun i => bit (eligible i)) (fun j => bit (lo j ≤ seam j ∧ seam j < hi j))
    (fun _ => bit_norm _) (fun _ => bit_norm _)
  rw [show (2 * comparisonCost y + 1) * S = (2 * comparisonCost y) * S + S by ring]
  apply bounded_ext (bounded_add strict tied)
  intro i j
  have interior : (max (seam j + 1) (lo j) ≤ x i ∧ x i < hi j) =
      ((lo j ≤ x i ∧ x i < hi j) ∧ seam j < x i) := propext (by omega)
  have boundary : ((lo j ≤ seam j ∧ seam j < hi j) ∧ x i = seam j) =
      ((lo j ≤ x i ∧ x i < hi j) ∧ seam j = x i) := propext (by omega)
  have boundaryBit : (bit (lo j ≤ seam j ∧ seam j < hi j) : ℂ) * bit (x i = seam j) =
      bit (lo j ≤ x i ∧ x i < hi j) * bit (seam j = x i) := by
    simpa only [bit_and] using congrArg (fun p : Prop => (bit p : ℂ)) boundary
  rw [interior, bit_and, seamWeight]
  linear_combination bit (eligible i) * tieWeight (k i) (n j) * K i j * boundaryBit

/-- Independent interval restrictions on the two seam coordinates.
The strict-interior price is an input, so a quotient with a mandatory
tie can drop that term. The joint normalization costs one. -/
theorem transport_cut_seams {α β : Type*} {A : Finset α} {B : Finset β}
    {K : α → β → ℂ} {S y strictCost : ℝ} {D : ℕ} [NeZero D]
    (bound : Bounded A B K S) (S0 : 0 ≤ S) (pad : Padding D y)
    (x₁ x₂ : α → ℕ) (seam₁ seam₂ lo₁ hi₁ lo₂ hi₂ : β → ℕ)
    (hx₁ : ∀ i, x₁ i < D) (hx₂ : ∀ i, x₂ i < D)
    (hs₁ : ∀ j, seam₁ j + 1 < D) (hs₂ : ∀ j, seam₂ j < D)
    (hl₁ : ∀ j, lo₁ j < D) (hh₁ : ∀ j, hi₁ j < D)
    (hl₂ : ∀ j, lo₂ j < D)
    (k₁ k₂ ku : α → ℕ) (n₁ n₂ nu : β → ℕ) (eligible₁ eligible₂ : α → Prop)
    (bothStrict : Bounded A B (fun i j =>
      bit (max (seam₁ j + 1) (lo₁ j) ≤ x₁ i ∧ x₁ i < hi₁ j) *
        (bit (lo₂ j ≤ x₂ i ∧ x₂ i < min (seam₂ j) (hi₂ j)) * K i j)) strictCost) :
    Bounded A B (fun i j => bit (lo₁ j ≤ x₁ i ∧ x₁ i < hi₁ j) *
      bit (lo₂ j ≤ x₂ i ∧ x₂ i < hi₂ j) *
      twoSeamWeight (seam₁ j) (x₁ i) (x₂ i) (seam₂ j)
        (bit (eligible₁ i) * tieWeight (k₁ i) (n₁ j))
        (bit (eligible₂ i) * tieWeight (k₂ i) (n₂ j))
        (bit (eligible₁ i) * bit (eligible₂ i) *
          jointTie (x₁ i) (x₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j)) * K i j)
      (strictCost + (4 * comparisonCost y + 1) * S) := by
  let J := 2 * comparisonCost y
  have seam₁Fit (j : β) := (Nat.lt_succ_self (seam₁ j)).trans (hs₁ j)
  let lower (j : β) := max (seam₁ j + 1) (lo₁ j)
  let upper (j : β) := min (seam₂ j) (hi₂ j)
  let ok₁ (j : β) := lo₁ j ≤ seam₁ j ∧ seam₁ j < hi₁ j
  let ok₂ (j : β) := lo₂ j ≤ seam₂ j ∧ seam₂ j < hi₂ j
  have hLower (j : β) : lower j < D := max_lt (hs₁ j) (hl₁ j)
  have hUpper (j : β) : upper j < D := (min_le_left ..).trans_lt (hs₂ j)
  have lowStrict := transport_interval bound S0 pad x₁ lower hi₁ hx₁ hLower hh₁
  have upStrict := transport_interval bound S0 pad x₂ lo₂ upper hx₂ hl₂ hUpper
  change Bounded A B (fun i j => bit (lower j ≤ x₁ i ∧ x₁ i < hi₁ j) *
    (bit (lo₂ j ≤ x₂ i ∧ x₂ i < upper j) * K i j)) strictCost at bothStrict
  have firstTie := transport_weighted_eq upStrict x₁ seam₁ hx₁ seam₁Fit k₁ n₁
  have secondTie := transport_weighted_eq lowStrict x₂ seam₂ hx₂ hs₂ k₂ n₂
  have bothTie := transport_joint bound x₁ x₂ seam₁ seam₂ hx₁ hx₂ seam₁Fit hs₂ k₁ k₂ ku n₁ n₂ nu
  have first := transport_local firstTie (fun i => bit (eligible₁ i)) (fun j => bit (ok₁ j))
    (fun _ => bit_norm _) (fun _ => bit_norm _)
  have second := transport_local secondTie (fun i => bit (eligible₂ i)) (fun j => bit (ok₂ j))
    (fun _ => bit_norm _) (fun _ => bit_norm _)
  have tied := transport_local bothTie (fun i => bit (eligible₁ i ∧ eligible₂ i))
    (fun j => bit (ok₁ j ∧ ok₂ j)) (fun _ => bit_norm _) (fun _ => bit_norm _)
  rw [show strictCost + (4 * comparisonCost y + 1) * S =
    strictCost+J*S+J*S+S by dsimp [J]; ring]
  apply bounded_ext (bounded_add (bounded_add (bounded_add bothStrict first) second) tied)
  intro i j
  have interior₁ : (lower j ≤ x₁ i ∧ x₁ i < hi₁ j) =
      ((lo₁ j ≤ x₁ i ∧ x₁ i < hi₁ j) ∧ seam₁ j < x₁ i) := propext (by dsimp [lower]; omega)
  have interior₂ : (lo₂ j ≤ x₂ i ∧ x₂ i < upper j) =
      ((lo₂ j ≤ x₂ i ∧ x₂ i < hi₂ j) ∧ x₂ i < seam₂ j) := propext (by dsimp [upper]; omega)
  have boundary₁ : (ok₁ j ∧ x₁ i = seam₁ j) =
      ((lo₁ j ≤ x₁ i ∧ x₁ i < hi₁ j) ∧ seam₁ j = x₁ i) := propext (by dsimp [ok₁]; omega)
  have boundary₂ : (ok₂ j ∧ x₂ i = seam₂ j) =
      ((lo₂ j ≤ x₂ i ∧ x₂ i < hi₂ j) ∧ x₂ i = seam₂ j) := propext (by dsimp [ok₂]; omega)
  let a : ℂ := bit (lo₁ j ≤ x₁ i ∧ x₁ i < hi₁ j)
  let b : ℂ := bit (lo₂ j ≤ x₂ i ∧ x₂ i < hi₂ j)
  have firstBoundary : (bit (ok₁ j) : ℂ) * bit (x₁ i = seam₁ j) =
      a * bit (seam₁ j = x₁ i) := by
    unfold a
    rw [← bit_and, ← bit_and, boundary₁]
  have secondBoundary : (bit (ok₂ j) : ℂ) * bit (x₂ i = seam₂ j) =
      b * bit (x₂ i = seam₂ j) := by
    unfold b
    rw [← bit_and, ← bit_and, boundary₂]
  have jointBoundary : (bit (ok₁ j ∧ ok₂ j) : ℂ) * bit (x₁ i = seam₁ j) * bit (x₂ i = seam₂ j) =
      a * b * bit (seam₁ j = x₁ i) * bit (x₂ i = seam₂ j) := by
    calc
      _ = ((bit (ok₁ j) : ℂ) * bit (x₁ i = seam₁ j)) *
          (bit (ok₂ j) * bit (x₂ i = seam₂ j)) := by rw [bit_and]; ring
      _ = _ := by rw [firstBoundary, secondBoundary]; ring
  have firstInterior : (bit (lower j ≤ x₁ i ∧ x₁ i < hi₁ j) : ℂ) =
      a * bit (seam₁ j < x₁ i) := by rw [interior₁, bit_and]
  have secondInterior : (bit (lo₂ j ≤ x₂ i ∧ x₂ i < upper j) : ℂ) =
      b * bit (x₂ i < seam₂ j) := by rw [interior₂, bit_and]
  simp only [firstInterior, secondInterior, twoSeamWeight, mixedOrderWeight,
    show (bit ((0 : ℕ) < 0) : ℂ) = 0 by simp [bit], zero_mul, sub_zero,
    bit_and (eligible₁ i) (eligible₂ i)]
  change _ = a * b * _ * K i j
  linear_combination
    (bit (eligible₁ i) * tieWeight (k₁ i) (n₁ j) * b * bit (x₂ i < seam₂ j) * K i j) * firstBoundary +
    (bit (eligible₂ i) * tieWeight (k₂ i) (n₂ j) * a * bit (seam₁ j < x₁ i) * K i j) * secondBoundary +
    (bit (eligible₁ i) * bit (eligible₂ i) *
      jointTie (x₁ i) (x₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j) * K i j) * jointBoundary

#print axioms transport_interval
#print axioms transport_cut_seam
#print axioms transport_cut_seams

end
end OppermannP2.HeadTailIntervalTransport
