import OppermannP2.Analytic.ScoreSievePhysicalAssembly

/-! Conservation of the shifted sieve remainder under a choice of row
for each accepted modulus. The geometric cost of the choice is separate
from the coefficient identity. -/

namespace OppermannP2.ScoreSieveShiftedAssembly

open Finset Real TentTailCount ScoreSievePhysical ScoreSievePhysicalAxes
open ScoreSieveFirstLayer (primesBelow)
open ScoreSieveWordMasks (axes bin fiberWeight mem_axes sum_axes_eq_sum_moduli)
open LegendreP2.FullScore (Cell)
open LegendreP2.NestedWeights (accepted)
open scoped Classical

noncomputable section

abbrev RowSelector := ℕ → Finset ℕ → Finset ℕ

def capAt (baseCap : ℕ) (markCap : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p = 1 then baseCap else markCap p

def moduliAt (X : ℝ) (terminal : ℕ → ℤ) (baseCap : ℕ) (markCap : ℕ → ℕ) (p : ℕ) :
    Finset (Finset ℕ) :=
  acceptedModuli X terminal (capAt baseCap markCap p) (markChecked p)

theorem accepted_mono {terminal : ℕ → ℤ} {xs : List ℕ} {checked : Bool} {small large : ℤ}
    (le : small ≤ large)
    (h : accepted (fun s q => s - EulerScoreLaw.charge q) (fun s q => terminal q < s) small checked xs) :
    accepted (fun s q => s - EulerScoreLaw.charge q) (fun s q => terminal q < s) large checked xs := by
  induction xs generalizing small large checked with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨test, tail⟩ := h
    exact ⟨fun check => (test check).trans_le le, ih (sub_le_sub_right le _) tail⟩

theorem accepted_moduli_mono {X : ℝ} {terminal : ℕ → ℤ} {checked : Bool} {small large : ℕ}
    (le : small ≤ large) :
    acceptedModuli X terminal small checked ⊆ acceptedModuli X terminal large checked := by
  intro d hd
  obtain ⟨xs, hx, rfl⟩ := mem_image.mp hd
  obtain ⟨contained, passed⟩ := mem_filter.mp hx
  exact mem_image.mpr ⟨xs, mem_filter.mpr ⟨contained, accepted_mono (by exact_mod_cast le) passed⟩, rfl⟩

def rowCounts (selector : RowSelector) (key : ℕ → ℕ) (p : ℕ) (d : Finset ℕ) (i : ℕ) : ℕ :=
  (bin (selector p d) key i).card

def familyAt (X : ℝ) (terminal : ℕ → ℤ) (baseCap : ℕ) (markCap : ℕ → ℕ)
    (selector : RowSelector) (key : ℕ → ℕ) (p : ℕ) : Finset PrimeAxes :=
  @Finset.biUnion _ _ (Classical.decEq _) (moduliAt X terminal baseCap markCap p)
    fun d => axes d key (rowCounts selector key p d)

def supportAt (X : ℝ) (terminal : ℕ → ℤ) (baseCap : ℕ) (markCap : ℕ → ℕ)
    (selector : RowSelector) (key : ℕ → ℕ) : Finset MarkedAxes :=
  markedSupport (allMarks X) (familyAt X terminal baseCap markCap selector key)

def weightAt (X : ℝ) (selector : RowSelector) (key : ℕ → ℕ) (a : MarkedAxes) : ℝ :=
  let d := a.2.1 ∪ a.2.2
  markCoefficient X a.1 * fiberWeight d key (rowCounts selector key a.1 d) * (-1 : ℝ)^d.card

private theorem fit {r d : Finset ℕ} (sub : r ⊆ d) (key : ℕ → ℕ) (i : ℕ) :
    (bin r key i).card ≤ (bin d key i).card := by
  apply card_le_card
  intro q hq
  simp only [bin, mem_filter] at hq ⊢
  exact ⟨sub hq.1, hq.2⟩

private theorem classical_union (a b : Finset ℕ) :
    (letI : DecidableEq ℕ := Classical.decEq ℕ; a ∪ b) = a ∪ b := by
  ext q
  simp only [mem_union]

private theorem classical_image (key : ℕ → ℕ) (a : Finset ℕ) :
    @Finset.image ℕ ℕ (Classical.decEq ℕ) key a = a.image key := by
  ext q
  simp only [mem_image]

private theorem classical_inter (a b : Finset ℕ) :
    (letI : DecidableEq ℕ := Classical.decEq ℕ; a ∩ b) = a ∩ b := by
  ext q
  simp only [mem_inter]

theorem mem_supportAt {X : ℝ} {terminal : ℕ → ℤ} {baseCap : ℕ} {markCap : ℕ → ℕ}
    {selector : RowSelector} {key : ℕ → ℕ} {a : MarkedAxes} :
    a ∈ supportAt X terminal baseCap markCap selector key ↔
      a.1 ∈ allMarks X ∧
      a.2.1 ∪ a.2.2 ∈ moduliAt X terminal baseCap markCap a.1 ∧
      a.2 ∈ axes (a.2.1 ∪ a.2.2) key (rowCounts selector key a.1 (a.2.1 ∪ a.2.2)) := by
  simp only [supportAt, mem_markedSupport, familyAt, mem_biUnion]
  constructor
  · rintro ⟨mark, d, hd, split⟩
    have union := (mem_axes.mp split).1
    rw [classical_union] at union
    exact ⟨mark, union ▸ hd, union ▸ split⟩
  · rintro ⟨mark, hd, split⟩
    exact ⟨mark, _, hd, split⟩

theorem weight_at_factorized {X : ℝ} {terminal : ℕ → ℤ} {baseCap : ℕ} {markCap : ℕ → ℕ}
    {selector : RowSelector} {key : ℕ → ℕ} {a : MarkedAxes}
    (ha : a ∈ supportAt X terminal baseCap markCap selector key) :
    weightAt X selector key a =
      markCoefficient X a.1 * (-1 : ℝ)^a.2.1.card * (-1 : ℝ)^a.2.2.card *
        ∏ i ∈ a.2.1.image key ∩ a.2.2.image key,
          (Nat.choose ((bin a.2.1 key i).card + (bin a.2.2 key i).card)
            (bin a.2.1 key i).card : ℝ)⁻¹ := by
  obtain ⟨_, axesMem⟩ := mem_markedSupport.mp ha
  obtain ⟨d, _, hd⟩ := mem_biUnion.mp axesMem
  have split := hd
  simp only [axes, mem_image] at split
  obtain ⟨r, hr, axesEq⟩ := split
  have rowEq : r = a.2.1 := congrArg Prod.fst axesEq
  have colEq : (letI : DecidableEq ℕ := Classical.decEq ℕ; d \ r) = a.2.2 :=
    congrArg Prod.snd axesEq
  have disjoint := (mem_axes.mp hd).2.1
  have union := (mem_axes.mp hd).1
  unfold weightAt
  rw [← classical_union, union]
  dsimp only
  have fiber := ScoreSieveWordMasks.fiberWeight_shared hr
  unfold ScoreSieveWordMasks.sharedBins at fiber
  rw [colEq, rowEq] at fiber
  simp only [classical_image, classical_inter] at fiber
  rw [fiber, ← union, classical_union, card_union_of_disjoint disjoint, pow_add]
  ac_rfl

theorem admissible_at {X : ℝ} {terminal : ℕ → ℤ} {baseCap : ℕ} {markCap : ℕ → ℕ}
    {selector : RowSelector} {key : ℕ → ℕ} {a : MarkedAxes}
    (large : (3 : ℝ) ≤ exp ((31/250 : ℝ) * log X))
    (ha : a ∈ supportAt X terminal baseCap markCap selector key) :
    Admissible (ordinarySet X) a := by
  obtain ⟨mark, axesMem⟩ := mem_markedSupport.mp ha
  obtain ⟨d, hd, ha⟩ := mem_biUnion.mp axesMem
  have union := (mem_axes.mp ha).1
  rw [classical_union] at union
  have ordinary : d ⊆ ordinarySet X := acceptedModuli_subset hd
  refine ⟨fun q hq => ordinary (union ▸ mem_union_left _ hq),
    fun q hq => ordinary (union ▸ mem_union_right _ hq), ?_⟩
  rcases mem_insert.mp mark with h | hp
  · exact Or.inl h
  · obtain ⟨prime, lo, _⟩ := mem_markedPrimes.mp hp
    have three : 3 ≤ a.1 := by exact_mod_cast large.trans lo
    exact Or.inr ⟨prime, prime.odd_iff.mpr three, fun h => (mem_ordinarySet.mp h).2.2.not_ge lo⟩

theorem remainder_at_eq_support (n A B baseCap : ℕ) (markCap : ℕ → ℕ) (terminal : ℕ → ℤ)
    (selector : RowSelector) (key : ℕ → ℕ)
    (subset : ∀ p ∈ allMarks (reference n), ∀ d ∈ moduliAt (reference n) terminal baseCap markCap p,
      selector p d ⊆ d) :
    remainderAt n A B baseCap markCap terminal =
      ∑ a ∈ supportAt (reference n) terminal baseCap markCap selector key,
        weightAt (reference n) selector key a *
          ScoreSieveOddTent.discrepancy (B-A) A ((encode a).1 * (encode a).2) := by
  let X := reference n
  let E (p : ℕ) := ScoreSieveHardExpansion.remainder (B-A) A p terminal EulerScoreLaw.charge
    (capAt baseCap markCap p : ℤ) (markChecked p) (primesBelow (cutoff n))
  let payoff (p : ℕ) (d : Finset ℕ) :=
    (-1 : ℝ)^d.card * ScoreSieveOddTent.discrepancy (B-A) A (p * product d)
  calc
    _ = ∑ p ∈ allMarks X, markCoefficient X p * E p := by
      simp only [allMarks, sum_insert (unit_not_marked X)]
      unfold remainderAt
      have negTerm : (∑ p ∈ markedPrimes (log X), markCoefficient X p * E p) =
          -(∑ p ∈ markedPrimes (log X), markWeight (log X) p *
            ScoreSieveHardExpansion.remainder (B-A) A p terminal EulerScoreLaw.charge
              (markCap p : ℤ) true (primesBelow (cutoff n))) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro p hp
        have ne : p ≠ 1 := (mem_markedPrimes.mp hp).1.ne_one
        simp [E, capAt, markChecked, markCoefficient, ne]
      rw [negTerm, sub_eq_add_neg]
      simp [E, capAt, markCoefficient, markChecked, X, logReference]
    _ = ∑ p ∈ allMarks X, markCoefficient X p * ∑ d ∈ moduliAt X terminal baseCap markCap p,
        payoff p d := by
      apply sum_congr rfl
      intro p _
      congr 1
      exact remainder_eq_accepted_moduli (B-A) A p X terminal (capAt baseCap markCap p) (markChecked p)
    _ = _ := by
      rw [supportAt, sum_markedSupport]
      apply sum_congr rfl
      intro p hp
      have fiber := sum_axes_eq_sum_moduli (moduliAt X terminal baseCap markCap p) key
        (rowCounts selector key p) (fun d hd i _ => fit (subset p hp d hd) key i) (payoff p)
      rw [← fiber, mul_sum]
      refine sum_congr ?_ ?_
      · ext a
        simp only [familyAt, X, mem_biUnion]
      intro a ha
      obtain ⟨_, _, member⟩ := mem_biUnion.mp ha
      have disjoint := (mem_axes.mp member).2.1
      rw [encode_product disjoint]
      simp only [weightAt, payoff, classical_union, mul_assoc, X]

theorem remainder_at_eq_physical (n A B baseCap : ℕ) (markCap : ℕ → ℕ) (terminal : ℕ → ℤ)
    (selector : RowSelector) (key : ℕ → ℕ)
    (large : 3 ≤ cutoff n)
    (subset : ∀ p ∈ allMarks (reference n), ∀ d ∈ moduliAt (reference n) terminal baseCap markCap p,
      selector p d ⊆ d) :
    let X := reference n
    remainderAt n A B baseCap markCap terminal =
      ∑ c ∈ physicalSupport (supportAt X terminal baseCap markCap selector key),
        weightAt X selector key (decode (ordinarySet X) c) *
          ScoreSieveOddTent.discrepancy (B-A) A (c.1 * c.2) := by
  dsimp only
  rw [remainder_at_eq_support n A B baseCap markCap terminal selector key subset]
  let S := supportAt (reference n) terminal baseCap markCap selector key
  have admissible (a : MarkedAxes) (ha : a ∈ S) := admissible_at large ha
  have prime (q : ℕ) (hq : q ∈ ordinarySet (reference n)) := (mem_ordinarySet.mp hq).1
  rw [← sum_physicalSupport S admissible prime (fun a => weightAt (reference n) selector key a *
    ScoreSieveOddTent.discrepancy (B-A) A ((encode a).1 * (encode a).2))]
  apply sum_congr rfl
  intro c hc
  rw [((mem_physicalSupport admissible prime).mp hc).2]

theorem remainder_at_eq_branches {Branch : Type*} [DecidableEq Branch]
    (n A B baseCap : ℕ) (markCap : ℕ → ℕ) (terminal : ℕ → ℤ)
    (selector : RowSelector) (key : ℕ → ℕ)
    (subset : ∀ p ∈ allMarks (reference n), ∀ d ∈ moduliAt (reference n) terminal baseCap markCap p,
      selector p d ⊆ d)
    (branches : Finset Branch) (branch : ℕ → Finset ℕ → Branch)
    (covers : ∀ p ∈ allMarks (reference n), ∀ d ∈ moduliAt (reference n) terminal baseCap markCap p,
      branch p d ∈ branches) :
    let X := reference n
    let source := supportAt X terminal baseCap markCap selector key
    remainderAt n A B baseCap markCap terminal =
      ∑ t ∈ branches, ∑ a ∈ source with branch a.1 (a.2.1 ∪ a.2.2) = t,
        weightAt X selector key a * ScoreSieveOddTent.discrepancy (B-A) A ((encode a).1 * (encode a).2) := by
  dsimp only
  rw [remainder_at_eq_support n A B baseCap markCap terminal selector key subset]
  symm
  refine sum_fiberwise_of_maps_to (fun a ha => ?_) _
  obtain ⟨hp, ha⟩ := mem_markedSupport.mp ha
  obtain ⟨d, hd, axesMem⟩ := mem_biUnion.mp ha
  have union := (mem_axes.mp axesMem).1
  rw [classical_union] at union
  rw [union]
  exact covers a.1 hp d hd

#print axioms remainder_at_eq_physical
#print axioms remainder_at_eq_branches
#print axioms weight_at_factorized
#print axioms accepted_moduli_mono

end
end OppermannP2.ScoreSieveShiftedAssembly
