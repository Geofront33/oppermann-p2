import OppermannP2.Analytic.HeadTail.HeadTailDecodedSupportAudit
import OppermannP2.Analytic.HeadTail.HeadTailRankCutsAudit
import OppermannP2.Analytic.ScoreSieveWordMasksSeams

/-! The tests of the physical low-mark split are one interval per seam
and one residual rank comparison. The endpoints depend only on the column. -/

namespace OppermannP2.HeadTailLowCuts

open Real Finset HeadTailRankCuts ScoreSieveWordMasks
open ScoreSieveScoreGeometry (Pieces scoreSum)
open ScoreSievePhysicalFootprint (eulerCharge)
open EulerScoreLaw (charge delta law)
open LegendreP2.NestedWeights (accepted)
open LegendreP2.NestedGeometry («after»)
open private top_eq bot_eq from OppermannP2.Analytic.ScoreSieveWordMasksSeams

noncomputable section

def fits (mark cap : ℝ) (mid : List ℕ) : Prop := mark + scoreSum eulerCharge mid ≤ cap

def stopTest (mark cap : ℝ) (mid : List ℕ) (pivot : ℕ) : Prop :=
  cap < mark + scoreSum eulerCharge mid + eulerCharge pivot

def headTest (terminal : ℕ → ℤ) (checked : Bool) (level : ℕ) (mid : List ℕ) (head : ℕ) : Prop :=
  (checked = true → terminal head < (level : ℤ)) ∧
    (rank terminal charge (!checked) mid ≠ 0 →
      charge head + (rank terminal charge (!checked) mid : ℤ) ≤ (level : ℤ))

def tailTest (terminal : ℕ → ℤ) (checked : Bool) (level : ℕ) (mid : List ℕ)
    (head : ℕ) (tail : List ℕ) : Prop :=
  addRank (score charge [head]) (rank terminal charge («after» (!checked) mid) tail) ≤
    level - score charge mid

theorem accepted_split {terminal : ℕ → ℤ} (checked : Bool) (level head : ℕ) (mid tail : List ℕ)
    (positiveScores : ∀ p ∈ [head] ++ mid ++ tail, 0 ≤ terminal p) :
    accepted (fun l q => l-charge q) (fun l q => terminal q < l) (level : ℤ)
      checked ([head] ++ mid ++ tail) ↔
      headTest terminal checked level mid head ∧ tailTest terminal checked level mid head tail := by
  rw [accepted_iff_rank (charge := charge) (fun p hp => ⟨Int.natCast_nonneg _, positiveScores p hp⟩),
    Int.toNat_natCast, rank_three]
  have terminal0 : 0 ≤ terminal head := positiveScores head (by simp)
  have boolHead : rank terminal charge checked [head] ≤ level ↔
      (checked = true → terminal head < (level : ℤ)) := by
    cases checked <;> simp [rank, addRank]
    omega
  have scoreHead : (score charge [head] : ℤ) = charge head := by
    simp [score, charge]
  have middle : addRank (score charge [head]) (rank terminal charge (!checked) mid) ≤ level ↔
      (rank terminal charge (!checked) mid ≠ 0 →
        charge head + (rank terminal charge (!checked) mid : ℤ) ≤ (level : ℤ)) := by
    by_cases empty : rank terminal charge (!checked) mid = 0
    · simp [addRank, empty]
    · rw [addRank, ite_eq_right empty, ← scoreHead, ← Nat.cast_add, Nat.cast_le]
      exact ⟨fun h _ => h, fun h => h empty⟩
  simp only [headTest, tailTest, «after», boolHead, middle, and_assoc]

theorem suffix_addresses {terminal : ℕ → ℤ} {J level : ℕ} (fits : level ≤ J)
    (checked : Bool) (head : ℕ) (mid tail : List ℕ) :
    tailTest terminal checked level mid head tail ↔
      suffixLeft terminal charge J («after» (!checked) mid) [head] tail <
        suffixRight charge J level mid :=
  (suffix_cut terminal charge fits _ _ _ _).symm

theorem top_iff {key : ℕ → ℕ} {mid : List ℕ}
    (ordered : mid.Pairwise (fun p q => key q ≤ key p)) (k : ℕ) :
    (∀ q ∈ mid, key q ≤ k) ↔ top key mid ≤ k := by
  by_cases empty : mid = []
  · simp [empty, top]
  · rw [top_eq empty]
    exact ⟨fun h => h _ (List.head_mem empty), fun h _ hq => (ordered.rel_head hq).trans h⟩

theorem bottom_iff {key : ℕ → ℕ} {mid : List ℕ} (nonempty : mid ≠ [])
    (ordered : mid.Pairwise (fun p q => key q ≤ key p)) (k : ℕ) :
    (∀ q ∈ mid, k ≤ key q) ↔ k ≤ bot key mid := by
  rw [bot_eq nonempty]
  exact ⟨fun h => h _ (List.getLast_mem nonempty), fun h _ hq => h.trans (ordered.rel_getLast hq)⟩

theorem seam_addresses {key : ℕ → ℕ} {mid : List ℕ} {D : ℕ}
    (D0 : 0 < D) (keys : ∀ p ∈ mid, key p < D) : top key mid < D ∧ bot key mid < D := by
  by_cases empty : mid = []
  · simpa only [empty, top, bot, List.head?_nil, List.getLast?_nil, Option.elim_none, and_self] using D0
  · rw [top_eq empty, bot_eq empty]
    exact ⟨keys _ (List.head_mem empty), keys _ (List.getLast_mem empty)⟩

/-- A real-valued cap induces a lower cutoff on the existing integer key.
Thus no rounding assumption on the physical mark is needed. -/
theorem stop_cut (P : Finset ℕ) {terminal : ℕ → ℤ} {D : ℕ}
    (primes : ∀ p ∈ P, p.Prime) (keys : ∀ p ∈ P, actualKey terminal p < D)
    (choices : ∀ p ∈ P, ∃ w > 0, (terminal p,w) ∈ law p) (mark cap : ℝ) (mid : List ℕ) :
    ∃ cut ≤ D, ∀ p ∈ P, stopTest mark cap mid p ↔ cut ≤ actualKey terminal p := by
  obtain ⟨cut, cutBound, read⟩ := cutoff_of_downward P (actualKey terminal) keys
    (fun p => mark + scoreSum eulerCharge mid + eulerCharge p ≤ cap) (by
      intro p hp q hq order pass
      obtain ⟨w, hw, lawP⟩ := choices p hp
      obtain ⟨v, hv, lawQ⟩ := choices q hq
      have rankOrder := (score_order (primes p hp) (primes q hq) lawP lawQ hw hv order).1
      have chargeOrder : eulerCharge p ≤ eulerCharge q :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast rankOrder) (by norm_num [delta])
      linarith only [chargeOrder, pass])
  refine ⟨cut, cutBound, fun p hp => ?_⟩
  simpa only [stopTest, not_le, not_lt] using not_congr (read p hp)

private theorem ordered_split {key : ℕ → ℕ} {head pivot : ℕ} {mid rest : List ℕ}
    (shortOrdered : (head :: pivot :: rest).Pairwise (fun p q => key q ≤ key p))
    (middleOrdered : mid.Pairwise (fun p q => key q ≤ key p)) :
    ([head] ++ mid ++ (pivot :: rest)).Pairwise (fun p q => key q ≤ key p) ↔
      (∀ q ∈ mid, key q ≤ key head) ∧ (∀ q ∈ mid, key pivot ≤ key q) := by
  obtain ⟨headAbove, tailSorted⟩ := List.pairwise_cons.mp shortOrdered
  constructor
  · intro h
    change (head :: (mid ++ (pivot :: rest))).Pairwise _ at h
    obtain ⟨headMid, tailMid⟩ := List.pairwise_cons.mp h
    exact ⟨fun q hq => headMid q (List.mem_append_left _ hq),
      fun q hq => (List.pairwise_append.mp tailMid).2.2 q hq pivot List.mem_cons_self⟩
  · rintro ⟨firstSeam,lastSeam⟩
    change (head :: (mid ++ (pivot :: rest))).Pairwise _
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨middleOrdered,tailSorted,?_⟩⟩
    · intro q hq
      exact (List.mem_append.mp hq).elim (firstSeam q) (headAbove q)
    · intro q hq p hp
      have bound : key p ≤ key pivot := (List.mem_cons.mp hp).elim
        (fun h => by rw [h]) (fun h => (List.pairwise_cons.mp tailSorted).1 p h)
      exact bound.trans (lastSeam q hq)

/-- A column has one upper cutoff for the head and one lower cutoff for
the stopping factor. Intersecting them with the two seams gives the two
comparison intervals, with the original suffix rank left over. -/
theorem tail_with_intervals (P : Finset ℕ) {terminal : ℕ → ℤ} {D : ℕ}
    (primes : ∀ p ∈ P, p.Prime) (keys : ∀ p ∈ P, actualKey terminal p < D)
    (choices : ∀ p ∈ P, ∃ w > 0, (terminal p,w) ∈ law p) (checked : Bool) (level : ℕ)
    (mark cap : ℝ) (mid : List ℕ) (ordinaryMid : ∀ q ∈ mid, q ∈ P)
    (middleOrdered : mid.Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p))
    (firstSeam lastSeam : ℕ)
    (firstEndpoint : ∀ k : ℕ, (∀ q ∈ mid, actualKey terminal q ≤ k) ↔ firstSeam ≤ k)
    (lastEndpoint : ∀ k < D, (∀ q ∈ mid, k ≤ actualKey terminal q) ↔ k ≤ lastSeam) :
    ∃ upper ≤ D, ∃ lower ≤ D, ∀ (head pivot : ℕ) (rest : List ℕ),
      head ∈ P → pivot ∈ P → (∀ p ∈ rest, p ∈ P) →
      (head :: pivot :: rest).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p) →
      ((([head] ++ mid ++ (pivot :: rest)).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p) ∧
        HeadTailPhysical.Route mark cap
          (⟨[head],mid,pivot::rest,rfl⟩ : Pieces ([head]++mid++pivot::rest)) ∧
        accepted (fun l q => l-charge q) (fun l q => terminal q < l) (level : ℤ)
          checked ([head] ++ mid ++ (pivot :: rest))) ↔
      (firstSeam ≤ actualKey terminal head ∧ actualKey terminal head < upper) ∧
        (lower ≤ actualKey terminal pivot ∧ actualKey terminal pivot ≤ lastSeam) ∧
        fits mark cap mid ∧ tailTest terminal checked level mid head (pivot :: rest)) := by
  obtain ⟨upper, upperBound, readHead⟩ := head_cut P primes keys choices checked
    (rank terminal charge (!checked) mid) (level : ℤ)
  obtain ⟨lower, lowerBound, readPivot⟩ := stop_cut P primes keys choices mark cap mid
  refine ⟨upper, upperBound, lower, lowerBound, ?_⟩
  intro head pivot rest goodHead goodPivot goodRest shortOrdered
  have positiveScores (q : ℕ) (hq : q ∈ [head] ++ mid ++ (pivot :: rest)) : 0 ≤ terminal q := by
    have inP : q ∈ P := by
      simp only [List.singleton_append, List.mem_append, List.mem_cons, or_assoc] at hq
      rcases hq with rfl | h | rfl | h
      · exact goodHead
      · exact ordinaryMid q h
      · exact goodPivot
      · exact goodRest q h
    obtain ⟨w, _, member⟩ := choices q inP
    exact (EulerScoreLaw.law_entry member).1
  rw [ordered_split shortOrdered middleOrdered, firstEndpoint, lastEndpoint _ (keys pivot goodPivot),
    HeadTailPhysical.tail_route_iff, accepted_split checked level head mid (pivot :: rest) positiveScores]
  change _ ∧ (fits mark cap mid ∧ stopTest mark cap mid pivot) ∧
    (headTest terminal checked level mid head ∧ _) ↔ _
  rw [headTest, readHead head goodHead, readPivot pivot goodPivot]
  tauto

/-- The singleton short axis uses the same two tests on its head key.
The stopping lower cut and the score upper cut fit a single interval. -/
theorem head_with_interval (P : Finset ℕ) {terminal : ℕ → ℤ} {D : ℕ}
    (primes : ∀ p ∈ P, p.Prime) (keys : ∀ p ∈ P, actualKey terminal p < D)
    (choices : ∀ p ∈ P, ∃ w > 0, (terminal p,w) ∈ law p) (checked : Bool) (level : ℕ)
    (mark cap : ℝ) (mid : List ℕ) (ordinaryMid : ∀ q ∈ mid, q ∈ P)
    (middleOrdered : mid.Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p)) :
    ∃ upper ≤ D, ∃ lower ≤ D, ∀ head ∈ P,
      ((([head] ++ mid).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p) ∧
        HeadTailPhysical.Route mark cap (⟨[head],mid,[],rfl⟩ : Pieces ([head]++mid++[])) ∧
        accepted (fun l q => l-charge q) (fun l q => terminal q < l) (level : ℤ) checked ([head]++mid)) ↔
      top (actualKey terminal) mid ≤ actualKey terminal head ∧
        (lower ≤ actualKey terminal head ∧ actualKey terminal head < upper) ∧ fits mark cap mid) := by
  obtain ⟨upper, upperBound, readHead⟩ := head_cut P primes keys choices checked
    (rank terminal charge (!checked) mid) (level : ℤ)
  obtain ⟨lower, lowerBound, readPivot⟩ := stop_cut P primes keys choices mark cap mid
  refine ⟨upper, upperBound, lower, lowerBound, ?_⟩
  intro head goodHead
  have positiveScores (q : ℕ) (hq : q ∈ [head] ++ mid ++ []) : 0 ≤ terminal q := by
    have inP : q ∈ P := by
      simp only [List.append_nil, List.singleton_append, List.mem_cons] at hq
      exact hq.elim (fun e => e ▸ goodHead) (ordinaryMid q)
    obtain ⟨w, _, member⟩ := choices q inP
    exact (EulerScoreLaw.law_entry member).1
  have tests := accepted_split checked level head mid [] positiveScores
  simp only [List.append_nil, tailTest, rank, addRank, ite_true, Nat.zero_le, and_true] at tests
  have sortHead : ([head] ++ mid).Pairwise (fun p q => actualKey terminal q ≤ actualKey terminal p) ↔
      top (actualKey terminal) mid ≤ actualKey terminal head := by
    rw [List.singleton_append, List.pairwise_cons, top_iff middleOrdered]
    simp only [middleOrdered, and_true]
  rw [sortHead, HeadTailPhysical.head_route_iff, tests]
  change _ ∧ (fits mark cap mid ∧ stopTest mark cap mid head) ∧
    headTest terminal checked level mid head ↔ _
  rw [headTest, readHead head goodHead, readPivot head goodHead]
  tauto

#print axioms accepted_split
#print axioms stop_cut
#print axioms tail_with_intervals
#print axioms head_with_interval

end
end OppermannP2.HeadTailLowCuts
