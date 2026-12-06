import OppermannP2.Analytic.HeadTail.HeadTailFoldTransportAudit

/-! The eligible seam keys force every nontrivial fold into the same
210 wheel used by the original prefix rectangles. -/
namespace OppermannP2.HeadTailFoldWheel

open Finset ScoreSieveCoprime ScoreSievePhysicalAxes ScoreSievePhysicalPackets
open ScoreSieveWordMasks HeadTailFoldTransport
open EulerScoreLaw (charge law)
open TentTailCount (reference)
open private le_top bot_le from OppermannP2.Analytic.HeadTail.HeadTailFoldTransportAudit

noncomputable section

def headOrderWeight (n : ℕ) (terminal : ℕ → ℤ) (m c : ℕ) : ℂ :=
  let u := headKey terminal m
  let q := topKey n terminal c
  seamWeight q u (guardedTie terminal (rowWord m) (columnWord n c) u q)

def tailOrderWeight (n : ℕ) (terminal : ℕ → ℤ) (m c : ℕ) : ℂ :=
  let u := headKey terminal m
  let v := tailKey terminal m
  let q := topKey n terminal c
  let w := botKey n terminal c
  let r := rowWord m
  let t := columnWord n c
  twoSeamWeight q u v w
    (guardedTie terminal r t u q) (guardedTie terminal r t v w)
    (guardedJoint terminal r t u v q w)

private theorem head_order {n m c : ℕ} {terminal : ℕ → ℤ}
    (nz : headOrderWeight n terminal m c ≠ 0) : topKey n terminal c ≤ headKey terminal m := by
  by_contra no
  exact nz (by rw [headOrderWeight, seamWeight_eq, ite_eq_right no])

private theorem tail_order {n m c : ℕ} {terminal : ℕ → ℤ}
    (nz : tailOrderWeight n terminal m c ≠ 0) :
    topKey n terminal c ≤ headKey terminal m ∧ tailKey terminal m ≤ botKey n terminal c := by
  by_contra no
  exact nz (by rw [tailOrderWeight, twoSeamWeight_eq, ite_eq_right no])

private theorem common_prime_words {n m c p : ℕ} (valid : rowOK n m) (pos : 0 < c)
    (prime : p.Prime) (hm : p ∣ m) (hc : p ∣ c) :
    p ∈ rowWord m ∧ p ∈ columnWord n c := by
  have inRow := mem_row_word.mpr (prime.mem_primeFactors hm valid.1.ne')
  exact ⟨inRow, mem_col_word.mpr ⟨prime.mem_primeFactors hc pos.ne',row_word_prime valid inRow⟩⟩

private theorem shared_head {n m c p : ℕ} {terminal : ℕ → ℤ} (valid : rowOK n m)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (front : p ∈ (rowWord m).take 1) (middle : p ∈ columnWord n c)
    (weak : topKey n terminal c ≤ headKey terminal m) :
    actualKey terminal p = headKey terminal m ∧ topKey n terminal c = headKey terminal m := by
  let key := actualKey terminal
  have shortOrder : (rowWord m).Pairwise (fun a b => key b ≤ key a) :=
    key_order_of_prime_order choices (fun _ => row_word_prime valid) (pairwise_sort _ _)
  have longOrder : (columnWord n c).Pairwise (fun a b => key b ≤ key a) :=
    key_order_of_prime_order choices (fun _ h => (mem_col_word.mp h).2) (pairwise_sort _ _)
  have low : headKey terminal m ≤ key p := bot_le (shortOrder.sublist (List.take_sublist ..)) front
  have high : key p ≤ topKey n terminal c := le_top longOrder middle
  exact ⟨(high.trans weak).antisymm low, weak.antisymm (low.trans high)⟩

private theorem shared_tail {n m c p : ℕ} {terminal : ℕ → ℤ} (valid : rowOK n m)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (back : p ∈ (rowWord m).drop 1) (middle : p ∈ columnWord n c)
    (weak : tailKey terminal m ≤ botKey n terminal c) :
    actualKey terminal p = tailKey terminal m ∧ tailKey terminal m = botKey n terminal c := by
  let key := actualKey terminal
  have shortOrder : (rowWord m).Pairwise (fun a b => key b ≤ key a) :=
    key_order_of_prime_order choices (fun _ => row_word_prime valid) (pairwise_sort _ _)
  have longOrder : (columnWord n c).Pairwise (fun a b => key b ≤ key a) :=
    key_order_of_prime_order choices (fun _ h => (mem_col_word.mp h).2) (pairwise_sort _ _)
  have low : botKey n terminal c ≤ key p := bot_le longOrder middle
  have high : key p ≤ tailKey terminal m := le_top (shortOrder.sublist (List.drop_sublist ..)) back
  exact ⟨high.antisymm (weak.trans low),weak.antisymm (low.trans high)⟩

private theorem head_eligible {n m c : ℕ} {terminal : ℕ → ℤ}
    (nz : headOrderWeight n terminal m c ≠ 0)
    (tie : topKey n terminal c = headKey terminal m) : CodeEligible terminal (headKey terminal m) := by
  by_contra bad
  exact nz (by simp only [headOrderWeight,seamWeight,tie,lt_irrefl,guardedTie,bit,bad,
    ite_false,ite_true,zero_mul,one_mul,zero_add])

private theorem tail_head_eligible {n m c : ℕ} {terminal : ℕ → ℤ}
    (nz : tailOrderWeight n terminal m c ≠ 0)
    (tie : topKey n terminal c = headKey terminal m) : CodeEligible terminal (headKey terminal m) := by
  have ordered := tail_order nz
  by_contra bad
  apply nz
  rw [tailOrderWeight, twoSeamWeight_eq, ite_eq_left ordered, ite_eq_left tie]
  by_cases other : tailKey terminal m = botKey n terminal c
  · simp only [ite_eq_left other,guardedJoint,bit,ite_eq_right bad,zero_mul]
  · simp only [ite_eq_right other,guardedTie,bit,ite_eq_right bad,zero_mul]

private theorem tail_back_eligible {n m c : ℕ} {terminal : ℕ → ℤ}
    (nz : tailOrderWeight n terminal m c ≠ 0)
    (tie : tailKey terminal m = botKey n terminal c) : CodeEligible terminal (tailKey terminal m) := by
  have ordered := tail_order nz
  by_contra bad
  apply nz
  rw [tailOrderWeight, twoSeamWeight_eq, ite_eq_left ordered]
  by_cases other : topKey n terminal c = headKey terminal m
  · simp only [ite_eq_left other,ite_eq_left tie,guardedJoint,bit,ite_eq_right bad,mul_zero,zero_mul]
  · simp only [ite_eq_right other,ite_eq_left tie,guardedTie,bit,ite_eq_right bad,zero_mul]

/-- Every prime in a folded tail term is in a splittable seam key. -/
theorem tail_common_keys {n m c : ℕ} {terminal : ℕ → ℤ}
    (valid : rowOK n m) (pos : 0 < c)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (nz : tailOrderWeight n terminal m c ≠ 0) : CommonKeys terminal m c := by
  intro p prime hm hc
  obtain ⟨inRow,inCol⟩ := common_prime_words valid pos prime hm hc
  have ordinary := row_word_prime valid inRow
  have large := (mem_ordinarySet.mp ordinary).2.1
  refine ⟨large,(code_eligible_iff prime large (choices p ordinary)).mp ?_⟩
  have inParts : p ∈ (rowWord m).take 1 ++ (rowWord m).drop 1 := by
    rwa [List.take_append_drop]
  rcases List.mem_append.mp inParts with front|back
  · obtain ⟨key,tie⟩ := shared_head valid choices front inCol (tail_order nz).1
    rw [key]
    exact tail_head_eligible nz tie
  · obtain ⟨key,tie⟩ := shared_tail valid choices back inCol (tail_order nz).2
    rw [key]
    exact tail_back_eligible nz tie

/-- In the head-only term all common primes use the first seam key. -/
theorem head_common_keys {n m c : ℕ} {terminal : ℕ → ℤ}
    (valid : rowOK n m) (pos : 0 < c) (emptyTail : (rowWord m).drop 1 = [])
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (nz : headOrderWeight n terminal m c ≠ 0) : CommonKeys terminal m c := by
  intro p prime hm hc
  obtain ⟨inRow,inCol⟩ := common_prime_words valid pos prime hm hc
  have ordinary := row_word_prime valid inRow
  have large := (mem_ordinarySet.mp ordinary).2.1
  have inFront : p ∈ (rowWord m).take 1 := by
    have all := List.take_append_drop 1 (rowWord m)
    rw [emptyTail,List.append_nil] at all
    rwa [all]
  obtain ⟨key,tie⟩ := shared_head valid choices inFront inCol (head_order nz)
  refine ⟨large,(code_eligible_iff prime large (choices p ordinary)).mp ?_⟩
  rw [key]
  exact head_eligible nz tie

theorem empty_column_common_keys {n m c : ℕ} {terminal : ℕ → ℤ}
    (valid : rowOK n m) (pos : 0 < c) (empty : columnWord n c = []) :
    CommonKeys terminal m c := by
  intro p prime hm hc
  have inCol := (common_prime_words valid pos prime hm hc).2
  rw [empty] at inCol
  simp at inCol

/-- Pointwise wheel eligibility is sufficient for the complete finite
expansion; all other column guards and rank tests can stay in the payoff. -/
theorem tail_sum_folded {n : ℕ} {terminal : ℕ → ℤ} (rows cols : Finset ℕ) (bound : ℕ)
    (valid : ∀ m ∈ rows, rowOK n m) (upper : ∀ m ∈ rows,m ≤ bound)
    (pos : ∀ c ∈ cols, 0 < c)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (f : ℕ → ℕ → ℝ)
    (nonzero : ∀ m ∈ rows, ∀ c ∈ cols, f m c ≠ 0 → tailOrderWeight n terminal m c ≠ 0) :
    (∑ m ∈ rows, ∑ c ∈ cols, if m.Coprime c then f m c else 0) =
      ∑ e ∈ (range (bound+1)).filter eligible, (ArithmeticFunction.moebius e:ℝ) *
        ∑ a ∈ dividedAxis rows e, ∑ b ∈ dividedAxis cols e, f (e*a) (e*b) :=
  sum_folded rows cols bound (fun m hm => ⟨(valid m hm).1, upper m hm⟩) f
    (fun m hm c hc nz => tail_common_keys (valid m hm) (pos c hc) choices (nonzero m hm c hc nz))

/-- The head-only payoff uses the same finite wheel as the tail payoff. -/
theorem head_sum_folded {n : ℕ} {terminal : ℕ → ℤ} (rows cols : Finset ℕ) (bound : ℕ)
    (valid : ∀ m ∈ rows, rowOK n m) (upper : ∀ m ∈ rows,m ≤ bound)
    (headOnly : ∀ m ∈ rows,(rowWord m).drop 1 = []) (pos : ∀ c ∈ cols, 0 < c)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (f : ℕ → ℕ → ℝ)
    (nonzero : ∀ m ∈ rows, ∀ c ∈ cols, f m c ≠ 0 → headOrderWeight n terminal m c ≠ 0) :
    (∑ m ∈ rows, ∑ c ∈ cols, if m.Coprime c then f m c else 0) =
      ∑ e ∈ (range (bound+1)).filter eligible, (ArithmeticFunction.moebius e:ℝ) *
        ∑ a ∈ dividedAxis rows e, ∑ b ∈ dividedAxis cols e, f (e*a) (e*b) :=
  sum_folded rows cols bound (fun m hm => ⟨(valid m hm).1, upper m hm⟩) f
    (fun m hm c hc nz =>
      head_common_keys (valid m hm) (pos c hc) (headOnly m hm) choices (nonzero m hm c hc nz))

#print axioms head_sum_folded

#print axioms tail_common_keys
#print axioms head_common_keys
#print axioms empty_column_common_keys
#print axioms tail_sum_folded

end
end OppermannP2.HeadTailFoldWheel
