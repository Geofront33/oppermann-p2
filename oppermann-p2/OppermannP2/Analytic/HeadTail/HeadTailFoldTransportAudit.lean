import OppermannP2.Analytic.HeadTail.HeadTailIntervalTransportAudit
import OppermannP2.Analytic.HeadTail.PrefixPacketAudit

/-! A nonidentity Möbius fold copies an ordinary prime onto both axes.
For the head-and-tail ordering it therefore hits one of the tied seams. -/

namespace OppermannP2.HeadTailFoldTransport

open Finset LegendreP2.Comparison
open TentTailCount (reference)
open ScoreSieveCoprime ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSieveWordMasks
open EulerScoreLaw (law)
open private top_eq bot_eq from OppermannP2.Analytic.ScoreSieveWordMasksSeams
open private bit_norm transport_weighted_eq from OppermannP2.Analytic.ScoreSieveWordMasksTransport
open scoped Classical

noncomputable section

def headKey (terminal : ℕ → ℤ) (m : ℕ) : ℕ :=
  bot (actualKey terminal) ((rowWord m).take 1)

def tailKey (terminal : ℕ → ℤ) (m : ℕ) : ℕ :=
  top (actualKey terminal) ((rowWord m).drop 1)

def topKey (n : ℕ) (terminal : ℕ → ℤ) (c : ℕ) : ℕ :=
  top (actualKey terminal) (columnWord n c)

def botKey (n : ℕ) (terminal : ℕ → ℤ) (c : ℕ) : ℕ :=
  bot (actualKey terminal) (columnWord n c)

private theorem le_top {key : ℕ → ℕ} {xs : List ℕ} {q : ℕ}
    (order : xs.Pairwise (fun p q => key q ≤ key p)) (hq : q ∈ xs) : key q ≤ top key xs := by
  rw [top_eq (List.ne_nil_of_mem hq)]
  exact order.rel_head hq

private theorem bot_le {key : ℕ → ℕ} {xs : List ℕ} {q : ℕ}
    (order : xs.Pairwise (fun p q => key q ≤ key p)) (hq : q ∈ xs) : bot key xs ≤ key q := by
  rw [bot_eq (List.ne_nil_of_mem hq)]
  exact order.rel_getLast hq

/-- An actual common prime cannot be obtained from the external mark,
since it is an ordinary factor of the short coordinate. -/
theorem shared_prime {n m c e : ℕ} (nontrivial : 1 < e) (valid : rowOK n m)
    (pos : 0 < c) (hm : e ∣ m) (hc : e ∣ c) :
    ∃ q, q ∈ rowWord m ∧ q ∈ columnWord n c := by
  obtain ⟨q,prime,dvd⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
  have inRow := mem_row_word.mpr (prime.mem_primeFactors (dvd.trans hm) valid.1.ne')
  have inColumn := mem_col_word.mpr ⟨prime.mem_primeFactors (dvd.trans hc) pos.ne',
    row_word_prime valid inRow⟩
  exact ⟨q,inRow,inColumn⟩

/-- Both strict seams exclude any common prime, regardless of the
level, mark, or other local interval tests. -/
theorem no_double_strict {n m c e : ℕ} {terminal : ℕ → ℤ}
    (nontrivial : 1 < e) (valid : rowOK n m) (pos : 0 < c) (hm : e ∣ m) (hc : e ∣ c)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    ¬ (topKey n terminal c < headKey terminal m ∧ tailKey terminal m < botKey n terminal c) := by
  obtain ⟨q,inRow,inColumn⟩ := shared_prime nontrivial valid pos hm hc
  let key := actualKey terminal
  have majorOrder : (rowWord m).Pairwise (fun a b => key b ≤ key a) :=
    key_order_of_prime_order choices (fun _ => row_word_prime valid) (pairwise_sort _ _)
  have minorOrder : (columnWord n c).Pairwise (fun a b => key b ≤ key a) :=
    key_order_of_prime_order choices (fun _ h => (mem_col_word.mp h).2) (pairwise_sort _ _)
  have inParts : q ∈ (rowWord m).take 1 ++ (rowWord m).drop 1 := by
    rwa [List.take_append_drop]
  rintro ⟨strictHead,strictTail⟩
  rcases List.mem_append.mp inParts with front|back
  · exact (not_lt_of_ge ((bot_le (majorOrder.sublist (List.take_sublist ..)) front).trans
      (le_top minorOrder inColumn))) strictHead
  · exact (not_lt_of_ge ((bot_le minorOrder inColumn).trans
      (le_top (majorOrder.sublist (List.drop_sublist ..)) back))) strictTail

/-- When the ordinary row is just the head, a nonidentity fold
likewise eliminates its only strict seam. -/
theorem no_head_strict {n m c e : ℕ} {terminal : ℕ → ℤ}
    (nontrivial : 1 < e) (valid : rowOK n m) (pos : 0 < c) (hm : e ∣ m) (hc : e ∣ c)
    (emptyTail : (rowWord m).drop 1 = [])
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    ¬ topKey n terminal c < headKey terminal m := by
  obtain ⟨q,inRow,inColumn⟩ := shared_prime nontrivial valid pos hm hc
  let key := actualKey terminal
  have majorOrder : (rowWord m).Pairwise (fun a b => key b ≤ key a) :=
    key_order_of_prime_order choices (fun _ => row_word_prime valid) (pairwise_sort _ _)
  have minorOrder : (columnWord n c).Pairwise (fun a b => key b ≤ key a) :=
    key_order_of_prime_order choices (fun _ h => (mem_col_word.mp h).2) (pairwise_sort _ _)
  have inFront : q ∈ (rowWord m).take 1 := by
    have all := List.take_append_drop 1 (rowWord m)
    rw [emptyTail,List.append_nil] at all
    rwa [all]
  exact not_lt_of_ge ((bot_le (majorOrder.sublist (List.take_sublist ..)) inFront).trans
    (le_top minorOrder inColumn))

/-- The clipped coordinates need agree with the physical keys only on
the quotient supports. The entire double interior has zero cost. -/
theorem folded_strict_block {n e : ℕ} {terminal : ℕ → ℤ} {rows cols : Finset ℕ}
    {K : ℕ → ℕ → ℂ} (nontrivial : 1 < e)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (valid : ∀ m ∈ rows, rowOK n m) (pos : ∀ c ∈ cols, 0 < c)
    (x₁ x₂ seam₁ seam₂ lo₁ hi₁ lo₂ hi₂ : ℕ → ℕ)
    (readRow : ∀ a ∈ dividedAxis rows e,
      x₁ a = headKey terminal (e*a) ∧ x₂ a = tailKey terminal (e*a))
    (readCol : ∀ b ∈ dividedAxis cols e,
      seam₁ b = topKey n terminal (e*b) ∧ seam₂ b = botKey n terminal (e*b)) :
    Bounded (dividedAxis rows e) (dividedAxis cols e) (fun i j =>
      bit (max (seam₁ j + 1) (lo₁ j) ≤ x₁ i ∧ x₁ i < hi₁ j) *
        (bit (lo₂ j ≤ x₂ i ∧ x₂ i < min (seam₂ j) (hi₂ j)) * K i j)) 0 := by
  have zero : Bounded (dividedAxis rows e) (dividedAxis cols e) (fun _ _ => 0) 0 := by
    intro u v _ _
    simp
  apply PrefixPacket.bounded_extOn zero
  intro a ha b hb
  have ep : 0 < e := by omega
  have no := no_double_strict (terminal := terminal) nontrivial
    (valid _ ((mem_dividedAxis ep).mp ha)) (pos _ ((mem_dividedAxis ep).mp hb))
    (dvd_mul_right e a) (dvd_mul_right e b) choices
  by_cases first : max (seam₁ b+1) (lo₁ b) ≤ x₁ a ∧ x₁ a < hi₁ b
  · have before : topKey n terminal (e*b) < headKey terminal (e*a) := by
      rw [←(readCol b hb).1, ←(readRow a ha).1]
      exact Nat.lt_of_succ_le ((le_max_left ..).trans first.1)
    have second : ¬ (lo₂ b ≤ x₂ a ∧ x₂ a < min (seam₂ b) (hi₂ b)) := by
      intro last
      apply no
      refine ⟨before, ?_⟩
      rw [←(readRow a ha).2, ←(readCol b hb).2]
      exact last.2.trans_le (min_le_left ..)
    simp only [bit, ite_eq_right second, zero_mul, mul_zero]
  · simp only [bit, ite_eq_right first, zero_mul]

/-- Two key intervals on a nonidentity quotient charge only the two
single-tie interiors and the normalized joint tie. -/
theorem folded_cut_seams {n e D : ℕ} [NeZero D] {terminal : ℕ → ℤ}
    {rows cols : Finset ℕ} {K : ℕ → ℕ → ℂ} {S y : ℝ} (nontrivial : 1 < e)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (valid : ∀ m ∈ rows, rowOK n m) (pos : ∀ c ∈ cols, 0 < c)
    (bound : Bounded (dividedAxis rows e) (dividedAxis cols e) K S)
    (S0 : 0 ≤ S) (pad : Padding D y)
    (x₁ x₂ seam₁ seam₂ lo₁ hi₁ lo₂ hi₂ : ℕ → ℕ)
    (hx₁ : ∀ a, x₁ a < D) (hx₂ : ∀ a, x₂ a < D)
    (hs₁ : ∀ b, seam₁ b+1 < D) (hs₂ : ∀ b, seam₂ b < D)
    (hl₁ : ∀ b, lo₁ b < D) (hh₁ : ∀ b, hi₁ b < D) (hl₂ : ∀ b, lo₂ b < D)
    (readRow : ∀ a ∈ dividedAxis rows e,
      x₁ a = headKey terminal (e*a) ∧ x₂ a = tailKey terminal (e*a))
    (readCol : ∀ b ∈ dividedAxis cols e,
      seam₁ b = topKey n terminal (e*b) ∧ seam₂ b = botKey n terminal (e*b))
    (k₁ k₂ ku n₁ n₂ nu : ℕ → ℕ) (eligible₁ eligible₂ : ℕ → Prop) :
    Bounded (dividedAxis rows e) (dividedAxis cols e) (fun i j =>
      bit (lo₁ j ≤ x₁ i ∧ x₁ i < hi₁ j) *
      bit (lo₂ j ≤ x₂ i ∧ x₂ i < hi₂ j) *
      twoSeamWeight (seam₁ j) (x₁ i) (x₂ i) (seam₂ j)
        (bit (eligible₁ i) * tieWeight (k₁ i) (n₁ j))
        (bit (eligible₂ i) * tieWeight (k₂ i) (n₂ j))
        (bit (eligible₁ i) * bit (eligible₂ i) *
          jointTie (x₁ i) (x₂ i) (k₁ i) (k₂ i) (ku i) (n₁ j) (n₂ j) (nu j)) * K i j)
      ((4 * comparisonCost y + 1) * S) := by
  have interior := folded_strict_block (K := K) nontrivial choices valid pos
    x₁ x₂ seam₁ seam₂ lo₁ hi₁ lo₂ hi₂ readRow readCol
  simpa only [zero_add] using HeadTailIntervalTransport.transport_cut_seams bound S0 pad
    x₁ x₂ seam₁ seam₂ lo₁ hi₁ lo₂ hi₂ hx₁ hx₂ hs₁ hs₂ hl₁ hh₁ hl₂
    k₁ k₂ ku n₁ n₂ nu eligible₁ eligible₂ interior

/-- A head-only nonidentity quotient retains just the normalized tie.
The two interval tests are then entirely on the column. -/
theorem folded_cut_seam {n e D : ℕ} [NeZero D] {terminal : ℕ → ℤ}
    {rows cols : Finset ℕ} {K : ℕ → ℕ → ℂ} {S : ℝ} (nontrivial : 1 < e)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (valid : ∀ m ∈ rows, rowOK n m) (pos : ∀ c ∈ cols, 0 < c)
    (headOnly : ∀ m ∈ rows, (rowWord m).drop 1 = [])
    (bound : Bounded (dividedAxis rows e) (dividedAxis cols e) K S)
    (x seam lo hi : ℕ → ℕ) (hx : ∀ a, x a < D) (hs : ∀ b, seam b < D)
    (readRow : ∀ a ∈ dividedAxis rows e, x a = headKey terminal (e*a))
    (readCol : ∀ b ∈ dividedAxis cols e, seam b = topKey n terminal (e*b))
    (k w : ℕ → ℕ) (eligible : ℕ → Prop) :
    Bounded (dividedAxis rows e) (dividedAxis cols e) (fun i j =>
      bit (lo j ≤ x i ∧ x i < hi j) *
      seamWeight (seam j) (x i) (bit (eligible i) * tieWeight (k i) (w j)) * K i j) S := by
  let ok (b : ℕ) := lo b ≤ seam b ∧ seam b < hi b
  have tied := transport_weighted_eq bound x seam hx hs k w
  have column := transport_local tied (fun a => bit (eligible a)) (fun b => bit (ok b))
    (fun _ => bit_norm _) (fun _ => bit_norm _)
  apply PrefixPacket.bounded_extOn column
  intro a ha b hb
  have ep : 0 < e := by omega
  have no : ¬ seam b < x a := by
    rw [readCol b hb, readRow a ha]
    exact no_head_strict nontrivial (valid _ ((mem_dividedAxis ep).mp ha))
      (pos _ ((mem_dividedAxis ep).mp hb)) (dvd_mul_right e a) (dvd_mul_right e b)
      (headOnly _ ((mem_dividedAxis ep).mp ha)) choices
  by_cases eq : x a = seam b
  · by_cases pass : eligible a <;> simp [ok,eq,seamWeight,bit,pass]
  · simp [ok,eq,Ne.symm eq,no,seamWeight,bit]

#print axioms folded_cut_seams
#print axioms folded_cut_seam

#print axioms shared_prime
#print axioms no_double_strict
#print axioms no_head_strict
#print axioms folded_strict_block

end
end OppermannP2.HeadTailFoldTransport
