import OppermannP2.HalfGreavesReduced
import OppermannP2.HalfGreavesPilotWords

/-! The numeric packet transition and its readout depend only on the
row parameters and the four archived hard states. No physical table needs
a separate proof for each numeric row. -/

namespace OppermannP2.HalfGreaves.Reduced

open LegendreP2
open LegendreP2.FiniteSieve
open LegendreP2.Greaves (slice strideTable)
open LegendreP2.Greaves.First (stages)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Simd (Agrees words)
open Packed (Pair)
open Pilot (address stored)
open private crop_agrees packed_fold hard_read_generic crop_read_generic address_eq
  from OppermannP2.HalfGreavesPilotWords

noncomputable section

noncomputable def source (r : Row) (j : ℕ) : Pair :=
  let hard := Recurrence.archivedSlice r.lo r.bits
  ⟨SimdWords.drop hard.a (stored (start r j)), SimdWords.drop hard.b (stored (start r j))⟩

noncomputable def packedRun (r : Row) (j : ℕ) : Option Pair :=
  stages (top r/4-stored (start r j)) (blocks r j (used r j)) (source r j)

noncomputable def quotePrice (r : Row) (j k : ℕ) (out : Pair) : ℕ :=
  let a := SimdWords.digit (Recurrence.archivedSlice r.lo r.bits).a (stored (k+1))
  let b := SimdWords.digit out.a (stored (k+1)-stored (start r j))
  priceAt r k j a b

noncomputable def cost (r : Row) (packets : ℕ → Pair) (k : ℕ) : ℕ :=
  let j := (k-Z r)/256
  quotePrice r j k (packets j)

private theorem softened_order_low (r : Row) (v : ValidLow r) (j i : ℕ) :
    0 < (softened r j i).score ∧ 4 ∣ (softened r j i).score := by
  have h := v.bitsMin
  change 0 < edgeAt r (i+1) ∧ 4 ∣ edgeAt r (i+1)
  unfold edgeAt Z
  omega

private theorem word_hard_low {r : Row} (v : ValidLow r) :
    Agrees words (top r/4) (strideTable 4 (Recurrence.hardTable r.lo (hardCount r)))
      (Recurrence.archivedSlice r.lo r.bits) := by
  have h := v.loMin
  have trace := Recurrence.hard_packed_agrees (by omega : 1≤r.lo) v.loMax v.aligned v.bitsMin v.bitsMax
  rw [Recurrence.compressedHard_eq] at trace
  exact trace

theorem packet_agrees_low {r : Row} (v : ValidLow r) {j : ℕ} (hℓ : stored (start r j) ≤ top r/4)
    {out : Pair} (trace : packedRun r j = some out) :
    Agrees words (top r/4-stored (start r j))
      (slice (strideTable 4 (dense r j (used r j))) (stored (start r j))) out := by
  have fst := crop_agrees hℓ (word_hard_low v)
  apply packed_fold hℓ (blocks r j (used r j)) _ fst trace
  intro b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  exact softened_order_low r v j i

attribute [local irreducible] Recurrence.hardTable dense Recurrence.archivedSlice

private theorem hard_read_low {r : Row} (v : ValidLow r) (k : ℕ) (old : stored (k+1) ≤ top r/4) :
    (Recurrence.hardTable r.lo (hardCount r)).pos (address k) =
      (SimdWords.digit (Recurrence.archivedSlice r.lo r.bits).a (stored (k+1)) : ℤ) :=
  (congrArg (Recurrence.hardTable r.lo (hardCount r)).pos (address_eq k).symm).trans
    (hard_read_generic (word_hard_low v) old)

private theorem soft_read_low {r : Row} (v : ValidLow r) {j k : ℕ}
    (left : stored (start r j) ≤ stored (k+1)) (old : stored (k+1) ≤ top r/4)
    {out : Pair} (pass : packedRun r j = some out) :
    (dense r j (used r j)).pos (address k) =
      (SimdWords.digit out.a (stored (k+1)-stored (start r j)) : ℤ) :=
  (congrArg (dense r j (used r j)).pos (address_eq k).symm).trans
    (@crop_read_generic (dense r j (used r j)) out (top r/4) (stored (start r j)) (stored (k+1))
      (packet_agrees_low v (left.trans old) pass) left (Nat.sub_le_sub_right old _))

private theorem quote_price_def (r : Row) (k j : ℕ) (out : Pair) :
    quotePrice r j k out =
      priceAt r k j (SimdWords.digit (Recurrence.archivedSlice r.lo r.bits).a (stored (k+1)) : ℤ)
        (SimdWords.digit out.a (stored (k+1)-stored (start r j)) : ℤ) := rfl

/-- A packed transition reconstructs the physical fee word using the actual
ceiling address of every marked prime in the cell. -/
theorem quote_eq_low {r : Row} (v : ValidLow r) {k : ℕ} (hk : Z r ≤ k) (hy : k < Y r)
    {out : Pair} (pass : packedRun r ((k-Z r)/256) = some out) :
    price r k = quotePrice r ((k-Z r)/256) k out := by
  let j := (k-Z r)/256
  have ha := stored_bound_low v hy
  have old : stored (k+1) ≤ top r/4 := by rw [← address_eq] at ha; omega
  have hℓ : start r j ≤ k := (packet_edges hk).1
  have left : stored (start r j) ≤ stored (k+1) := by unfold stored; omega
  exact (price_at_def r k).trans
    ((congrArg₂ (priceAt r k j) (hard_read_low v k old) (soft_read_low v left old pass)).trans
      (quote_price_def r k j out).symm)

theorem cost_eq_low {r : Row} (v : ValidLow r) {packets : ℕ → Pair}
    (trace : ∀ j < packetCount r, packedRun r j = some (packets j))
    {k : ℕ} (hk : Z r ≤ k) (hy : k < Y r) : price r k = cost r packets k :=
  quote_eq_low v hk hy (trace _ (packet_index hk hy))

/-- The only row-specific inputs left after the generic transfer are the
packed transition words and the positive integer margin. -/
theorem witness_low_with_prefix {r : Row} (v : ValidLow r) (prefixError : MarkPrefixBound)
    {n : ℕ} (row : InFiniteScore r.lo r.hi n) (packets : ℕ → Pair)
    (trace : ∀ j < packetCount r, packedRun r j = some (packets j))
    (margin : (0:ℤ) < ((baseWord r.lo r.bits*(Y r-256)/Y r:ℕ):ℤ) -
      replayMarkSum (Z r) (Y r) (cost r packets) - squareWords r.lo r.hi r.bits Grid.Q) :
    HoldsAt n := by
  have b0 := v.bitsMin
  have b1 := v.bitsMax
  apply row_of_cells_of_score_with_prefix prefixError (bits:=r.bits) (by have := v.loMin; omega) v.hiMax (by omega) (by omega) row (cost r packets)
  · intro a _ k kl ku p hp
    exact (prices_low v row (n_large_of_score (by have := v.loMin; omega) row) a k kl ku p hp).trans_eq
      (congrArg (fun x : ℕ => (x:ℝ)) (cost_eq_low v trace kl ku))
  · exact margin

theorem witness_low {r : Row} (v : ValidLow r) (theta : Theta4) (root : ThetaRoot)
    {n : ℕ} (row : InFiniteScore r.lo r.hi n) (packets : ℕ → Pair)
    (trace : ∀ j < packetCount r, packedRun r j = some (packets j))
    (margin : (0:ℤ) < ((baseWord r.lo r.bits*(Y r-256)/Y r:ℕ):ℤ) -
      replayMarkSum (Z r) (Y r) (cost r packets) - squareWords r.lo r.hi r.bits Grid.Q) :
    HoldsAt n :=
  witness_low_with_prefix v (mark_prefix_error theta root) row packets trace margin

private theorem word_hard {r : Row} (v : Valid r) :
    Agrees words (top r/4) (strideTable 4 (Recurrence.hardTable r.lo (hardCount r)))
      (Recurrence.archivedSlice r.lo r.bits) :=
  word_hard_low v.toLow

theorem packet_agrees {r : Row} (v : Valid r) {j : ℕ} (hℓ : stored (start r j) ≤ top r/4)
    {out : Pair} (trace : packedRun r j = some out) :
    Agrees words (top r/4-stored (start r j))
      (slice (strideTable 4 (dense r j (used r j))) (stored (start r j))) out :=
  packet_agrees_low v.toLow hℓ trace

private theorem hard_read {r : Row} (v : Valid r) (k : ℕ) (old : stored (k+1) ≤ top r/4) :
    (Recurrence.hardTable r.lo (hardCount r)).pos (address k) =
      (SimdWords.digit (Recurrence.archivedSlice r.lo r.bits).a (stored (k+1)) : ℤ) :=
  hard_read_low v.toLow k old

theorem quote_eq {r : Row} (v : Valid r) {k : ℕ} (hk : Z r ≤ k) (hy : k < Y r)
    {out : Pair} (pass : packedRun r ((k-Z r)/256) = some out) :
    price r k = quotePrice r ((k-Z r)/256) k out :=
  quote_eq_low v.toLow hk hy pass

theorem cost_eq {r : Row} (v : Valid r) {packets : ℕ → Pair}
    (trace : ∀ j < packetCount r, packedRun r j = some (packets j))
    {k : ℕ} (hk : Z r ≤ k) (hy : k < Y r) : price r k = cost r packets k :=
  cost_eq_low v.toLow trace hk hy

theorem witness {r : Row} (v : Valid r) (theta : Theta4) (root : ThetaRoot)
    {n : ℕ} (row : InFiniteScore r.lo r.hi n) (packets : ℕ → Pair)
    (trace : ∀ j < packetCount r, packedRun r j = some (packets j))
    (margin : (0:ℤ) < ((baseWord r.lo r.bits*(Y r-256)/Y r:ℕ):ℤ) -
      replayMarkSum (Z r) (Y r) (cost r packets) - squareWords r.lo r.hi r.bits Grid.Q) :
    HoldsAt n :=
  witness_low v.toLow theta root row packets trace margin

end

end OppermannP2.HalfGreaves.Reduced
