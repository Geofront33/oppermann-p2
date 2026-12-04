import OppermannP2.HalfGreavesFullExact
import OppermannP2.HalfGreavesMaster

/-! The numeric packet transition and its readout depend only on the
row parameters and the four archived hard states. No physical table needs
a separate proof for each numeric row. -/

namespace OppermannP2.HalfGreaves.FullExact

open LegendreP2
open LegendreP2.FiniteSieve
open LegendreP2.Greaves (slice strideTable)
open LegendreP2.Greaves.First (stages)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Simd (Agrees words)
open Packed (Pair)
open Pilot (address stored)
open Reduced (Y top Z z hardCount)
open private crop_agrees packed_fold hard_read_generic crop_read_generic address_eq
  from OppermannP2.HalfGreavesPilotWords
open private n_large from OppermannP2.HalfGreavesRow
open private word_hard hard_read from OppermannP2.HalfGreavesReducedWords
open private hard_valid from OppermannP2.HalfGreavesFullExact

noncomputable section

noncomputable def source (r : Row) (j : ℕ) : Pair :=
  let hard := Recurrence.archivedSlice r.lo r.bits
  ⟨SimdWords.drop hard.a (stored (start r j)), SimdWords.drop hard.b (stored (start r j))⟩

noncomputable def packedRun (r : Row) (j : ℕ) : Option Pair :=
  stages (top r/4-stored (start r j)) (blocks r j (used r j)) (source r j)

theorem packedRun_master {r : Row} (v : Valid r) (j : ℕ) :
    packedRun r j = Master.replayPrefix r.bits 32 (r.hi-r.lo) 32
      (Master.lane r.lo (start r j)) (used r j) := by
  have lo := v.loMin
  have hs : 4 ∣ start r j := by unfold start Z; omega
  exact Master.packed_alignment (by omega) v.loMax v.hiMin v.aligned hs 32 32 (used r j)

noncomputable def quotePrice (r : Row) (j k : ℕ) (out : Pair) : ℕ :=
  let a := SimdWords.digit (Recurrence.archivedSlice r.lo r.bits).a (stored (k+1))
  let b := SimdWords.digit out.a (stored (k+1)-stored (start r j))
  priceAt r k j a b

noncomputable def cost (r : Row) (packets : ℕ → Pair) (k : ℕ) : ℕ :=
  let j := (k-Z r)/32
  quotePrice r j k (packets j)

private theorem softened_order (r : Row) (v : Valid r) (j i : ℕ) :
    0 < (softened r j i).score ∧ 4 ∣ (softened r j i).score := by
  have h := v.bitsMin
  change 0 < edgeAt r (i+1) ∧ 4 ∣ edgeAt r (i+1)
  unfold edgeAt Z
  omega

theorem packet_agrees {r : Row} (v : Valid r) {j : ℕ} (hℓ : stored (start r j) ≤ top r/4)
    {out : Pair} (trace : packedRun r j = some out) :
    Agrees words (top r/4-stored (start r j))
      (slice (strideTable 4 (dense r j (used r j))) (stored (start r j))) out := by
  have word := word_hard (hard_valid v)
  change Agrees words (top r/4) (strideTable 4 (Recurrence.hardTable r.lo (hardCount r)))
    (Recurrence.archivedSlice r.lo r.bits) at word
  have fst := crop_agrees hℓ word
  apply packed_fold hℓ (blocks r j (used r j)) _ fst trace
  intro b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  exact softened_order r v j i

attribute [local irreducible] Recurrence.hardTable dense Recurrence.archivedSlice

private theorem soft_read {r : Row} (v : Valid r) {j k : ℕ}
    (left : stored (start r j) ≤ stored (k+1)) (old : stored (k+1) ≤ top r/4)
    {out : Pair} (pass : packedRun r j = some out) :
    (dense r j (used r j)).pos (address k) =
      (SimdWords.digit out.a (stored (k+1)-stored (start r j)) : ℤ) :=
  (congrArg (dense r j (used r j)).pos (address_eq k).symm).trans
    (@crop_read_generic (dense r j (used r j)) out (top r/4) (stored (start r j)) (stored (k+1))
      (packet_agrees v (left.trans old) pass) left (Nat.sub_le_sub_right old _))

private theorem quote_price_def (r : Row) (k j : ℕ) (out : Pair) :
    quotePrice r j k out =
      priceAt r k j (SimdWords.digit (Recurrence.archivedSlice r.lo r.bits).a (stored (k+1)) : ℤ)
        (SimdWords.digit out.a (stored (k+1)-stored (start r j)) : ℤ) := rfl

/-- A packed transition reconstructs the physical fee word using the actual
ceiling address of every marked prime in the cell. -/
theorem quote_eq {r : Row} (v : Valid r) {k : ℕ} (hk : Z r ≤ k) (hy : k < Y r)
    {out : Pair} (pass : packedRun r ((k-Z r)/32) = some out) :
    price r k = quotePrice r ((k-Z r)/32) k out := by
  let j := (k-Z r)/32
  have ha := stored_bound v hy
  have old : stored (k+1) ≤ top r/4 := by rw [← address_eq] at ha; omega
  have hℓ : start r j ≤ k := (packet_edges hk).1
  have left : stored (start r j) ≤ stored (k+1) := by unfold stored; omega
  exact (price_at_def r k).trans
    ((congrArg₂ (priceAt r k j) (hard_read (hard_valid v) k old) (soft_read v left old pass)).trans
      (quote_price_def r k j out).symm)

theorem cost_eq {r : Row} (v : Valid r) {packets : ℕ → Pair}
    (trace : ∀ j < packetCount r, packedRun r j = some (packets j))
    {k : ℕ} (hk : Z r ≤ k) (hy : k < Y r) : price r k = cost r packets k :=
  quote_eq v hk hy (trace _ (packet_index hk hy))

/-- The only row-specific inputs left after the generic transfer are the
packed transition words and the positive integer margin. -/
theorem witness {r : Row} (v : Valid r) (theta : Theta4) (root : ThetaRoot)
    {n : ℕ} (row : InFiniteScore r.lo r.hi n) (packets : ℕ → Pair)
    (trace : ∀ j < packetCount r, packedRun r j = some (packets j))
    (margin : (0:ℤ) < ((baseWord r.lo r.bits*(Y r-256)/Y r:ℕ):ℤ) -
      replayMarkSum (Z r) (Y r) (cost r packets) - squareWords r.lo r.hi r.bits Grid.Q) :
    HoldsAt n := by
  have b0 := v.bitsMin
  have b1 := v.bitsMax
  apply row_of_cells theta root (bits:=r.bits) v.loMin v.hiMax (by omega) (by omega) row (cost r packets)
  · intro a _ k kl ku p hp
    exact (prices v row (n_large v.loMin row) a k kl ku p hp).trans_eq
      (congrArg (fun x : ℕ => (x:ℝ)) (cost_eq v trace kl ku))
  · exact margin

/-- Packets in the first 36 rows are keyed by bit cutoff, master lane and
prefix length. A saved state can serve multiple rows with the same key. -/
def familyPackets (states : ℕ → ℕ → ℕ → Pair) (i : Fin 36) (j : ℕ) : Pair :=
  let r := firstFamilyRow i
  states r.bits (Master.lane r.lo (start r j)) (used r j)

def FamilyTrace (states : ℕ → ℕ → ℕ → Pair) : Prop :=
  ∀ (i : Fin 36) (j : ℕ), let r := firstFamilyRow i
    j < packetCount r →
      Master.replayPrefix r.bits 32 128 32 (Master.lane r.lo (start r j)) (used r j) =
        some (familyPackets states i j)

def FamilyMargin (states : ℕ → ℕ → ℕ → Pair) : Prop :=
  ∀ i : Fin 36, let r := firstFamilyRow i
    (0:ℤ) < ((baseWord r.lo r.bits*(Y r-256)/Y r:ℕ):ℤ) -
      replayMarkSum (Z r) (Y r) (cost r (familyPackets states i)) - squareWords r.lo r.hi r.bits Grid.Q

theorem family_witness (theta : Theta4) (root : ThetaRoot) {states : ℕ → ℕ → ℕ → Pair}
    (trace : FamilyTrace states) (margin : FamilyMargin states) (i : Fin 36) {n : ℕ}
    (row : InFiniteScore (firstFamilyRow i).lo (firstFamilyRow i).hi n) : HoldsAt n := by
  apply witness (firstFamily_valid i) theta root row (familyPackets states i) _ (margin i)
  intro j hj
  have span : (firstFamilyRow i).hi-(firstFamilyRow i).lo = 128 := by simp [firstFamilyRow]
  rw [packedRun_master (firstFamily_valid i), span]
  exact trace i j hj

/-- The first 36 score cells cover the corresponding integer band. -/
theorem first_36_of_rows {n : ℕ}
    (each : ∀ i : Fin 36, InFiniteScore (firstFamilyRow i).lo (firstFamilyRow i).hi n → HoldsAt n)
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^91-1) : HoldsAt n := by
  have nz : n+1 ≠ 0 := by omega
  have h0 : 55 ≤ (n+1).log2 := (Nat.le_log2 nz).mpr (by omega)
  let k := min 35 ((n+1).log2-55)
  let i : Fin 36 := ⟨k, (min_le_left _ _).trans_lt (by decide)⟩
  have low : 2^(55+k) ≤ n+1 := (Nat.le_log2 nz).mp (by
    have le := min_le_right 35 ((n+1).log2-55)
    omega)
  have high : n+1 ≤ 2^(55+k+1) := by
    by_cases h : (n+1).log2 ≥ 90
    · have eq : k = 35 := min_eq_left (by omega)
      rw [eq]
      change n+1 ≤ 2^91
      omega
    · have eq : k = (n+1).log2-55 := min_eq_right (by omega)
      exact ((Nat.log2_lt nz).mp (by omega : (n+1).log2 < 55+k+1)).le
  have score := finite_score_in_power_range low high
  refine each i ?_
  change InFiniteScore (7040+128*k) (7040+128*k+128) n
  convert score using 1 <;> omega

/-- Both half-intervals along the 36-row band, from its shared exact traces. -/
theorem first_36_of_trace (theta : Theta4) (root : ThetaRoot) {states : ℕ → ℕ → ℕ → Pair}
    (trace : FamilyTrace states) (margin : FamilyMargin states) {n : ℕ}
    (lower : 2^55-1 ≤ n) (upper : n ≤ 2^91-1) : HoldsAt n :=
  first_36_of_rows (fun i row => family_witness theta root trace margin i row) lower upper

end

end OppermannP2.HalfGreaves.FullExact
