import OppermannP2.Analytic.AdaptivePairErrorPlain
import OppermannP2.Analytic.AdaptivePairErrorPenalty

namespace OppermannP2.AdaptivePairError

open AdaptivePairOrders (width orders mask masksCorrect)
open HalfTable.Packed (Rows read)
open HalfTable (quarterPrefix)
open LegendreP2.BlockSieve (V)

abbrev cut (p : ℕ) : ℕ := 4*(p+1)

/-- Read the packed harmonic row at a dyadic boundary. -/
noncomputable def table (penalty16 : Bool) (p : ℕ) : Rows :=
  (if penalty16 then
    #[AdaptivePairErrorPenalty.row192, AdaptivePairErrorPenalty.row196, AdaptivePairErrorPenalty.row200, AdaptivePairErrorPenalty.row204, AdaptivePairErrorPenalty.row208, AdaptivePairErrorPenalty.row212, AdaptivePairErrorPenalty.row216, AdaptivePairErrorPenalty.row220, AdaptivePairErrorPenalty.row224, AdaptivePairErrorPenalty.row228, AdaptivePairErrorPenalty.row232, AdaptivePairErrorPenalty.row236, AdaptivePairErrorPenalty.row240, AdaptivePairErrorPenalty.row244, AdaptivePairErrorPenalty.row248]
  else
    #[AdaptivePairErrorPlain.row192, AdaptivePairErrorPlain.row196, AdaptivePairErrorPlain.row200, AdaptivePairErrorPlain.row204, AdaptivePairErrorPlain.row208, AdaptivePairErrorPlain.row212, AdaptivePairErrorPlain.row216, AdaptivePairErrorPlain.row220, AdaptivePairErrorPlain.row224, AdaptivePairErrorPlain.row228, AdaptivePairErrorPlain.row232, AdaptivePairErrorPlain.row236, AdaptivePairErrorPlain.row240, AdaptivePairErrorPlain.row244, AdaptivePairErrorPlain.row248])[p-47]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000000 in
private theorem replay_at (penalty16 : Bool) {p : ℕ} (lo : 47 ≤ p) (hi : p ≤ 61) :
    AdaptivePackedAdvance.error width (mask penalty16) 0 (cut p) (0,0) =
      some (table penalty16 p) := by
  cases penalty16 with
  | false =>
    interval_cases p
    · exact AdaptivePairErrorPlain.through192
    · exact AdaptivePairErrorPlain.through196
    · exact AdaptivePairErrorPlain.through200
    · exact AdaptivePairErrorPlain.through204
    · exact AdaptivePairErrorPlain.through208
    · exact AdaptivePairErrorPlain.through212
    · exact AdaptivePairErrorPlain.through216
    · exact AdaptivePairErrorPlain.through220
    · exact AdaptivePairErrorPlain.through224
    · exact AdaptivePairErrorPlain.through228
    · exact AdaptivePairErrorPlain.through232
    · exact AdaptivePairErrorPlain.through236
    · exact AdaptivePairErrorPlain.through240
    · exact AdaptivePairErrorPlain.through244
    · exact AdaptivePairErrorPlain.through248
  | true =>
    interval_cases p
    · exact AdaptivePairErrorPenalty.through192
    · exact AdaptivePairErrorPenalty.through196
    · exact AdaptivePairErrorPenalty.through200
    · exact AdaptivePairErrorPenalty.through204
    · exact AdaptivePairErrorPenalty.through208
    · exact AdaptivePairErrorPenalty.through212
    · exact AdaptivePairErrorPenalty.through216
    · exact AdaptivePairErrorPenalty.through220
    · exact AdaptivePairErrorPenalty.through224
    · exact AdaptivePairErrorPenalty.through228
    · exact AdaptivePairErrorPenalty.through232
    · exact AdaptivePairErrorPenalty.through236
    · exact AdaptivePairErrorPenalty.through240
    · exact AdaptivePairErrorPenalty.through244
    · exact AdaptivePairErrorPenalty.through248

theorem agrees (penalty16 : Bool) {p j : ℕ} (lo : 47 ≤ p) (hi : p ≤ 61)
    (inside : j < width) (sign : Bool) :
    read (table penalty16 p) sign j = AdaptiveReplay.error (orders penalty16) (cut p) sign j := by
  have initial : ∀ b i, i < width →
      read (0,0) b i = AdaptiveReplay.error (orders penalty16) 0 b i := by
    intro b i _
    cases b <;> simp [HalfTable.Packed.read, HalfTable.Packed.lane,
      AdaptiveReplay.error, LegendreP2.FiniteSieve.SimdWords.digit]
  simpa only [Nat.zero_add] using AdaptivePackedAdvance.error_sound (replay_at penalty16 lo hi) initial
    (fun _ start top b order _ fit => masksCorrect penalty16 start (by unfold cut at top; omega) fit b order)
    sign j inside

theorem brackets (root : ExplicitPrimeEstimates.ThetaRoot) (penalty16 : Bool)
    {p : ℕ} (lo : 47 ≤ p) (hi : p ≤ 61) :
    AdaptiveSupport.Brackets (quarterPrefix (cut p)) (AdaptiveReplay.rows (orders penalty16) (cut p)) := by
  have result := AdaptiveReplay.brackets root (orders penalty16) (v := cut p) (by unfold cut; omega)
  rwa [AdaptiveReplay.prefix_eq_primesBelow (by unfold cut; omega : 4 < cut p)] at result

theorem lower_harmonic (root : ExplicitPrimeEstimates.ThetaRoot) (penalty16 : Bool)
    {p j : ℕ} (lo : 47 ≤ p) (hi : p ≤ 61) (inside : j < width) :
    AdaptiveBracket.direction false *
      (AdaptiveSupport.harmonic (AdaptiveReplay.rows (orders penalty16) (cut p) false j) -
        V (quarterPrefix (cut p))) ≤
      V (quarterPrefix (cut p)) *
        AdaptiveWords.profileValue (read (table penalty16 p) false j ⌈/⌉ 32) := by
  have result := AdaptiveReplay.error_sound root (orders penalty16) (v := cut p) (by unfold cut; omega) false j
  rw [AdaptiveReplay.prefix_eq_primesBelow (by unfold cut; omega : 4 < cut p)] at result
  refine result.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [agrees penalty16 lo hi inside false]
    exact AdaptiveWords.error_to_profile _
  · exact (LegendreP2.BlockSieve.V_pos (fun _ h => (HalfTable.mem_quarterPrefix.mp h).1)).le

end OppermannP2.AdaptivePairError
