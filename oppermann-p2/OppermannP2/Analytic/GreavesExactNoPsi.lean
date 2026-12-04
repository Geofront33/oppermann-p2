import OppermannP2.Analytic.InitialVerified
import OppermannP2.HalfGreavesSeventeenRows

/-! The first seventeen Greaves rows using only the checked reciprocal prefix bound. -/

namespace OppermannP2.HalfGreaves

open LegendreP2
open private n_large from OppermannP2.HalfGreavesRow
open private Pilot.margin Pilot.positiveMargin from OppermannP2.HalfGreavesPilotTotals
open private Reduced.Second.positive from OppermannP2.HalfGreavesSecondTotals
open private Reduced.Third.positive from OppermannP2.HalfGreavesThirdTotals
open private Reduced.Fourth.positive from OppermannP2.HalfGreavesFourthTotals
open private Reduced.Fifth.positive from OppermannP2.HalfGreavesFifthTotals
open private Reduced.Sixth.positive from OppermannP2.HalfGreavesSixthTotals
open private Reduced.Seventh.positive from OppermannP2.HalfGreavesSeventhTotals
open private Reduced.Eighth.positive from OppermannP2.HalfGreavesEighthTotals
open private Reduced.Ninth.positive from OppermannP2.HalfGreavesNinthTotals
open private Reduced.Tenth.positive from OppermannP2.HalfGreavesTenthTotals
open private Reduced.Eleventh.positive from OppermannP2.HalfGreavesEleventhTotals
open private Reduced.Twelfth.positive from OppermannP2.HalfGreavesTwelfthTotals
open private Reduced.Thirteenth.positive from OppermannP2.HalfGreavesThirteenthTotals
open private Reduced.Fourteenth.positive from OppermannP2.HalfGreavesFourteenthTotals
open private Reduced.Fifteenth.positive from OppermannP2.HalfGreavesFifteenthTotals
open private Reduced.Sixteenth.positive from OppermannP2.HalfGreavesSixteenthTotals
open private Reduced.Seventeenth.positive from OppermannP2.HalfGreavesSeventeenthTotals

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 16000

attribute [local irreducible] baseWord replayMarkSum squareWords Reduced.cost Pilot.cost

private theorem first_of_prefix (prefixError : MarkPrefixBound) {n : ℕ}
    (height : InFiniteScore Pilot.lo Pilot.hi n) : HoldsAt n := by
  apply row_of_cells_of_score_with_prefix prefixError (lo:=Pilot.lo) (hi:=Pilot.hi) (bits:=9) (by decide) (by decide)
    (by decide) (by decide) height Pilot.cost
  · intro a _ k kl ku p hp
    exact (Pilot.prices height (n_large (by decide) height) a k kl ku p hp).trans_eq
      (congrArg (fun x : ℕ => (x:ℝ)) (Pilot.cost_eq kl ku))
  · change Pilot.positiveMargin (baseWord Pilot.lo 9) (replayMarkSum Pilot.Z Pilot.Y Pilot.cost)
    exact Pilot.margin

private theorem reduced_of_prefix (prefixError : MarkPrefixBound) (i : Fin 16) {n : ℕ}
    (height : InFiniteScore (128*(56+i.val)) (128*(56+i.val+1)) n) : HoldsAt n := by
  fin_cases i
  · exact Reduced.witness_low_with_prefix Reduced.Second.valid.toLow prefixError height
      Reduced.Second.packetState Reduced.Second.packetTrace Reduced.Second.positive
  · exact Reduced.witness_low_with_prefix Reduced.Third.valid.toLow prefixError height
      Reduced.Third.packetState Reduced.Third.packetTrace Reduced.Third.positive
  · exact Reduced.witness_low_with_prefix Reduced.Fourth.valid.toLow prefixError height
      Reduced.Fourth.packetState Reduced.Fourth.packetTrace Reduced.Fourth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Fifth.valid.toLow prefixError height
      Reduced.Fifth.packetState Reduced.Fifth.packetTrace Reduced.Fifth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Sixth.valid.toLow prefixError height
      Reduced.Sixth.packetState Reduced.Sixth.packetTrace Reduced.Sixth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Seventh.valid.toLow prefixError height
      Reduced.Seventh.packetState Reduced.Seventh.packetTrace Reduced.Seventh.positive
  · exact Reduced.witness_low_with_prefix Reduced.Eighth.valid.toLow prefixError height
      Reduced.Eighth.packetState Reduced.Eighth.packetTrace Reduced.Eighth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Ninth.valid.toLow prefixError height
      Reduced.Ninth.packetState Reduced.Ninth.packetTrace Reduced.Ninth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Tenth.valid.toLow prefixError height
      Reduced.Tenth.packetState Reduced.Tenth.packetTrace Reduced.Tenth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Eleventh.valid.toLow prefixError height
      Reduced.Eleventh.packetState Reduced.Eleventh.packetTrace Reduced.Eleventh.positive
  · exact Reduced.witness_low_with_prefix Reduced.Twelfth.valid.toLow prefixError height
      Reduced.Twelfth.packetState Reduced.Twelfth.packetTrace Reduced.Twelfth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Thirteenth.valid.toLow prefixError height
      Reduced.Thirteenth.packetState Reduced.Thirteenth.packetTrace Reduced.Thirteenth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Fourteenth.valid.toLow prefixError height
      Reduced.Fourteenth.packetState Reduced.Fourteenth.packetTrace Reduced.Fourteenth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Fifteenth.valid.toLow prefixError height
      Reduced.Fifteenth.packetState Reduced.Fifteenth.packetTrace Reduced.Fifteenth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Sixteenth.valid.toLow prefixError height
      Reduced.Sixteenth.packetState Reduced.Sixteenth.packetTrace Reduced.Sixteenth.positive
  · exact Reduced.witness_low_with_prefix Reduced.Seventeenth.valid.toLow prefixError height
      Reduced.Seventeenth.packetState Reduced.Seventeenth.packetTrace Reduced.Seventeenth.positive

/-- The original exact-group rows extend the initial theorem through the last reduced row. -/
theorem initial_through72 {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 2^72-1) : HoldsAt n := by
  by_cases first : n ≤ 2^55-1
  · exact initial_verified lo first
  have prefixError : MarkPrefixBound := SchoenfeldUpstream.greaves_mark_prefix_error_without_finite_psi
  by_cases nextCell : n ≤ 2^56-1
  · exact first_of_prefix prefixError (finite_score_in_power_range (lower:=55) (upper:=56)
      (by omega : 2^55 ≤ n+1) (by omega : n+1 ≤ 2^56))
  have nonzero : n+1 ≠ 0 := by omega
  have logLower : 56 ≤ (n+1).log2 := (Nat.le_log2 nonzero).mpr (by omega)
  let k := min 15 ((n+1).log2-56)
  let i : Fin 16 := ⟨k,(min_le_left _ _).trans_lt (by decide)⟩
  have lower : 2^(56+k) ≤ n+1 := (Nat.le_log2 nonzero).mp (by
    have eq := min_le_right 15 ((n+1).log2-56)
    omega)
  have upper : n+1 ≤ 2^(56+k+1) := by
    by_cases last : 71 ≤ (n+1).log2
    · have eq : k = 15 := min_eq_left (by omega)
      rw [eq]
      change n+1 ≤ 2^72
      omega
    · have eq : k = (n+1).log2-56 := min_eq_right (by omega)
      exact ((Nat.log2_lt nonzero).mp (by omega : (n+1).log2 < 56+k+1)).le
  exact reduced_of_prefix prefixError i (finite_score_in_power_range lower upper)

#print axioms initial_through72

end OppermannP2.HalfGreaves
