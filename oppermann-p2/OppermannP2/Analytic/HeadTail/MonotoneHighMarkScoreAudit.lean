import OppermannP2.Analytic.HeadTail.MonotoneGateCauchyAudit
import OppermannP2.Analytic.HeadTail.PrefixPureTransportAudit
import Batteries.Tactic.OpenPrivate

/-! For a fixed ordinary divisor, passing the shifted marked level is
an initial interval in the physical prime variable. -/

namespace OppermannP2.MonotoneHighMarkScoreAudit

open Real Finset ScoreSieveLevels ScoreSievePhysical ScoreSievePhysicalAxes ScoreSievePhysicalPackets
open TentTailCount ScoreSieveWordMasks ScoreSieveShiftedAssembly
open EulerScoreLaw (charge delta law)
open LegendreP2.NestedWeights (accepted)
open private rank_readback from OppermannP2.Analytic.HeadTail.PrefixPureTransportAudit

/-- The marked score level decreases as the actual prime increases. -/
theorem marked_antitone {L : ℝ} (lp : 0 < L) {p q : ℕ} (pp : 0 < p) (pq : p ≤ q) :
    marked L q ≤ marked L p := by
  have logs : log (p:ℝ) ≤ log (q:ℝ) := log_le_log (by exact_mod_cast pp) (by exact_mod_cast pq)
  have normLogs := div_le_div_of_nonneg_right logs lp.le
  have exponents : markedExponent (log (q:ℝ)/L) ≤ markedExponent (log (p:ℝ)/L) := by
    unfold markedExponent
    exact min_le_min (sub_le_sub_left normLogs _) (mul_le_mul_of_nonneg_left
      (sub_le_sub_left normLogs _) (by norm_num))
  unfold marked gridLevel
  exact Nat.floor_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right exponents lp.le) (by norm_num [delta]))

/-- One integer cutoff for every ordinary divisor, simultaneously for
all physical prime positions in the enclosing interval. -/
theorem exists_rank_cutoffs {M T : ℕ} (mp : 0 < M) {L : ℝ} (lp : 0 < L)
    (rankAt : ℕ → ℕ) (shift : ℕ) :
    ∃ stop : ℕ → ℕ, ∀ d, stop d ≤ T ∧ ∀ p ∈ Ico M T,
      rankAt d ≤ marked L p - shift ↔ p < stop d := by
  classical
  have pointwise (d : ℕ) :
      ∃ c ≤ T, ∀ p ∈ Ico M T, rankAt d ≤ marked L p - shift ↔ p < c := by
    apply MonotoneGateCauchyAudit.exists_cutoff (fun p => rankAt d ≤ marked L p - shift)
    intro p hp q _ pq active
    exact active.trans (Nat.sub_le_sub_right (marked_antitone lp
      (mp.trans_le (mem_Ico.mp hp).1) pq) shift)
  choose stop hstop using pointwise
  exact ⟨stop, hstop⟩

/-- The actual marked Rosser test uses precisely this rank when the
ordinary word is on one axis. The ordinary row can have any charge. -/
theorem actual_acceptance_iff_rank {n d p s : ℕ} {terminal : ℕ → ℤ} (rowValid : rowOK n d)
    (hp : p ∈ markedPrimes (logReference n))
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    accepted (fun l q => l - charge q) (fun l q => terminal q < l)
      (capAt (ScoreSieveLevels.base (logReference n) - s)
        (fun q => ScoreSieveLevels.marked (logReference n) q - s) (mark n p) : ℤ)
      (markChecked (mark n p)) (rowWord d ++ columnWord n p) ↔
      rank terminal charge true (rowWord d) ≤ marked (logReference n) p - s :=
  rank_readback rowValid hp choices

/-- The Richert coefficient above the high-mark threshold .45. -/
theorem mark_weight_at_high {L : ℝ} (lp : 0 < L) {p : ℕ} (hp : p ∈ markedPrimes L)
    (high : exp (0.45*L) ≤ (p:ℝ)) : 0 < markWeight L p ∧ markWeight L p ≤ 0.054 := by
  refine ⟨(markWeight_bounds lp hp).1, ?_⟩
  have lower := log_le_log (exp_pos _) high
  rw [log_exp] at lower
  have ratio : (0.45:ℝ) ≤ log (p:ℝ)/L := (le_div_iff₀ lp).mpr lower
  have debit := mul_le_mul_of_nonneg_left ratio
    (show 0 ≤ ScoreSieveMarked.richert by norm_num [ScoreSieveMarked.richert])
  unfold markWeight
  rw [mul_div_assoc]
  norm_num [ScoreSieveMarked.richert] at debit ⊢
  linarith only [debit]

/-- The Richert coefficient above the high-mark threshold .4455. -/
theorem mark_weight_at_4455 {L : ℝ} (lp : 0 < L) {p : ℕ} (hp : p ∈ markedPrimes L)
    (high : exp (0.4455*L) ≤ (p:ℝ)) : 0 < markWeight L p ∧ markWeight L p ≤ 0.063 := by
  refine ⟨(markWeight_bounds lp hp).1, ?_⟩
  have lower := log_le_log (exp_pos _) high
  rw [log_exp] at lower
  have ratio : (0.4455:ℝ) ≤ log (p:ℝ)/L := (le_div_iff₀ lp).mpr lower
  have debit := mul_le_mul_of_nonneg_left ratio
    (show 0 ≤ ScoreSieveMarked.richert by norm_num [ScoreSieveMarked.richert])
  unfold markWeight
  rw [mul_div_assoc]
  norm_num [ScoreSieveMarked.richert] at debit ⊢
  linarith only [debit]

#print axioms marked_antitone
#print axioms exists_rank_cutoffs
#print axioms actual_acceptance_iff_rank
#print axioms mark_weight_at_high
#print axioms mark_weight_at_4455

end OppermannP2.MonotoneHighMarkScoreAudit
