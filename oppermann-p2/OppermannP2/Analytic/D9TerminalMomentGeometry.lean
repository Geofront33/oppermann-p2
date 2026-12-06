import OppermannP2.Analytic.D9RunReceipts
import OppermannP2.Analytic.D9MomentProfile

/-! After the squarefree threshold, a terminal density word is indexed
only by its Rosser level and support channel. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget LegendreP2
open Rosser.Groups DyadicRosserSchedule DyadicBlockMachine
open DyadicBlockMachine.PriceWords (supportWord squarefreeWord rational val profileSeed)

def terminalSupportWord (profile : ℕ→ℕ→ℕ) (level channel : ℕ) : ℕ :=
  min (rational 623000 1000000) (profile channel level)

theorem supportWord_eq_terminal (profile : ℕ→ℕ→ℕ) {q level channel : ℕ}
    (channel_le : channel≤15) (squarefree : channel+15≤q) :
    supportWord profile q level (q-channel)=terminalSupportWord profile level channel := by
  have index : q-(q-channel)=channel := by omega
  have large : 15≤q-channel := by omega
  simp only [supportWord,index,ite_eq_left channel_le,terminalSupportWord,squarefreeWord,
    LegendreP2.DyadicAxisDensity.squarefreePPM,large,ite_true]

theorem terminal_modulus_count {anchor : D9Terminal.Anchor} {level q channel cap : ℕ}
    (cut : 4<anchor.cutoff) (live : 3≤channel) (last : channel≤15)
    (squarefree : channel+15≤q) (levelFits : level≤4*q) (physical : ℕ→ℕ→ℕ)
    (physical_bound : ∀ s, 3 ≤ s → s ≤ 15 →
      support CompletePrimes.score (profileSeed s) (schedule ScoredSieve.noClip anchor.cutoff) true level ≤
        val (physical s level))
    (density : terminalSupportWord physical level channel≤cap) :
    ((D9Terminal.moduliInBit anchor level (q-channel)).card:ℝ) ≤
      value cap * ((2^(q-channel):ℕ):ℝ) := by
  have count := modulus_count anchor cut (show q-channel<q-2 by omega) levelFits physical physical_bound
  rw [supportWord_eq_terminal physical last squarefree] at count
  push_cast
  apply count.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold value
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr density) (by positivity)

theorem sum_terminal_channels {q first last : ℕ} (ordered : first≤last) (within : last≤q) (fee : ℕ→ℝ) :
    (∑ r∈Ico (q-last) (q-first+1), fee r) =
      ∑ k∈range (last+1-first), fee (q-(first+k)) := by
  rw [sum_Ico_eq_sum_range,show q-first+1-(q-last)=last+1-first by omega]
  rw [←sum_range_reflect (fun k => fee (q-last+k)) (last+1-first)]
  apply sum_congr rfl
  intro k hk
  congr 1
  have live := mem_range.mp hk
  omega

#print axioms supportWord_eq_terminal
#print axioms terminal_modulus_count
#print axioms sum_terminal_channels

end OppermannP2.D9CoarseProfile
