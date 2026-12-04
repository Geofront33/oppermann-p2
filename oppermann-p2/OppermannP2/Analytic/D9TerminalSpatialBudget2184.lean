import TerminalSpatialReplay.D9TerminalSpatialData2184
import OppermannP2.Analytic.D9TerminalSpatialBudget

/-! Spatial readouts for the terminal band based at height 2184. -/

namespace OppermannP2.D9Terminal.H2184

open Finset BrunBudget HighMarkedRosser
open LegendreP2.DyadicPrimeMass (Theta4)
open HalfTable (halfTableVolume)
open BrunMarkedAdapter (sieveSign)

set_option Elab.async false
set_option maxRecDepth 8000
attribute [local irreducible] upperModuli level choice

abbrev spatialAt (H i : ℕ) : ℕ := certificate.wordAt H i

theorem rectangle_word {n A H i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 2184 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈Ico 220 1059) :
    |halfTentRectangle n A (upperModuli 882 (level i)) (primesInBit anchor i) sieveSign (weight 4320)| ≤
      value (spatialAt H i)*halfTableVolume n 882 := by
  have read : certificate.levels i = level i := rfl
  have covered : i∈anchor.bits := by rwa [bits_eq]
  have h := certificate.rectangle_word theta hn hA height score covered
  simpa only [spatialAt,read,anchor] using h

theorem spatialAt_total_early (H : ℕ) :
    ∑ i∈Ico 220 1059, spatialAt H i ≤ 57000000000 := by
  rw [←bits_eq]
  exact (certificate.sum_wordAt_of_factor (heightWord_le_unit (H-2184))).trans (by decide +kernel)

theorem spatialAt_total_late {H : ℕ} (late : 2196 ≤ H) :
    ∑ i∈Ico 220 1059, spatialAt H i ≤ 3000000000 := by
  rw [←bits_eq]
  exact (certificate.sum_wordAt_of_factor (heightWord_le_twelve
    (by change 12 ≤ H-2184; omega))).trans (by decide +kernel)

#print axioms rectangle_word
#print axioms spatialAt_total_early
#print axioms spatialAt_total_late

end OppermannP2.D9Terminal.H2184
