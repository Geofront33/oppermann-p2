import TerminalSpatialReplay.D9TerminalSpatialData1474
import OppermannP2.Analytic.D9TerminalSpatialBudget

/-! Spatial readouts for the terminal band based at height 1474. -/

namespace OppermannP2.D9Terminal.H1474

open Finset BrunBudget HighMarkedRosser
open LegendreP2.DyadicPrimeMass (Theta4)
open HalfTable (halfTableVolume)
open BrunMarkedAdapter (sieveSign)

set_option Elab.async false
set_option maxRecDepth 8000
attribute [local irreducible] upperModuli level choice

abbrev spatialAt (H i : ℕ) : ℕ := certificate.wordAt H i

theorem rectangle_word {n A H i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 1474 ≤ H)
    (score : (2:ℕ)^(4*H) ≤ (n^2+2*n)^4) (hi : i∈Ico 148 708) :
    |halfTentRectangle n A (upperModuli 595 (level i)) (primesInBit anchor i) sieveSign (weight 2916)| ≤
      value (spatialAt H i)*halfTableVolume n 595 := by
  have read : certificate.levels i = level i := rfl
  have covered : i∈anchor.bits := by rwa [bits_eq]
  have h := certificate.rectangle_word theta hn hA height score covered
  simpa only [spatialAt,read,anchor] using h

theorem spatialAt_total (H : ℕ) :
    ∑ i∈Ico 148 708, spatialAt H i ≤ BrunBudget.productWord (heightWord (H-1474)) 140228786227+560 := by
  have bound := certificate.sum_wordAt H
  rw [bits_eq,Nat.card_Ico] at bound
  exact bound

#print axioms spatialAt_total

#print axioms rectangle_word

end OppermannP2.D9Terminal.H1474
