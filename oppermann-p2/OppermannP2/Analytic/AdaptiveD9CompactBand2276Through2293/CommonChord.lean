import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.Prices
import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.PackedPowers
import OppermannP2.Analytic.AdaptiveD9BandSeparateChords

namespace OppermannP2.AdaptiveD9CompactBand2276Through2293

open Finset AdaptiveD9BandAxes

noncomputable section

abbrev parityLength := axisLength 17
abbrev liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin 17 := lift p j
abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := first (by decide : 4 ≤ 17) p
abbrev terminalOrdinal (p : Fin 2) : Fin (parityLength p) := last (by decide : 4 ≤ 17) p

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)=2276+p.val+2*j.val ∧ trim (liftParity p j)=1112+j.val :=
  coordinates 2276 1112 p j

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin 17) : ℕ := ∑ i∈Icc 58 255,markedFor power k i

end

end OppermannP2.AdaptiveD9CompactBand2276Through2293
