import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.Prices
import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.PackedPowers
import OppermannP2.Analytic.AdaptiveD9BandSeparateChords

namespace OppermannP2.AdaptiveD9CompactBand2260Through2276

open Finset AdaptiveD9BandAxes

noncomputable section

abbrev parityLength := axisLength 16
abbrev liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin 16 := lift p j
abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := first (by decide : 4 ≤ 16) p
abbrev terminalOrdinal (p : Fin 2) : Fin (parityLength p) := last (by decide : 4 ≤ 16) p

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)=2260+p.val+2*j.val ∧ trim (liftParity p j)=1104+j.val :=
  coordinates 2260 1104 p j

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin 16) : ℕ := ∑ i∈Icc 58 255,markedFor power k i

end

end OppermannP2.AdaptiveD9CompactBand2260Through2276
