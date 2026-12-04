import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.Prices
import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.PackedPowers
import OppermannP2.Analytic.AdaptiveD9BandPartitionedChord

namespace OppermannP2.AdaptiveD9SharedMark2347Through2354

open Finset AdaptiveD9BandAxes

noncomputable section

abbrev parityLength := axisLength 7
abbrev liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin 7 := lift p j
abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := first (by decide : 4 ≤ 7) p
abbrev terminalOrdinal (p : Fin 2) : Fin (parityLength p) := last (by decide : 4 ≤ 7) p

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)=2347+p.val+2*j.val ∧ trim (liftParity p j)=1145+j.val :=
  coordinates 2347 1145 p j

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin 7) : ℕ :=
  ∑ i∈Icc 59 262,markedFor power k i

end
end OppermannP2.AdaptiveD9SharedMark2347Through2354
