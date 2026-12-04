import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.Prices
import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.PackedPowers
import OppermannP2.Analytic.AdaptiveD9BandPartitionedChord

namespace OppermannP2.AdaptiveD9SharedMark2335Through2347

open Finset AdaptiveD9BandAxes

noncomputable section

abbrev parityLength := axisLength 12
abbrev liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin 12 := lift p j
abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := first (by decide : 4 ≤ 12) p
abbrev terminalOrdinal (p : Fin 2) : Fin (parityLength p) := last (by decide : 4 ≤ 12) p

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)=2335+p.val+2*j.val ∧ trim (liftParity p j)=1139+j.val :=
  coordinates 2335 1139 p j

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin 12) : ℕ :=
  ∑ i∈Icc 59 262,markedFor power k i

end
end OppermannP2.AdaptiveD9SharedMark2335Through2347
