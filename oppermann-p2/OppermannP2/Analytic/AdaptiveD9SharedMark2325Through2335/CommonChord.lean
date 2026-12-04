import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.Prices
import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.PackedPowers
import OppermannP2.Analytic.AdaptiveD9BandPartitionedChord

namespace OppermannP2.AdaptiveD9SharedMark2325Through2335

open Finset AdaptiveD9BandAxes

noncomputable section

abbrev parityLength := axisLength 10
abbrev liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin 10 := lift p j
abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := first (by decide : 4 ≤ 10) p
abbrev terminalOrdinal (p : Fin 2) : Fin (parityLength p) := last (by decide : 4 ≤ 10) p

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)=2325+p.val+2*j.val ∧ trim (liftParity p j)=1134+j.val :=
  coordinates 2325 1134 p j

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin 10) : ℕ :=
  ∑ i∈Icc 59 262,markedFor power k i

end
end OppermannP2.AdaptiveD9SharedMark2325Through2335
