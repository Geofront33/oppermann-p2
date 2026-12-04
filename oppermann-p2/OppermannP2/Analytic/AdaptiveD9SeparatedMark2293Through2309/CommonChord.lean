import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.Prices
import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.PackedPowers
import OppermannP2.Analytic.AdaptiveD9BandPartitionedChord

namespace OppermannP2.AdaptiveD9SeparatedMark2293Through2309

open Finset AdaptiveD9BandAxes

noncomputable section

abbrev parityLength := axisLength 16
abbrev liftParity (p : Fin 2) (j : Fin (parityLength p)) : Fin 16 := lift p j
abbrev firstOrdinal (p : Fin 2) : Fin (parityLength p) := first (by decide : 4 ≤ 16) p
abbrev terminalOrdinal (p : Fin 2) : Fin (parityLength p) := last (by decide : 4 ≤ 16) p

theorem parity_parameters (p : Fin 2) (j : Fin (parityLength p)) :
    localHeight (liftParity p j)=2293+p.val+2*j.val ∧ trim (liftParity p j)=1118+j.val :=
  coordinates 2293 1118 p j

def analyticMarkedFor (power : ℤ→ℕ) (k : Fin 16) : ℕ :=
  ∑ i∈Icc 59 262,markedFor power k i

end
end OppermannP2.AdaptiveD9SeparatedMark2293Through2309
