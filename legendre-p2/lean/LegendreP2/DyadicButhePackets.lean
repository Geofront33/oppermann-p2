module

public import LegendreP2.DyadicButheRounding
public import LegendreP2.RosserImplicitPacket

@[expose] public section

namespace LegendreP2.Rosser.Groups
open DyadicPrimeMass DyadicBlockMachine

def buthePacket (k : ℕ) :=
  implicitPacket (2^min 50 (k/4)) (butheLower Q k) (butheUpper Q k)

private theorem sizes : ∀ i : Fin 160,
    let k:=88+i.val
    let x:=2^min 50 (k/4)
    2≤x ∧ butheUpper Q k<Q ∧ hNum x (butheUpper Q k)<Q := by decide +kernel

/-- The 160 analytic prime groups come from one signed Chebyshev estimate
and a directed integer enclosure for the actual Euler factors. -/
theorem buthePacket_sound (buthe : DusartReduction.ButheTheta2) {k : ℕ}
    (start : 88≤k) (stop : k+1≤248) : (buthePacket k).Sound (blockPrimes (k+1)) := by
  have size:=sizes ⟨k-88,by omega⟩
  dsimp only at size
  rw [show 88+(k-88)=k by omega] at size
  obtain ⟨lo,hi⟩:=buthe_rounded buthe Q start stop
  exact implicit_sound _ (fun _ hp=>(DyadicBlockMachine.mem_block.mp hp).1) size.1
    (fun _ hp=>smallest_in_block hp) lo hi size.2.1 size.2.2

end LegendreP2.Rosser.Groups
