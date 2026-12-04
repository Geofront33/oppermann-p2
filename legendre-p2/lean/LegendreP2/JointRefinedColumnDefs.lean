module

public import LegendreP2.JointLookupCode

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section

structure Columns where
  marked : Words
  positive : Words
  lower : Words

def Represents (c : Columns) (s : State) : Prop :=
  c.marked.value=s.up₀ ∧ c.positive.value=s.hard.a ∧ c.lower.value=s.hard.b

end
end LegendreP2.Joint.Packed.Refined
