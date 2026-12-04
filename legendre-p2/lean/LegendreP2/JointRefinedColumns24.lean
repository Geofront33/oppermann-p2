module

public import LegendreP2.JointRefinedSteps24
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols384 : Columns := ⟨jointWordTree% anchor384.up₀, jointWordTree% anchor384.hard.a,
  jointWordTree% anchor384.hard.b⟩
theorem cols384_ok : Represents cols384 anchor384 := ⟨rfl,rfl,rfl⟩

noncomputable def cols385 : Columns := ⟨jointWordTree% S384.output.up₀, jointWordTree% S384.output.hard.a,
  jointWordTree% S384.output.hard.b⟩
theorem cols385_ok : Represents cols385 S384.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols386 : Columns := ⟨jointWordTree% S385.output.up₀, jointWordTree% S385.output.hard.a,
  jointWordTree% S385.output.hard.b⟩
theorem cols386_ok : Represents cols386 S385.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
