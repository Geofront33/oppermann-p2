module

public import LegendreP2.JointRefinedSteps08
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols128 : Columns := ⟨jointWordTree% anchor128.up₀, jointWordTree% anchor128.hard.a,
  jointWordTree% anchor128.hard.b⟩
theorem cols128_ok : Represents cols128 anchor128 := ⟨rfl,rfl,rfl⟩

noncomputable def cols129 : Columns := ⟨jointWordTree% S128.output.up₀, jointWordTree% S128.output.hard.a,
  jointWordTree% S128.output.hard.b⟩
theorem cols129_ok : Represents cols129 S128.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols130 : Columns := ⟨jointWordTree% S129.output.up₀, jointWordTree% S129.output.hard.a,
  jointWordTree% S129.output.hard.b⟩
theorem cols130_ok : Represents cols130 S129.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols131 : Columns := ⟨jointWordTree% S130.output.up₀, jointWordTree% S130.output.hard.a,
  jointWordTree% S130.output.hard.b⟩
theorem cols131_ok : Represents cols131 S130.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols132 : Columns := ⟨jointWordTree% S131.output.up₀, jointWordTree% S131.output.hard.a,
  jointWordTree% S131.output.hard.b⟩
theorem cols132_ok : Represents cols132 S131.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols133 : Columns := ⟨jointWordTree% S132.output.up₀, jointWordTree% S132.output.hard.a,
  jointWordTree% S132.output.hard.b⟩
theorem cols133_ok : Represents cols133 S132.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols134 : Columns := ⟨jointWordTree% S133.output.up₀, jointWordTree% S133.output.hard.a,
  jointWordTree% S133.output.hard.b⟩
theorem cols134_ok : Represents cols134 S133.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols135 : Columns := ⟨jointWordTree% S134.output.up₀, jointWordTree% S134.output.hard.a,
  jointWordTree% S134.output.hard.b⟩
theorem cols135_ok : Represents cols135 S134.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols136 : Columns := ⟨jointWordTree% S135.output.up₀, jointWordTree% S135.output.hard.a,
  jointWordTree% S135.output.hard.b⟩
theorem cols136_ok : Represents cols136 S135.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols137 : Columns := ⟨jointWordTree% S136.output.up₀, jointWordTree% S136.output.hard.a,
  jointWordTree% S136.output.hard.b⟩
theorem cols137_ok : Represents cols137 S136.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols138 : Columns := ⟨jointWordTree% S137.output.up₀, jointWordTree% S137.output.hard.a,
  jointWordTree% S137.output.hard.b⟩
theorem cols138_ok : Represents cols138 S137.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols139 : Columns := ⟨jointWordTree% S138.output.up₀, jointWordTree% S138.output.hard.a,
  jointWordTree% S138.output.hard.b⟩
theorem cols139_ok : Represents cols139 S138.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols140 : Columns := ⟨jointWordTree% S139.output.up₀, jointWordTree% S139.output.hard.a,
  jointWordTree% S139.output.hard.b⟩
theorem cols140_ok : Represents cols140 S139.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols141 : Columns := ⟨jointWordTree% S140.output.up₀, jointWordTree% S140.output.hard.a,
  jointWordTree% S140.output.hard.b⟩
theorem cols141_ok : Represents cols141 S140.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols142 : Columns := ⟨jointWordTree% S141.output.up₀, jointWordTree% S141.output.hard.a,
  jointWordTree% S141.output.hard.b⟩
theorem cols142_ok : Represents cols142 S141.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols143 : Columns := ⟨jointWordTree% S142.output.up₀, jointWordTree% S142.output.hard.a,
  jointWordTree% S142.output.hard.b⟩
theorem cols143_ok : Represents cols143 S142.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
