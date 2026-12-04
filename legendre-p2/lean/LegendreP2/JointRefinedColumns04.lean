module

public import LegendreP2.JointRefinedSteps04
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols64 : Columns := ⟨jointWordTree% anchor64.up₀, jointWordTree% anchor64.hard.a,
  jointWordTree% anchor64.hard.b⟩
theorem cols64_ok : Represents cols64 anchor64 := ⟨rfl,rfl,rfl⟩

noncomputable def cols65 : Columns := ⟨jointWordTree% S64.output.up₀, jointWordTree% S64.output.hard.a,
  jointWordTree% S64.output.hard.b⟩
theorem cols65_ok : Represents cols65 S64.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols66 : Columns := ⟨jointWordTree% S65.output.up₀, jointWordTree% S65.output.hard.a,
  jointWordTree% S65.output.hard.b⟩
theorem cols66_ok : Represents cols66 S65.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols67 : Columns := ⟨jointWordTree% S66.output.up₀, jointWordTree% S66.output.hard.a,
  jointWordTree% S66.output.hard.b⟩
theorem cols67_ok : Represents cols67 S66.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols68 : Columns := ⟨jointWordTree% S67.output.up₀, jointWordTree% S67.output.hard.a,
  jointWordTree% S67.output.hard.b⟩
theorem cols68_ok : Represents cols68 S67.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols69 : Columns := ⟨jointWordTree% S68.output.up₀, jointWordTree% S68.output.hard.a,
  jointWordTree% S68.output.hard.b⟩
theorem cols69_ok : Represents cols69 S68.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols70 : Columns := ⟨jointWordTree% S69.output.up₀, jointWordTree% S69.output.hard.a,
  jointWordTree% S69.output.hard.b⟩
theorem cols70_ok : Represents cols70 S69.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols71 : Columns := ⟨jointWordTree% S70.output.up₀, jointWordTree% S70.output.hard.a,
  jointWordTree% S70.output.hard.b⟩
theorem cols71_ok : Represents cols71 S70.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols72 : Columns := ⟨jointWordTree% S71.output.up₀, jointWordTree% S71.output.hard.a,
  jointWordTree% S71.output.hard.b⟩
theorem cols72_ok : Represents cols72 S71.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols73 : Columns := ⟨jointWordTree% S72.output.up₀, jointWordTree% S72.output.hard.a,
  jointWordTree% S72.output.hard.b⟩
theorem cols73_ok : Represents cols73 S72.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols74 : Columns := ⟨jointWordTree% S73.output.up₀, jointWordTree% S73.output.hard.a,
  jointWordTree% S73.output.hard.b⟩
theorem cols74_ok : Represents cols74 S73.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols75 : Columns := ⟨jointWordTree% S74.output.up₀, jointWordTree% S74.output.hard.a,
  jointWordTree% S74.output.hard.b⟩
theorem cols75_ok : Represents cols75 S74.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols76 : Columns := ⟨jointWordTree% S75.output.up₀, jointWordTree% S75.output.hard.a,
  jointWordTree% S75.output.hard.b⟩
theorem cols76_ok : Represents cols76 S75.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols77 : Columns := ⟨jointWordTree% S76.output.up₀, jointWordTree% S76.output.hard.a,
  jointWordTree% S76.output.hard.b⟩
theorem cols77_ok : Represents cols77 S76.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols78 : Columns := ⟨jointWordTree% S77.output.up₀, jointWordTree% S77.output.hard.a,
  jointWordTree% S77.output.hard.b⟩
theorem cols78_ok : Represents cols78 S77.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols79 : Columns := ⟨jointWordTree% S78.output.up₀, jointWordTree% S78.output.hard.a,
  jointWordTree% S78.output.hard.b⟩
theorem cols79_ok : Represents cols79 S78.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
