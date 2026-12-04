module

public import LegendreP2.JointRefinedSteps19
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols304 : Columns := ⟨jointWordTree% anchor304.up₀, jointWordTree% anchor304.hard.a,
  jointWordTree% anchor304.hard.b⟩
theorem cols304_ok : Represents cols304 anchor304 := ⟨rfl,rfl,rfl⟩

noncomputable def cols305 : Columns := ⟨jointWordTree% S304.output.up₀, jointWordTree% S304.output.hard.a,
  jointWordTree% S304.output.hard.b⟩
theorem cols305_ok : Represents cols305 S304.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols306 : Columns := ⟨jointWordTree% S305.output.up₀, jointWordTree% S305.output.hard.a,
  jointWordTree% S305.output.hard.b⟩
theorem cols306_ok : Represents cols306 S305.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols307 : Columns := ⟨jointWordTree% S306.output.up₀, jointWordTree% S306.output.hard.a,
  jointWordTree% S306.output.hard.b⟩
theorem cols307_ok : Represents cols307 S306.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols308 : Columns := ⟨jointWordTree% S307.output.up₀, jointWordTree% S307.output.hard.a,
  jointWordTree% S307.output.hard.b⟩
theorem cols308_ok : Represents cols308 S307.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols309 : Columns := ⟨jointWordTree% S308.output.up₀, jointWordTree% S308.output.hard.a,
  jointWordTree% S308.output.hard.b⟩
theorem cols309_ok : Represents cols309 S308.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols310 : Columns := ⟨jointWordTree% S309.output.up₀, jointWordTree% S309.output.hard.a,
  jointWordTree% S309.output.hard.b⟩
theorem cols310_ok : Represents cols310 S309.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols311 : Columns := ⟨jointWordTree% S310.output.up₀, jointWordTree% S310.output.hard.a,
  jointWordTree% S310.output.hard.b⟩
theorem cols311_ok : Represents cols311 S310.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols312 : Columns := ⟨jointWordTree% S311.output.up₀, jointWordTree% S311.output.hard.a,
  jointWordTree% S311.output.hard.b⟩
theorem cols312_ok : Represents cols312 S311.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols313 : Columns := ⟨jointWordTree% S312.output.up₀, jointWordTree% S312.output.hard.a,
  jointWordTree% S312.output.hard.b⟩
theorem cols313_ok : Represents cols313 S312.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols314 : Columns := ⟨jointWordTree% S313.output.up₀, jointWordTree% S313.output.hard.a,
  jointWordTree% S313.output.hard.b⟩
theorem cols314_ok : Represents cols314 S313.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols315 : Columns := ⟨jointWordTree% S314.output.up₀, jointWordTree% S314.output.hard.a,
  jointWordTree% S314.output.hard.b⟩
theorem cols315_ok : Represents cols315 S314.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols316 : Columns := ⟨jointWordTree% S315.output.up₀, jointWordTree% S315.output.hard.a,
  jointWordTree% S315.output.hard.b⟩
theorem cols316_ok : Represents cols316 S315.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols317 : Columns := ⟨jointWordTree% S316.output.up₀, jointWordTree% S316.output.hard.a,
  jointWordTree% S316.output.hard.b⟩
theorem cols317_ok : Represents cols317 S316.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols318 : Columns := ⟨jointWordTree% S317.output.up₀, jointWordTree% S317.output.hard.a,
  jointWordTree% S317.output.hard.b⟩
theorem cols318_ok : Represents cols318 S317.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols319 : Columns := ⟨jointWordTree% S318.output.up₀, jointWordTree% S318.output.hard.a,
  jointWordTree% S318.output.hard.b⟩
theorem cols319_ok : Represents cols319 S318.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
