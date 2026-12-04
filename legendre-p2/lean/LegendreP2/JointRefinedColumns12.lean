module

public import LegendreP2.JointRefinedSteps12
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols192 : Columns := ⟨jointWordTree% anchor192.up₀, jointWordTree% anchor192.hard.a,
  jointWordTree% anchor192.hard.b⟩
theorem cols192_ok : Represents cols192 anchor192 := ⟨rfl,rfl,rfl⟩

noncomputable def cols193 : Columns := ⟨jointWordTree% S192.output.up₀, jointWordTree% S192.output.hard.a,
  jointWordTree% S192.output.hard.b⟩
theorem cols193_ok : Represents cols193 S192.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols194 : Columns := ⟨jointWordTree% S193.output.up₀, jointWordTree% S193.output.hard.a,
  jointWordTree% S193.output.hard.b⟩
theorem cols194_ok : Represents cols194 S193.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols195 : Columns := ⟨jointWordTree% S194.output.up₀, jointWordTree% S194.output.hard.a,
  jointWordTree% S194.output.hard.b⟩
theorem cols195_ok : Represents cols195 S194.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols196 : Columns := ⟨jointWordTree% S195.output.up₀, jointWordTree% S195.output.hard.a,
  jointWordTree% S195.output.hard.b⟩
theorem cols196_ok : Represents cols196 S195.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols197 : Columns := ⟨jointWordTree% S196.output.up₀, jointWordTree% S196.output.hard.a,
  jointWordTree% S196.output.hard.b⟩
theorem cols197_ok : Represents cols197 S196.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols198 : Columns := ⟨jointWordTree% S197.output.up₀, jointWordTree% S197.output.hard.a,
  jointWordTree% S197.output.hard.b⟩
theorem cols198_ok : Represents cols198 S197.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols199 : Columns := ⟨jointWordTree% S198.output.up₀, jointWordTree% S198.output.hard.a,
  jointWordTree% S198.output.hard.b⟩
theorem cols199_ok : Represents cols199 S198.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols200 : Columns := ⟨jointWordTree% S199.output.up₀, jointWordTree% S199.output.hard.a,
  jointWordTree% S199.output.hard.b⟩
theorem cols200_ok : Represents cols200 S199.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols201 : Columns := ⟨jointWordTree% S200.output.up₀, jointWordTree% S200.output.hard.a,
  jointWordTree% S200.output.hard.b⟩
theorem cols201_ok : Represents cols201 S200.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols202 : Columns := ⟨jointWordTree% S201.output.up₀, jointWordTree% S201.output.hard.a,
  jointWordTree% S201.output.hard.b⟩
theorem cols202_ok : Represents cols202 S201.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols203 : Columns := ⟨jointWordTree% S202.output.up₀, jointWordTree% S202.output.hard.a,
  jointWordTree% S202.output.hard.b⟩
theorem cols203_ok : Represents cols203 S202.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols204 : Columns := ⟨jointWordTree% S203.output.up₀, jointWordTree% S203.output.hard.a,
  jointWordTree% S203.output.hard.b⟩
theorem cols204_ok : Represents cols204 S203.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols205 : Columns := ⟨jointWordTree% S204.output.up₀, jointWordTree% S204.output.hard.a,
  jointWordTree% S204.output.hard.b⟩
theorem cols205_ok : Represents cols205 S204.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols206 : Columns := ⟨jointWordTree% S205.output.up₀, jointWordTree% S205.output.hard.a,
  jointWordTree% S205.output.hard.b⟩
theorem cols206_ok : Represents cols206 S205.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols207 : Columns := ⟨jointWordTree% S206.output.up₀, jointWordTree% S206.output.hard.a,
  jointWordTree% S206.output.hard.b⟩
theorem cols207_ok : Represents cols207 S206.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
