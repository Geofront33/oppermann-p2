module

public import LegendreP2.JointRefinedSteps06
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols96 : Columns := ⟨jointWordTree% anchor96.up₀, jointWordTree% anchor96.hard.a,
  jointWordTree% anchor96.hard.b⟩
theorem cols96_ok : Represents cols96 anchor96 := ⟨rfl,rfl,rfl⟩

noncomputable def cols97 : Columns := ⟨jointWordTree% S96.output.up₀, jointWordTree% S96.output.hard.a,
  jointWordTree% S96.output.hard.b⟩
theorem cols97_ok : Represents cols97 S96.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols98 : Columns := ⟨jointWordTree% S97.output.up₀, jointWordTree% S97.output.hard.a,
  jointWordTree% S97.output.hard.b⟩
theorem cols98_ok : Represents cols98 S97.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols99 : Columns := ⟨jointWordTree% S98.output.up₀, jointWordTree% S98.output.hard.a,
  jointWordTree% S98.output.hard.b⟩
theorem cols99_ok : Represents cols99 S98.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols100 : Columns := ⟨jointWordTree% S99.output.up₀, jointWordTree% S99.output.hard.a,
  jointWordTree% S99.output.hard.b⟩
theorem cols100_ok : Represents cols100 S99.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols101 : Columns := ⟨jointWordTree% S100.output.up₀, jointWordTree% S100.output.hard.a,
  jointWordTree% S100.output.hard.b⟩
theorem cols101_ok : Represents cols101 S100.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols102 : Columns := ⟨jointWordTree% S101.output.up₀, jointWordTree% S101.output.hard.a,
  jointWordTree% S101.output.hard.b⟩
theorem cols102_ok : Represents cols102 S101.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols103 : Columns := ⟨jointWordTree% S102.output.up₀, jointWordTree% S102.output.hard.a,
  jointWordTree% S102.output.hard.b⟩
theorem cols103_ok : Represents cols103 S102.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols104 : Columns := ⟨jointWordTree% S103.output.up₀, jointWordTree% S103.output.hard.a,
  jointWordTree% S103.output.hard.b⟩
theorem cols104_ok : Represents cols104 S103.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols105 : Columns := ⟨jointWordTree% S104.output.up₀, jointWordTree% S104.output.hard.a,
  jointWordTree% S104.output.hard.b⟩
theorem cols105_ok : Represents cols105 S104.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols106 : Columns := ⟨jointWordTree% S105.output.up₀, jointWordTree% S105.output.hard.a,
  jointWordTree% S105.output.hard.b⟩
theorem cols106_ok : Represents cols106 S105.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols107 : Columns := ⟨jointWordTree% S106.output.up₀, jointWordTree% S106.output.hard.a,
  jointWordTree% S106.output.hard.b⟩
theorem cols107_ok : Represents cols107 S106.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols108 : Columns := ⟨jointWordTree% S107.output.up₀, jointWordTree% S107.output.hard.a,
  jointWordTree% S107.output.hard.b⟩
theorem cols108_ok : Represents cols108 S107.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols109 : Columns := ⟨jointWordTree% S108.output.up₀, jointWordTree% S108.output.hard.a,
  jointWordTree% S108.output.hard.b⟩
theorem cols109_ok : Represents cols109 S108.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols110 : Columns := ⟨jointWordTree% S109.output.up₀, jointWordTree% S109.output.hard.a,
  jointWordTree% S109.output.hard.b⟩
theorem cols110_ok : Represents cols110 S109.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols111 : Columns := ⟨jointWordTree% S110.output.up₀, jointWordTree% S110.output.hard.a,
  jointWordTree% S110.output.hard.b⟩
theorem cols111_ok : Represents cols111 S110.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
