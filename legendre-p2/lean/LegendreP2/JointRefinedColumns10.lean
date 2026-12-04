module

public import LegendreP2.JointRefinedSteps10
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols160 : Columns := ⟨jointWordTree% anchor160.up₀, jointWordTree% anchor160.hard.a,
  jointWordTree% anchor160.hard.b⟩
theorem cols160_ok : Represents cols160 anchor160 := ⟨rfl,rfl,rfl⟩

noncomputable def cols161 : Columns := ⟨jointWordTree% S160.output.up₀, jointWordTree% S160.output.hard.a,
  jointWordTree% S160.output.hard.b⟩
theorem cols161_ok : Represents cols161 S160.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols162 : Columns := ⟨jointWordTree% S161.output.up₀, jointWordTree% S161.output.hard.a,
  jointWordTree% S161.output.hard.b⟩
theorem cols162_ok : Represents cols162 S161.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols163 : Columns := ⟨jointWordTree% S162.output.up₀, jointWordTree% S162.output.hard.a,
  jointWordTree% S162.output.hard.b⟩
theorem cols163_ok : Represents cols163 S162.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols164 : Columns := ⟨jointWordTree% S163.output.up₀, jointWordTree% S163.output.hard.a,
  jointWordTree% S163.output.hard.b⟩
theorem cols164_ok : Represents cols164 S163.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols165 : Columns := ⟨jointWordTree% S164.output.up₀, jointWordTree% S164.output.hard.a,
  jointWordTree% S164.output.hard.b⟩
theorem cols165_ok : Represents cols165 S164.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols166 : Columns := ⟨jointWordTree% S165.output.up₀, jointWordTree% S165.output.hard.a,
  jointWordTree% S165.output.hard.b⟩
theorem cols166_ok : Represents cols166 S165.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols167 : Columns := ⟨jointWordTree% S166.output.up₀, jointWordTree% S166.output.hard.a,
  jointWordTree% S166.output.hard.b⟩
theorem cols167_ok : Represents cols167 S166.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols168 : Columns := ⟨jointWordTree% S167.output.up₀, jointWordTree% S167.output.hard.a,
  jointWordTree% S167.output.hard.b⟩
theorem cols168_ok : Represents cols168 S167.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols169 : Columns := ⟨jointWordTree% S168.output.up₀, jointWordTree% S168.output.hard.a,
  jointWordTree% S168.output.hard.b⟩
theorem cols169_ok : Represents cols169 S168.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols170 : Columns := ⟨jointWordTree% S169.output.up₀, jointWordTree% S169.output.hard.a,
  jointWordTree% S169.output.hard.b⟩
theorem cols170_ok : Represents cols170 S169.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols171 : Columns := ⟨jointWordTree% S170.output.up₀, jointWordTree% S170.output.hard.a,
  jointWordTree% S170.output.hard.b⟩
theorem cols171_ok : Represents cols171 S170.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols172 : Columns := ⟨jointWordTree% S171.output.up₀, jointWordTree% S171.output.hard.a,
  jointWordTree% S171.output.hard.b⟩
theorem cols172_ok : Represents cols172 S171.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols173 : Columns := ⟨jointWordTree% S172.output.up₀, jointWordTree% S172.output.hard.a,
  jointWordTree% S172.output.hard.b⟩
theorem cols173_ok : Represents cols173 S172.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols174 : Columns := ⟨jointWordTree% S173.output.up₀, jointWordTree% S173.output.hard.a,
  jointWordTree% S173.output.hard.b⟩
theorem cols174_ok : Represents cols174 S173.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols175 : Columns := ⟨jointWordTree% S174.output.up₀, jointWordTree% S174.output.hard.a,
  jointWordTree% S174.output.hard.b⟩
theorem cols175_ok : Represents cols175 S174.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
