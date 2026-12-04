module

public import LegendreP2.JointRefinedSteps07
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols112 : Columns := ⟨jointWordTree% anchor112.up₀, jointWordTree% anchor112.hard.a,
  jointWordTree% anchor112.hard.b⟩
theorem cols112_ok : Represents cols112 anchor112 := ⟨rfl,rfl,rfl⟩

noncomputable def cols113 : Columns := ⟨jointWordTree% S112.output.up₀, jointWordTree% S112.output.hard.a,
  jointWordTree% S112.output.hard.b⟩
theorem cols113_ok : Represents cols113 S112.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols114 : Columns := ⟨jointWordTree% S113.output.up₀, jointWordTree% S113.output.hard.a,
  jointWordTree% S113.output.hard.b⟩
theorem cols114_ok : Represents cols114 S113.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols115 : Columns := ⟨jointWordTree% S114.output.up₀, jointWordTree% S114.output.hard.a,
  jointWordTree% S114.output.hard.b⟩
theorem cols115_ok : Represents cols115 S114.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols116 : Columns := ⟨jointWordTree% S115.output.up₀, jointWordTree% S115.output.hard.a,
  jointWordTree% S115.output.hard.b⟩
theorem cols116_ok : Represents cols116 S115.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols117 : Columns := ⟨jointWordTree% S116.output.up₀, jointWordTree% S116.output.hard.a,
  jointWordTree% S116.output.hard.b⟩
theorem cols117_ok : Represents cols117 S116.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols118 : Columns := ⟨jointWordTree% S117.output.up₀, jointWordTree% S117.output.hard.a,
  jointWordTree% S117.output.hard.b⟩
theorem cols118_ok : Represents cols118 S117.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols119 : Columns := ⟨jointWordTree% S118.output.up₀, jointWordTree% S118.output.hard.a,
  jointWordTree% S118.output.hard.b⟩
theorem cols119_ok : Represents cols119 S118.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols120 : Columns := ⟨jointWordTree% S119.output.up₀, jointWordTree% S119.output.hard.a,
  jointWordTree% S119.output.hard.b⟩
theorem cols120_ok : Represents cols120 S119.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols121 : Columns := ⟨jointWordTree% S120.output.up₀, jointWordTree% S120.output.hard.a,
  jointWordTree% S120.output.hard.b⟩
theorem cols121_ok : Represents cols121 S120.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols122 : Columns := ⟨jointWordTree% S121.output.up₀, jointWordTree% S121.output.hard.a,
  jointWordTree% S121.output.hard.b⟩
theorem cols122_ok : Represents cols122 S121.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols123 : Columns := ⟨jointWordTree% S122.output.up₀, jointWordTree% S122.output.hard.a,
  jointWordTree% S122.output.hard.b⟩
theorem cols123_ok : Represents cols123 S122.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols124 : Columns := ⟨jointWordTree% S123.output.up₀, jointWordTree% S123.output.hard.a,
  jointWordTree% S123.output.hard.b⟩
theorem cols124_ok : Represents cols124 S123.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols125 : Columns := ⟨jointWordTree% S124.output.up₀, jointWordTree% S124.output.hard.a,
  jointWordTree% S124.output.hard.b⟩
theorem cols125_ok : Represents cols125 S124.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols126 : Columns := ⟨jointWordTree% S125.output.up₀, jointWordTree% S125.output.hard.a,
  jointWordTree% S125.output.hard.b⟩
theorem cols126_ok : Represents cols126 S125.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols127 : Columns := ⟨jointWordTree% S126.output.up₀, jointWordTree% S126.output.hard.a,
  jointWordTree% S126.output.hard.b⟩
theorem cols127_ok : Represents cols127 S126.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
