module

public import LegendreP2.JointRefinedSteps00
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols0 : Columns := ⟨jointWordTree% anchor0.up₀, jointWordTree% anchor0.hard.a,
  jointWordTree% anchor0.hard.b⟩
theorem cols0_ok : Represents cols0 anchor0 := ⟨rfl,rfl,rfl⟩

noncomputable def cols1 : Columns := ⟨jointWordTree% S0.output.up₀, jointWordTree% S0.output.hard.a,
  jointWordTree% S0.output.hard.b⟩
theorem cols1_ok : Represents cols1 S0.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols2 : Columns := ⟨jointWordTree% S1.output.up₀, jointWordTree% S1.output.hard.a,
  jointWordTree% S1.output.hard.b⟩
theorem cols2_ok : Represents cols2 S1.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols3 : Columns := ⟨jointWordTree% S2.output.up₀, jointWordTree% S2.output.hard.a,
  jointWordTree% S2.output.hard.b⟩
theorem cols3_ok : Represents cols3 S2.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols4 : Columns := ⟨jointWordTree% S3.output.up₀, jointWordTree% S3.output.hard.a,
  jointWordTree% S3.output.hard.b⟩
theorem cols4_ok : Represents cols4 S3.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols5 : Columns := ⟨jointWordTree% S4.output.up₀, jointWordTree% S4.output.hard.a,
  jointWordTree% S4.output.hard.b⟩
theorem cols5_ok : Represents cols5 S4.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols6 : Columns := ⟨jointWordTree% S5.output.up₀, jointWordTree% S5.output.hard.a,
  jointWordTree% S5.output.hard.b⟩
theorem cols6_ok : Represents cols6 S5.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols7 : Columns := ⟨jointWordTree% S6.output.up₀, jointWordTree% S6.output.hard.a,
  jointWordTree% S6.output.hard.b⟩
theorem cols7_ok : Represents cols7 S6.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols8 : Columns := ⟨jointWordTree% S7.output.up₀, jointWordTree% S7.output.hard.a,
  jointWordTree% S7.output.hard.b⟩
theorem cols8_ok : Represents cols8 S7.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols9 : Columns := ⟨jointWordTree% S8.output.up₀, jointWordTree% S8.output.hard.a,
  jointWordTree% S8.output.hard.b⟩
theorem cols9_ok : Represents cols9 S8.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols10 : Columns := ⟨jointWordTree% S9.output.up₀, jointWordTree% S9.output.hard.a,
  jointWordTree% S9.output.hard.b⟩
theorem cols10_ok : Represents cols10 S9.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols11 : Columns := ⟨jointWordTree% S10.output.up₀, jointWordTree% S10.output.hard.a,
  jointWordTree% S10.output.hard.b⟩
theorem cols11_ok : Represents cols11 S10.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols12 : Columns := ⟨jointWordTree% S11.output.up₀, jointWordTree% S11.output.hard.a,
  jointWordTree% S11.output.hard.b⟩
theorem cols12_ok : Represents cols12 S11.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols13 : Columns := ⟨jointWordTree% S12.output.up₀, jointWordTree% S12.output.hard.a,
  jointWordTree% S12.output.hard.b⟩
theorem cols13_ok : Represents cols13 S12.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols14 : Columns := ⟨jointWordTree% S13.output.up₀, jointWordTree% S13.output.hard.a,
  jointWordTree% S13.output.hard.b⟩
theorem cols14_ok : Represents cols14 S13.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols15 : Columns := ⟨jointWordTree% S14.output.up₀, jointWordTree% S14.output.hard.a,
  jointWordTree% S14.output.hard.b⟩
theorem cols15_ok : Represents cols15 S14.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
