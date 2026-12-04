module

public import LegendreP2.JointRefinedSteps01
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols16 : Columns := ⟨jointWordTree% anchor16.up₀, jointWordTree% anchor16.hard.a,
  jointWordTree% anchor16.hard.b⟩
theorem cols16_ok : Represents cols16 anchor16 := ⟨rfl,rfl,rfl⟩

noncomputable def cols17 : Columns := ⟨jointWordTree% S16.output.up₀, jointWordTree% S16.output.hard.a,
  jointWordTree% S16.output.hard.b⟩
theorem cols17_ok : Represents cols17 S16.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols18 : Columns := ⟨jointWordTree% S17.output.up₀, jointWordTree% S17.output.hard.a,
  jointWordTree% S17.output.hard.b⟩
theorem cols18_ok : Represents cols18 S17.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols19 : Columns := ⟨jointWordTree% S18.output.up₀, jointWordTree% S18.output.hard.a,
  jointWordTree% S18.output.hard.b⟩
theorem cols19_ok : Represents cols19 S18.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols20 : Columns := ⟨jointWordTree% S19.output.up₀, jointWordTree% S19.output.hard.a,
  jointWordTree% S19.output.hard.b⟩
theorem cols20_ok : Represents cols20 S19.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols21 : Columns := ⟨jointWordTree% S20.output.up₀, jointWordTree% S20.output.hard.a,
  jointWordTree% S20.output.hard.b⟩
theorem cols21_ok : Represents cols21 S20.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols22 : Columns := ⟨jointWordTree% S21.output.up₀, jointWordTree% S21.output.hard.a,
  jointWordTree% S21.output.hard.b⟩
theorem cols22_ok : Represents cols22 S21.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols23 : Columns := ⟨jointWordTree% S22.output.up₀, jointWordTree% S22.output.hard.a,
  jointWordTree% S22.output.hard.b⟩
theorem cols23_ok : Represents cols23 S22.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols24 : Columns := ⟨jointWordTree% S23.output.up₀, jointWordTree% S23.output.hard.a,
  jointWordTree% S23.output.hard.b⟩
theorem cols24_ok : Represents cols24 S23.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols25 : Columns := ⟨jointWordTree% S24.output.up₀, jointWordTree% S24.output.hard.a,
  jointWordTree% S24.output.hard.b⟩
theorem cols25_ok : Represents cols25 S24.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols26 : Columns := ⟨jointWordTree% S25.output.up₀, jointWordTree% S25.output.hard.a,
  jointWordTree% S25.output.hard.b⟩
theorem cols26_ok : Represents cols26 S25.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols27 : Columns := ⟨jointWordTree% S26.output.up₀, jointWordTree% S26.output.hard.a,
  jointWordTree% S26.output.hard.b⟩
theorem cols27_ok : Represents cols27 S26.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols28 : Columns := ⟨jointWordTree% S27.output.up₀, jointWordTree% S27.output.hard.a,
  jointWordTree% S27.output.hard.b⟩
theorem cols28_ok : Represents cols28 S27.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols29 : Columns := ⟨jointWordTree% S28.output.up₀, jointWordTree% S28.output.hard.a,
  jointWordTree% S28.output.hard.b⟩
theorem cols29_ok : Represents cols29 S28.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols30 : Columns := ⟨jointWordTree% S29.output.up₀, jointWordTree% S29.output.hard.a,
  jointWordTree% S29.output.hard.b⟩
theorem cols30_ok : Represents cols30 S29.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols31 : Columns := ⟨jointWordTree% S30.output.up₀, jointWordTree% S30.output.hard.a,
  jointWordTree% S30.output.hard.b⟩
theorem cols31_ok : Represents cols31 S30.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
