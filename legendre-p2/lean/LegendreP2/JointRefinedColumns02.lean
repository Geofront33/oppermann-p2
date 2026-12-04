module

public import LegendreP2.JointRefinedSteps02
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols32 : Columns := ⟨jointWordTree% anchor32.up₀, jointWordTree% anchor32.hard.a,
  jointWordTree% anchor32.hard.b⟩
theorem cols32_ok : Represents cols32 anchor32 := ⟨rfl,rfl,rfl⟩

noncomputable def cols33 : Columns := ⟨jointWordTree% S32.output.up₀, jointWordTree% S32.output.hard.a,
  jointWordTree% S32.output.hard.b⟩
theorem cols33_ok : Represents cols33 S32.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols34 : Columns := ⟨jointWordTree% S33.output.up₀, jointWordTree% S33.output.hard.a,
  jointWordTree% S33.output.hard.b⟩
theorem cols34_ok : Represents cols34 S33.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols35 : Columns := ⟨jointWordTree% S34.output.up₀, jointWordTree% S34.output.hard.a,
  jointWordTree% S34.output.hard.b⟩
theorem cols35_ok : Represents cols35 S34.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols36 : Columns := ⟨jointWordTree% S35.output.up₀, jointWordTree% S35.output.hard.a,
  jointWordTree% S35.output.hard.b⟩
theorem cols36_ok : Represents cols36 S35.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols37 : Columns := ⟨jointWordTree% S36.output.up₀, jointWordTree% S36.output.hard.a,
  jointWordTree% S36.output.hard.b⟩
theorem cols37_ok : Represents cols37 S36.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols38 : Columns := ⟨jointWordTree% S37.output.up₀, jointWordTree% S37.output.hard.a,
  jointWordTree% S37.output.hard.b⟩
theorem cols38_ok : Represents cols38 S37.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols39 : Columns := ⟨jointWordTree% S38.output.up₀, jointWordTree% S38.output.hard.a,
  jointWordTree% S38.output.hard.b⟩
theorem cols39_ok : Represents cols39 S38.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols40 : Columns := ⟨jointWordTree% S39.output.up₀, jointWordTree% S39.output.hard.a,
  jointWordTree% S39.output.hard.b⟩
theorem cols40_ok : Represents cols40 S39.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols41 : Columns := ⟨jointWordTree% S40.output.up₀, jointWordTree% S40.output.hard.a,
  jointWordTree% S40.output.hard.b⟩
theorem cols41_ok : Represents cols41 S40.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols42 : Columns := ⟨jointWordTree% S41.output.up₀, jointWordTree% S41.output.hard.a,
  jointWordTree% S41.output.hard.b⟩
theorem cols42_ok : Represents cols42 S41.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols43 : Columns := ⟨jointWordTree% S42.output.up₀, jointWordTree% S42.output.hard.a,
  jointWordTree% S42.output.hard.b⟩
theorem cols43_ok : Represents cols43 S42.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols44 : Columns := ⟨jointWordTree% S43.output.up₀, jointWordTree% S43.output.hard.a,
  jointWordTree% S43.output.hard.b⟩
theorem cols44_ok : Represents cols44 S43.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols45 : Columns := ⟨jointWordTree% S44.output.up₀, jointWordTree% S44.output.hard.a,
  jointWordTree% S44.output.hard.b⟩
theorem cols45_ok : Represents cols45 S44.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols46 : Columns := ⟨jointWordTree% S45.output.up₀, jointWordTree% S45.output.hard.a,
  jointWordTree% S45.output.hard.b⟩
theorem cols46_ok : Represents cols46 S45.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols47 : Columns := ⟨jointWordTree% S46.output.up₀, jointWordTree% S46.output.hard.a,
  jointWordTree% S46.output.hard.b⟩
theorem cols47_ok : Represents cols47 S46.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
