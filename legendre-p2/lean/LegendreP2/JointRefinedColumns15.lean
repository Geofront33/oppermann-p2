module

public import LegendreP2.JointRefinedSteps15
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols240 : Columns := ⟨jointWordTree% anchor240.up₀, jointWordTree% anchor240.hard.a,
  jointWordTree% anchor240.hard.b⟩
theorem cols240_ok : Represents cols240 anchor240 := ⟨rfl,rfl,rfl⟩

noncomputable def cols241 : Columns := ⟨jointWordTree% S240.output.up₀, jointWordTree% S240.output.hard.a,
  jointWordTree% S240.output.hard.b⟩
theorem cols241_ok : Represents cols241 S240.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols242 : Columns := ⟨jointWordTree% S241.output.up₀, jointWordTree% S241.output.hard.a,
  jointWordTree% S241.output.hard.b⟩
theorem cols242_ok : Represents cols242 S241.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols243 : Columns := ⟨jointWordTree% S242.output.up₀, jointWordTree% S242.output.hard.a,
  jointWordTree% S242.output.hard.b⟩
theorem cols243_ok : Represents cols243 S242.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols244 : Columns := ⟨jointWordTree% S243.output.up₀, jointWordTree% S243.output.hard.a,
  jointWordTree% S243.output.hard.b⟩
theorem cols244_ok : Represents cols244 S243.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols245 : Columns := ⟨jointWordTree% S244.output.up₀, jointWordTree% S244.output.hard.a,
  jointWordTree% S244.output.hard.b⟩
theorem cols245_ok : Represents cols245 S244.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols246 : Columns := ⟨jointWordTree% S245.output.up₀, jointWordTree% S245.output.hard.a,
  jointWordTree% S245.output.hard.b⟩
theorem cols246_ok : Represents cols246 S245.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols247 : Columns := ⟨jointWordTree% S246.output.up₀, jointWordTree% S246.output.hard.a,
  jointWordTree% S246.output.hard.b⟩
theorem cols247_ok : Represents cols247 S246.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols248 : Columns := ⟨jointWordTree% S247.output.up₀, jointWordTree% S247.output.hard.a,
  jointWordTree% S247.output.hard.b⟩
theorem cols248_ok : Represents cols248 S247.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols249 : Columns := ⟨jointWordTree% S248.output.up₀, jointWordTree% S248.output.hard.a,
  jointWordTree% S248.output.hard.b⟩
theorem cols249_ok : Represents cols249 S248.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols250 : Columns := ⟨jointWordTree% S249.output.up₀, jointWordTree% S249.output.hard.a,
  jointWordTree% S249.output.hard.b⟩
theorem cols250_ok : Represents cols250 S249.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols251 : Columns := ⟨jointWordTree% S250.output.up₀, jointWordTree% S250.output.hard.a,
  jointWordTree% S250.output.hard.b⟩
theorem cols251_ok : Represents cols251 S250.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols252 : Columns := ⟨jointWordTree% S251.output.up₀, jointWordTree% S251.output.hard.a,
  jointWordTree% S251.output.hard.b⟩
theorem cols252_ok : Represents cols252 S251.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols253 : Columns := ⟨jointWordTree% S252.output.up₀, jointWordTree% S252.output.hard.a,
  jointWordTree% S252.output.hard.b⟩
theorem cols253_ok : Represents cols253 S252.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols254 : Columns := ⟨jointWordTree% S253.output.up₀, jointWordTree% S253.output.hard.a,
  jointWordTree% S253.output.hard.b⟩
theorem cols254_ok : Represents cols254 S253.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols255 : Columns := ⟨jointWordTree% S254.output.up₀, jointWordTree% S254.output.hard.a,
  jointWordTree% S254.output.hard.b⟩
theorem cols255_ok : Represents cols255 S254.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
