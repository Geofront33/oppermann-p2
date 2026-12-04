module

public import LegendreP2.JointRefinedSteps23
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols368 : Columns := ⟨jointWordTree% anchor368.up₀, jointWordTree% anchor368.hard.a,
  jointWordTree% anchor368.hard.b⟩
theorem cols368_ok : Represents cols368 anchor368 := ⟨rfl,rfl,rfl⟩

noncomputable def cols369 : Columns := ⟨jointWordTree% S368.output.up₀, jointWordTree% S368.output.hard.a,
  jointWordTree% S368.output.hard.b⟩
theorem cols369_ok : Represents cols369 S368.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols370 : Columns := ⟨jointWordTree% S369.output.up₀, jointWordTree% S369.output.hard.a,
  jointWordTree% S369.output.hard.b⟩
theorem cols370_ok : Represents cols370 S369.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols371 : Columns := ⟨jointWordTree% S370.output.up₀, jointWordTree% S370.output.hard.a,
  jointWordTree% S370.output.hard.b⟩
theorem cols371_ok : Represents cols371 S370.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols372 : Columns := ⟨jointWordTree% S371.output.up₀, jointWordTree% S371.output.hard.a,
  jointWordTree% S371.output.hard.b⟩
theorem cols372_ok : Represents cols372 S371.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols373 : Columns := ⟨jointWordTree% S372.output.up₀, jointWordTree% S372.output.hard.a,
  jointWordTree% S372.output.hard.b⟩
theorem cols373_ok : Represents cols373 S372.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols374 : Columns := ⟨jointWordTree% S373.output.up₀, jointWordTree% S373.output.hard.a,
  jointWordTree% S373.output.hard.b⟩
theorem cols374_ok : Represents cols374 S373.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols375 : Columns := ⟨jointWordTree% S374.output.up₀, jointWordTree% S374.output.hard.a,
  jointWordTree% S374.output.hard.b⟩
theorem cols375_ok : Represents cols375 S374.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols376 : Columns := ⟨jointWordTree% S375.output.up₀, jointWordTree% S375.output.hard.a,
  jointWordTree% S375.output.hard.b⟩
theorem cols376_ok : Represents cols376 S375.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols377 : Columns := ⟨jointWordTree% S376.output.up₀, jointWordTree% S376.output.hard.a,
  jointWordTree% S376.output.hard.b⟩
theorem cols377_ok : Represents cols377 S376.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols378 : Columns := ⟨jointWordTree% S377.output.up₀, jointWordTree% S377.output.hard.a,
  jointWordTree% S377.output.hard.b⟩
theorem cols378_ok : Represents cols378 S377.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols379 : Columns := ⟨jointWordTree% S378.output.up₀, jointWordTree% S378.output.hard.a,
  jointWordTree% S378.output.hard.b⟩
theorem cols379_ok : Represents cols379 S378.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols380 : Columns := ⟨jointWordTree% S379.output.up₀, jointWordTree% S379.output.hard.a,
  jointWordTree% S379.output.hard.b⟩
theorem cols380_ok : Represents cols380 S379.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols381 : Columns := ⟨jointWordTree% S380.output.up₀, jointWordTree% S380.output.hard.a,
  jointWordTree% S380.output.hard.b⟩
theorem cols381_ok : Represents cols381 S380.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols382 : Columns := ⟨jointWordTree% S381.output.up₀, jointWordTree% S381.output.hard.a,
  jointWordTree% S381.output.hard.b⟩
theorem cols382_ok : Represents cols382 S381.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols383 : Columns := ⟨jointWordTree% S382.output.up₀, jointWordTree% S382.output.hard.a,
  jointWordTree% S382.output.hard.b⟩
theorem cols383_ok : Represents cols383 S382.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
