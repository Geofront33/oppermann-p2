module

public import LegendreP2.JointRefinedSteps05
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols80 : Columns := ⟨jointWordTree% anchor80.up₀, jointWordTree% anchor80.hard.a,
  jointWordTree% anchor80.hard.b⟩
theorem cols80_ok : Represents cols80 anchor80 := ⟨rfl,rfl,rfl⟩

noncomputable def cols81 : Columns := ⟨jointWordTree% S80.output.up₀, jointWordTree% S80.output.hard.a,
  jointWordTree% S80.output.hard.b⟩
theorem cols81_ok : Represents cols81 S80.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols82 : Columns := ⟨jointWordTree% S81.output.up₀, jointWordTree% S81.output.hard.a,
  jointWordTree% S81.output.hard.b⟩
theorem cols82_ok : Represents cols82 S81.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols83 : Columns := ⟨jointWordTree% S82.output.up₀, jointWordTree% S82.output.hard.a,
  jointWordTree% S82.output.hard.b⟩
theorem cols83_ok : Represents cols83 S82.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols84 : Columns := ⟨jointWordTree% S83.output.up₀, jointWordTree% S83.output.hard.a,
  jointWordTree% S83.output.hard.b⟩
theorem cols84_ok : Represents cols84 S83.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols85 : Columns := ⟨jointWordTree% S84.output.up₀, jointWordTree% S84.output.hard.a,
  jointWordTree% S84.output.hard.b⟩
theorem cols85_ok : Represents cols85 S84.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols86 : Columns := ⟨jointWordTree% S85.output.up₀, jointWordTree% S85.output.hard.a,
  jointWordTree% S85.output.hard.b⟩
theorem cols86_ok : Represents cols86 S85.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols87 : Columns := ⟨jointWordTree% S86.output.up₀, jointWordTree% S86.output.hard.a,
  jointWordTree% S86.output.hard.b⟩
theorem cols87_ok : Represents cols87 S86.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols88 : Columns := ⟨jointWordTree% S87.output.up₀, jointWordTree% S87.output.hard.a,
  jointWordTree% S87.output.hard.b⟩
theorem cols88_ok : Represents cols88 S87.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols89 : Columns := ⟨jointWordTree% S88.output.up₀, jointWordTree% S88.output.hard.a,
  jointWordTree% S88.output.hard.b⟩
theorem cols89_ok : Represents cols89 S88.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols90 : Columns := ⟨jointWordTree% S89.output.up₀, jointWordTree% S89.output.hard.a,
  jointWordTree% S89.output.hard.b⟩
theorem cols90_ok : Represents cols90 S89.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols91 : Columns := ⟨jointWordTree% S90.output.up₀, jointWordTree% S90.output.hard.a,
  jointWordTree% S90.output.hard.b⟩
theorem cols91_ok : Represents cols91 S90.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols92 : Columns := ⟨jointWordTree% S91.output.up₀, jointWordTree% S91.output.hard.a,
  jointWordTree% S91.output.hard.b⟩
theorem cols92_ok : Represents cols92 S91.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols93 : Columns := ⟨jointWordTree% S92.output.up₀, jointWordTree% S92.output.hard.a,
  jointWordTree% S92.output.hard.b⟩
theorem cols93_ok : Represents cols93 S92.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols94 : Columns := ⟨jointWordTree% S93.output.up₀, jointWordTree% S93.output.hard.a,
  jointWordTree% S93.output.hard.b⟩
theorem cols94_ok : Represents cols94 S93.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols95 : Columns := ⟨jointWordTree% S94.output.up₀, jointWordTree% S94.output.hard.a,
  jointWordTree% S94.output.hard.b⟩
theorem cols95_ok : Represents cols95 S94.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
