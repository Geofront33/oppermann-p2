module

public import LegendreP2.JointRefinedSteps21
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols336 : Columns := ⟨jointWordTree% anchor336.up₀, jointWordTree% anchor336.hard.a,
  jointWordTree% anchor336.hard.b⟩
theorem cols336_ok : Represents cols336 anchor336 := ⟨rfl,rfl,rfl⟩

noncomputable def cols337 : Columns := ⟨jointWordTree% S336.output.up₀, jointWordTree% S336.output.hard.a,
  jointWordTree% S336.output.hard.b⟩
theorem cols337_ok : Represents cols337 S336.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols338 : Columns := ⟨jointWordTree% S337.output.up₀, jointWordTree% S337.output.hard.a,
  jointWordTree% S337.output.hard.b⟩
theorem cols338_ok : Represents cols338 S337.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols339 : Columns := ⟨jointWordTree% S338.output.up₀, jointWordTree% S338.output.hard.a,
  jointWordTree% S338.output.hard.b⟩
theorem cols339_ok : Represents cols339 S338.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols340 : Columns := ⟨jointWordTree% S339.output.up₀, jointWordTree% S339.output.hard.a,
  jointWordTree% S339.output.hard.b⟩
theorem cols340_ok : Represents cols340 S339.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols341 : Columns := ⟨jointWordTree% S340.output.up₀, jointWordTree% S340.output.hard.a,
  jointWordTree% S340.output.hard.b⟩
theorem cols341_ok : Represents cols341 S340.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols342 : Columns := ⟨jointWordTree% S341.output.up₀, jointWordTree% S341.output.hard.a,
  jointWordTree% S341.output.hard.b⟩
theorem cols342_ok : Represents cols342 S341.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols343 : Columns := ⟨jointWordTree% S342.output.up₀, jointWordTree% S342.output.hard.a,
  jointWordTree% S342.output.hard.b⟩
theorem cols343_ok : Represents cols343 S342.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols344 : Columns := ⟨jointWordTree% S343.output.up₀, jointWordTree% S343.output.hard.a,
  jointWordTree% S343.output.hard.b⟩
theorem cols344_ok : Represents cols344 S343.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols345 : Columns := ⟨jointWordTree% S344.output.up₀, jointWordTree% S344.output.hard.a,
  jointWordTree% S344.output.hard.b⟩
theorem cols345_ok : Represents cols345 S344.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols346 : Columns := ⟨jointWordTree% S345.output.up₀, jointWordTree% S345.output.hard.a,
  jointWordTree% S345.output.hard.b⟩
theorem cols346_ok : Represents cols346 S345.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols347 : Columns := ⟨jointWordTree% S346.output.up₀, jointWordTree% S346.output.hard.a,
  jointWordTree% S346.output.hard.b⟩
theorem cols347_ok : Represents cols347 S346.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols348 : Columns := ⟨jointWordTree% S347.output.up₀, jointWordTree% S347.output.hard.a,
  jointWordTree% S347.output.hard.b⟩
theorem cols348_ok : Represents cols348 S347.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols349 : Columns := ⟨jointWordTree% S348.output.up₀, jointWordTree% S348.output.hard.a,
  jointWordTree% S348.output.hard.b⟩
theorem cols349_ok : Represents cols349 S348.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols350 : Columns := ⟨jointWordTree% S349.output.up₀, jointWordTree% S349.output.hard.a,
  jointWordTree% S349.output.hard.b⟩
theorem cols350_ok : Represents cols350 S349.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols351 : Columns := ⟨jointWordTree% S350.output.up₀, jointWordTree% S350.output.hard.a,
  jointWordTree% S350.output.hard.b⟩
theorem cols351_ok : Represents cols351 S350.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
