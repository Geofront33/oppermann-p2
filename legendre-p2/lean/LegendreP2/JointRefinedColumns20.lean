module

public import LegendreP2.JointRefinedSteps20
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols320 : Columns := ⟨jointWordTree% anchor320.up₀, jointWordTree% anchor320.hard.a,
  jointWordTree% anchor320.hard.b⟩
theorem cols320_ok : Represents cols320 anchor320 := ⟨rfl,rfl,rfl⟩

noncomputable def cols321 : Columns := ⟨jointWordTree% S320.output.up₀, jointWordTree% S320.output.hard.a,
  jointWordTree% S320.output.hard.b⟩
theorem cols321_ok : Represents cols321 S320.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols322 : Columns := ⟨jointWordTree% S321.output.up₀, jointWordTree% S321.output.hard.a,
  jointWordTree% S321.output.hard.b⟩
theorem cols322_ok : Represents cols322 S321.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols323 : Columns := ⟨jointWordTree% S322.output.up₀, jointWordTree% S322.output.hard.a,
  jointWordTree% S322.output.hard.b⟩
theorem cols323_ok : Represents cols323 S322.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols324 : Columns := ⟨jointWordTree% S323.output.up₀, jointWordTree% S323.output.hard.a,
  jointWordTree% S323.output.hard.b⟩
theorem cols324_ok : Represents cols324 S323.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols325 : Columns := ⟨jointWordTree% S324.output.up₀, jointWordTree% S324.output.hard.a,
  jointWordTree% S324.output.hard.b⟩
theorem cols325_ok : Represents cols325 S324.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols326 : Columns := ⟨jointWordTree% S325.output.up₀, jointWordTree% S325.output.hard.a,
  jointWordTree% S325.output.hard.b⟩
theorem cols326_ok : Represents cols326 S325.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols327 : Columns := ⟨jointWordTree% S326.output.up₀, jointWordTree% S326.output.hard.a,
  jointWordTree% S326.output.hard.b⟩
theorem cols327_ok : Represents cols327 S326.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols328 : Columns := ⟨jointWordTree% S327.output.up₀, jointWordTree% S327.output.hard.a,
  jointWordTree% S327.output.hard.b⟩
theorem cols328_ok : Represents cols328 S327.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols329 : Columns := ⟨jointWordTree% S328.output.up₀, jointWordTree% S328.output.hard.a,
  jointWordTree% S328.output.hard.b⟩
theorem cols329_ok : Represents cols329 S328.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols330 : Columns := ⟨jointWordTree% S329.output.up₀, jointWordTree% S329.output.hard.a,
  jointWordTree% S329.output.hard.b⟩
theorem cols330_ok : Represents cols330 S329.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols331 : Columns := ⟨jointWordTree% S330.output.up₀, jointWordTree% S330.output.hard.a,
  jointWordTree% S330.output.hard.b⟩
theorem cols331_ok : Represents cols331 S330.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols332 : Columns := ⟨jointWordTree% S331.output.up₀, jointWordTree% S331.output.hard.a,
  jointWordTree% S331.output.hard.b⟩
theorem cols332_ok : Represents cols332 S331.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols333 : Columns := ⟨jointWordTree% S332.output.up₀, jointWordTree% S332.output.hard.a,
  jointWordTree% S332.output.hard.b⟩
theorem cols333_ok : Represents cols333 S332.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols334 : Columns := ⟨jointWordTree% S333.output.up₀, jointWordTree% S333.output.hard.a,
  jointWordTree% S333.output.hard.b⟩
theorem cols334_ok : Represents cols334 S333.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols335 : Columns := ⟨jointWordTree% S334.output.up₀, jointWordTree% S334.output.hard.a,
  jointWordTree% S334.output.hard.b⟩
theorem cols335_ok : Represents cols335 S334.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
