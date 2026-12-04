module

public import LegendreP2.JointRefinedSteps03
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols48 : Columns := ⟨jointWordTree% anchor48.up₀, jointWordTree% anchor48.hard.a,
  jointWordTree% anchor48.hard.b⟩
theorem cols48_ok : Represents cols48 anchor48 := ⟨rfl,rfl,rfl⟩

noncomputable def cols49 : Columns := ⟨jointWordTree% S48.output.up₀, jointWordTree% S48.output.hard.a,
  jointWordTree% S48.output.hard.b⟩
theorem cols49_ok : Represents cols49 S48.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols50 : Columns := ⟨jointWordTree% S49.output.up₀, jointWordTree% S49.output.hard.a,
  jointWordTree% S49.output.hard.b⟩
theorem cols50_ok : Represents cols50 S49.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols51 : Columns := ⟨jointWordTree% S50.output.up₀, jointWordTree% S50.output.hard.a,
  jointWordTree% S50.output.hard.b⟩
theorem cols51_ok : Represents cols51 S50.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols52 : Columns := ⟨jointWordTree% S51.output.up₀, jointWordTree% S51.output.hard.a,
  jointWordTree% S51.output.hard.b⟩
theorem cols52_ok : Represents cols52 S51.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols53 : Columns := ⟨jointWordTree% S52.output.up₀, jointWordTree% S52.output.hard.a,
  jointWordTree% S52.output.hard.b⟩
theorem cols53_ok : Represents cols53 S52.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols54 : Columns := ⟨jointWordTree% S53.output.up₀, jointWordTree% S53.output.hard.a,
  jointWordTree% S53.output.hard.b⟩
theorem cols54_ok : Represents cols54 S53.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols55 : Columns := ⟨jointWordTree% S54.output.up₀, jointWordTree% S54.output.hard.a,
  jointWordTree% S54.output.hard.b⟩
theorem cols55_ok : Represents cols55 S54.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols56 : Columns := ⟨jointWordTree% S55.output.up₀, jointWordTree% S55.output.hard.a,
  jointWordTree% S55.output.hard.b⟩
theorem cols56_ok : Represents cols56 S55.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols57 : Columns := ⟨jointWordTree% S56.output.up₀, jointWordTree% S56.output.hard.a,
  jointWordTree% S56.output.hard.b⟩
theorem cols57_ok : Represents cols57 S56.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols58 : Columns := ⟨jointWordTree% S57.output.up₀, jointWordTree% S57.output.hard.a,
  jointWordTree% S57.output.hard.b⟩
theorem cols58_ok : Represents cols58 S57.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols59 : Columns := ⟨jointWordTree% S58.output.up₀, jointWordTree% S58.output.hard.a,
  jointWordTree% S58.output.hard.b⟩
theorem cols59_ok : Represents cols59 S58.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols60 : Columns := ⟨jointWordTree% S59.output.up₀, jointWordTree% S59.output.hard.a,
  jointWordTree% S59.output.hard.b⟩
theorem cols60_ok : Represents cols60 S59.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols61 : Columns := ⟨jointWordTree% S60.output.up₀, jointWordTree% S60.output.hard.a,
  jointWordTree% S60.output.hard.b⟩
theorem cols61_ok : Represents cols61 S60.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols62 : Columns := ⟨jointWordTree% S61.output.up₀, jointWordTree% S61.output.hard.a,
  jointWordTree% S61.output.hard.b⟩
theorem cols62_ok : Represents cols62 S61.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols63 : Columns := ⟨jointWordTree% S62.output.up₀, jointWordTree% S62.output.hard.a,
  jointWordTree% S62.output.hard.b⟩
theorem cols63_ok : Represents cols63 S62.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
