module

public import LegendreP2.JointRefinedSteps14
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols224 : Columns := ⟨jointWordTree% anchor224.up₀, jointWordTree% anchor224.hard.a,
  jointWordTree% anchor224.hard.b⟩
theorem cols224_ok : Represents cols224 anchor224 := ⟨rfl,rfl,rfl⟩

noncomputable def cols225 : Columns := ⟨jointWordTree% S224.output.up₀, jointWordTree% S224.output.hard.a,
  jointWordTree% S224.output.hard.b⟩
theorem cols225_ok : Represents cols225 S224.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols226 : Columns := ⟨jointWordTree% S225.output.up₀, jointWordTree% S225.output.hard.a,
  jointWordTree% S225.output.hard.b⟩
theorem cols226_ok : Represents cols226 S225.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols227 : Columns := ⟨jointWordTree% S226.output.up₀, jointWordTree% S226.output.hard.a,
  jointWordTree% S226.output.hard.b⟩
theorem cols227_ok : Represents cols227 S226.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols228 : Columns := ⟨jointWordTree% S227.output.up₀, jointWordTree% S227.output.hard.a,
  jointWordTree% S227.output.hard.b⟩
theorem cols228_ok : Represents cols228 S227.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols229 : Columns := ⟨jointWordTree% S228.output.up₀, jointWordTree% S228.output.hard.a,
  jointWordTree% S228.output.hard.b⟩
theorem cols229_ok : Represents cols229 S228.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols230 : Columns := ⟨jointWordTree% S229.output.up₀, jointWordTree% S229.output.hard.a,
  jointWordTree% S229.output.hard.b⟩
theorem cols230_ok : Represents cols230 S229.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols231 : Columns := ⟨jointWordTree% S230.output.up₀, jointWordTree% S230.output.hard.a,
  jointWordTree% S230.output.hard.b⟩
theorem cols231_ok : Represents cols231 S230.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols232 : Columns := ⟨jointWordTree% S231.output.up₀, jointWordTree% S231.output.hard.a,
  jointWordTree% S231.output.hard.b⟩
theorem cols232_ok : Represents cols232 S231.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols233 : Columns := ⟨jointWordTree% S232.output.up₀, jointWordTree% S232.output.hard.a,
  jointWordTree% S232.output.hard.b⟩
theorem cols233_ok : Represents cols233 S232.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols234 : Columns := ⟨jointWordTree% S233.output.up₀, jointWordTree% S233.output.hard.a,
  jointWordTree% S233.output.hard.b⟩
theorem cols234_ok : Represents cols234 S233.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols235 : Columns := ⟨jointWordTree% S234.output.up₀, jointWordTree% S234.output.hard.a,
  jointWordTree% S234.output.hard.b⟩
theorem cols235_ok : Represents cols235 S234.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols236 : Columns := ⟨jointWordTree% S235.output.up₀, jointWordTree% S235.output.hard.a,
  jointWordTree% S235.output.hard.b⟩
theorem cols236_ok : Represents cols236 S235.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols237 : Columns := ⟨jointWordTree% S236.output.up₀, jointWordTree% S236.output.hard.a,
  jointWordTree% S236.output.hard.b⟩
theorem cols237_ok : Represents cols237 S236.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols238 : Columns := ⟨jointWordTree% S237.output.up₀, jointWordTree% S237.output.hard.a,
  jointWordTree% S237.output.hard.b⟩
theorem cols238_ok : Represents cols238 S237.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols239 : Columns := ⟨jointWordTree% S238.output.up₀, jointWordTree% S238.output.hard.a,
  jointWordTree% S238.output.hard.b⟩
theorem cols239_ok : Represents cols239 S238.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
