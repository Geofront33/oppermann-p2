module

public import LegendreP2.JointRefinedSteps18
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols288 : Columns := ⟨jointWordTree% anchor288.up₀, jointWordTree% anchor288.hard.a,
  jointWordTree% anchor288.hard.b⟩
theorem cols288_ok : Represents cols288 anchor288 := ⟨rfl,rfl,rfl⟩

noncomputable def cols289 : Columns := ⟨jointWordTree% S288.output.up₀, jointWordTree% S288.output.hard.a,
  jointWordTree% S288.output.hard.b⟩
theorem cols289_ok : Represents cols289 S288.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols290 : Columns := ⟨jointWordTree% S289.output.up₀, jointWordTree% S289.output.hard.a,
  jointWordTree% S289.output.hard.b⟩
theorem cols290_ok : Represents cols290 S289.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols291 : Columns := ⟨jointWordTree% S290.output.up₀, jointWordTree% S290.output.hard.a,
  jointWordTree% S290.output.hard.b⟩
theorem cols291_ok : Represents cols291 S290.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols292 : Columns := ⟨jointWordTree% S291.output.up₀, jointWordTree% S291.output.hard.a,
  jointWordTree% S291.output.hard.b⟩
theorem cols292_ok : Represents cols292 S291.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols293 : Columns := ⟨jointWordTree% S292.output.up₀, jointWordTree% S292.output.hard.a,
  jointWordTree% S292.output.hard.b⟩
theorem cols293_ok : Represents cols293 S292.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols294 : Columns := ⟨jointWordTree% S293.output.up₀, jointWordTree% S293.output.hard.a,
  jointWordTree% S293.output.hard.b⟩
theorem cols294_ok : Represents cols294 S293.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols295 : Columns := ⟨jointWordTree% S294.output.up₀, jointWordTree% S294.output.hard.a,
  jointWordTree% S294.output.hard.b⟩
theorem cols295_ok : Represents cols295 S294.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols296 : Columns := ⟨jointWordTree% S295.output.up₀, jointWordTree% S295.output.hard.a,
  jointWordTree% S295.output.hard.b⟩
theorem cols296_ok : Represents cols296 S295.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols297 : Columns := ⟨jointWordTree% S296.output.up₀, jointWordTree% S296.output.hard.a,
  jointWordTree% S296.output.hard.b⟩
theorem cols297_ok : Represents cols297 S296.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols298 : Columns := ⟨jointWordTree% S297.output.up₀, jointWordTree% S297.output.hard.a,
  jointWordTree% S297.output.hard.b⟩
theorem cols298_ok : Represents cols298 S297.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols299 : Columns := ⟨jointWordTree% S298.output.up₀, jointWordTree% S298.output.hard.a,
  jointWordTree% S298.output.hard.b⟩
theorem cols299_ok : Represents cols299 S298.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols300 : Columns := ⟨jointWordTree% S299.output.up₀, jointWordTree% S299.output.hard.a,
  jointWordTree% S299.output.hard.b⟩
theorem cols300_ok : Represents cols300 S299.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols301 : Columns := ⟨jointWordTree% S300.output.up₀, jointWordTree% S300.output.hard.a,
  jointWordTree% S300.output.hard.b⟩
theorem cols301_ok : Represents cols301 S300.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols302 : Columns := ⟨jointWordTree% S301.output.up₀, jointWordTree% S301.output.hard.a,
  jointWordTree% S301.output.hard.b⟩
theorem cols302_ok : Represents cols302 S301.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols303 : Columns := ⟨jointWordTree% S302.output.up₀, jointWordTree% S302.output.hard.a,
  jointWordTree% S302.output.hard.b⟩
theorem cols303_ok : Represents cols303 S302.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
