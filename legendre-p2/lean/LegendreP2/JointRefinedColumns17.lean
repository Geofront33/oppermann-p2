module

public import LegendreP2.JointRefinedSteps17
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols272 : Columns := ⟨jointWordTree% anchor272.up₀, jointWordTree% anchor272.hard.a,
  jointWordTree% anchor272.hard.b⟩
theorem cols272_ok : Represents cols272 anchor272 := ⟨rfl,rfl,rfl⟩

noncomputable def cols273 : Columns := ⟨jointWordTree% S272.output.up₀, jointWordTree% S272.output.hard.a,
  jointWordTree% S272.output.hard.b⟩
theorem cols273_ok : Represents cols273 S272.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols274 : Columns := ⟨jointWordTree% S273.output.up₀, jointWordTree% S273.output.hard.a,
  jointWordTree% S273.output.hard.b⟩
theorem cols274_ok : Represents cols274 S273.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols275 : Columns := ⟨jointWordTree% S274.output.up₀, jointWordTree% S274.output.hard.a,
  jointWordTree% S274.output.hard.b⟩
theorem cols275_ok : Represents cols275 S274.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols276 : Columns := ⟨jointWordTree% S275.output.up₀, jointWordTree% S275.output.hard.a,
  jointWordTree% S275.output.hard.b⟩
theorem cols276_ok : Represents cols276 S275.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols277 : Columns := ⟨jointWordTree% S276.output.up₀, jointWordTree% S276.output.hard.a,
  jointWordTree% S276.output.hard.b⟩
theorem cols277_ok : Represents cols277 S276.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols278 : Columns := ⟨jointWordTree% S277.output.up₀, jointWordTree% S277.output.hard.a,
  jointWordTree% S277.output.hard.b⟩
theorem cols278_ok : Represents cols278 S277.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols279 : Columns := ⟨jointWordTree% S278.output.up₀, jointWordTree% S278.output.hard.a,
  jointWordTree% S278.output.hard.b⟩
theorem cols279_ok : Represents cols279 S278.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols280 : Columns := ⟨jointWordTree% S279.output.up₀, jointWordTree% S279.output.hard.a,
  jointWordTree% S279.output.hard.b⟩
theorem cols280_ok : Represents cols280 S279.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols281 : Columns := ⟨jointWordTree% S280.output.up₀, jointWordTree% S280.output.hard.a,
  jointWordTree% S280.output.hard.b⟩
theorem cols281_ok : Represents cols281 S280.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols282 : Columns := ⟨jointWordTree% S281.output.up₀, jointWordTree% S281.output.hard.a,
  jointWordTree% S281.output.hard.b⟩
theorem cols282_ok : Represents cols282 S281.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols283 : Columns := ⟨jointWordTree% S282.output.up₀, jointWordTree% S282.output.hard.a,
  jointWordTree% S282.output.hard.b⟩
theorem cols283_ok : Represents cols283 S282.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols284 : Columns := ⟨jointWordTree% S283.output.up₀, jointWordTree% S283.output.hard.a,
  jointWordTree% S283.output.hard.b⟩
theorem cols284_ok : Represents cols284 S283.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols285 : Columns := ⟨jointWordTree% S284.output.up₀, jointWordTree% S284.output.hard.a,
  jointWordTree% S284.output.hard.b⟩
theorem cols285_ok : Represents cols285 S284.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols286 : Columns := ⟨jointWordTree% S285.output.up₀, jointWordTree% S285.output.hard.a,
  jointWordTree% S285.output.hard.b⟩
theorem cols286_ok : Represents cols286 S285.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols287 : Columns := ⟨jointWordTree% S286.output.up₀, jointWordTree% S286.output.hard.a,
  jointWordTree% S286.output.hard.b⟩
theorem cols287_ok : Represents cols287 S286.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
