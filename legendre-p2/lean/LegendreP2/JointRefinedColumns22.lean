module

public import LegendreP2.JointRefinedSteps22
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols352 : Columns := ⟨jointWordTree% anchor352.up₀, jointWordTree% anchor352.hard.a,
  jointWordTree% anchor352.hard.b⟩
theorem cols352_ok : Represents cols352 anchor352 := ⟨rfl,rfl,rfl⟩

noncomputable def cols353 : Columns := ⟨jointWordTree% S352.output.up₀, jointWordTree% S352.output.hard.a,
  jointWordTree% S352.output.hard.b⟩
theorem cols353_ok : Represents cols353 S352.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols354 : Columns := ⟨jointWordTree% S353.output.up₀, jointWordTree% S353.output.hard.a,
  jointWordTree% S353.output.hard.b⟩
theorem cols354_ok : Represents cols354 S353.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols355 : Columns := ⟨jointWordTree% S354.output.up₀, jointWordTree% S354.output.hard.a,
  jointWordTree% S354.output.hard.b⟩
theorem cols355_ok : Represents cols355 S354.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols356 : Columns := ⟨jointWordTree% S355.output.up₀, jointWordTree% S355.output.hard.a,
  jointWordTree% S355.output.hard.b⟩
theorem cols356_ok : Represents cols356 S355.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols357 : Columns := ⟨jointWordTree% S356.output.up₀, jointWordTree% S356.output.hard.a,
  jointWordTree% S356.output.hard.b⟩
theorem cols357_ok : Represents cols357 S356.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols358 : Columns := ⟨jointWordTree% S357.output.up₀, jointWordTree% S357.output.hard.a,
  jointWordTree% S357.output.hard.b⟩
theorem cols358_ok : Represents cols358 S357.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols359 : Columns := ⟨jointWordTree% S358.output.up₀, jointWordTree% S358.output.hard.a,
  jointWordTree% S358.output.hard.b⟩
theorem cols359_ok : Represents cols359 S358.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols360 : Columns := ⟨jointWordTree% S359.output.up₀, jointWordTree% S359.output.hard.a,
  jointWordTree% S359.output.hard.b⟩
theorem cols360_ok : Represents cols360 S359.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols361 : Columns := ⟨jointWordTree% S360.output.up₀, jointWordTree% S360.output.hard.a,
  jointWordTree% S360.output.hard.b⟩
theorem cols361_ok : Represents cols361 S360.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols362 : Columns := ⟨jointWordTree% S361.output.up₀, jointWordTree% S361.output.hard.a,
  jointWordTree% S361.output.hard.b⟩
theorem cols362_ok : Represents cols362 S361.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols363 : Columns := ⟨jointWordTree% S362.output.up₀, jointWordTree% S362.output.hard.a,
  jointWordTree% S362.output.hard.b⟩
theorem cols363_ok : Represents cols363 S362.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols364 : Columns := ⟨jointWordTree% S363.output.up₀, jointWordTree% S363.output.hard.a,
  jointWordTree% S363.output.hard.b⟩
theorem cols364_ok : Represents cols364 S363.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols365 : Columns := ⟨jointWordTree% S364.output.up₀, jointWordTree% S364.output.hard.a,
  jointWordTree% S364.output.hard.b⟩
theorem cols365_ok : Represents cols365 S364.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols366 : Columns := ⟨jointWordTree% S365.output.up₀, jointWordTree% S365.output.hard.a,
  jointWordTree% S365.output.hard.b⟩
theorem cols366_ok : Represents cols366 S365.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols367 : Columns := ⟨jointWordTree% S366.output.up₀, jointWordTree% S366.output.hard.a,
  jointWordTree% S366.output.hard.b⟩
theorem cols367_ok : Represents cols367 S366.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
