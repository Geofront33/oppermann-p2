module

public import LegendreP2.JointRefinedSteps09
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols144 : Columns := ⟨jointWordTree% anchor144.up₀, jointWordTree% anchor144.hard.a,
  jointWordTree% anchor144.hard.b⟩
theorem cols144_ok : Represents cols144 anchor144 := ⟨rfl,rfl,rfl⟩

noncomputable def cols145 : Columns := ⟨jointWordTree% S144.output.up₀, jointWordTree% S144.output.hard.a,
  jointWordTree% S144.output.hard.b⟩
theorem cols145_ok : Represents cols145 S144.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols146 : Columns := ⟨jointWordTree% S145.output.up₀, jointWordTree% S145.output.hard.a,
  jointWordTree% S145.output.hard.b⟩
theorem cols146_ok : Represents cols146 S145.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols147 : Columns := ⟨jointWordTree% S146.output.up₀, jointWordTree% S146.output.hard.a,
  jointWordTree% S146.output.hard.b⟩
theorem cols147_ok : Represents cols147 S146.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols148 : Columns := ⟨jointWordTree% S147.output.up₀, jointWordTree% S147.output.hard.a,
  jointWordTree% S147.output.hard.b⟩
theorem cols148_ok : Represents cols148 S147.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols149 : Columns := ⟨jointWordTree% S148.output.up₀, jointWordTree% S148.output.hard.a,
  jointWordTree% S148.output.hard.b⟩
theorem cols149_ok : Represents cols149 S148.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols150 : Columns := ⟨jointWordTree% S149.output.up₀, jointWordTree% S149.output.hard.a,
  jointWordTree% S149.output.hard.b⟩
theorem cols150_ok : Represents cols150 S149.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols151 : Columns := ⟨jointWordTree% S150.output.up₀, jointWordTree% S150.output.hard.a,
  jointWordTree% S150.output.hard.b⟩
theorem cols151_ok : Represents cols151 S150.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols152 : Columns := ⟨jointWordTree% S151.output.up₀, jointWordTree% S151.output.hard.a,
  jointWordTree% S151.output.hard.b⟩
theorem cols152_ok : Represents cols152 S151.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols153 : Columns := ⟨jointWordTree% S152.output.up₀, jointWordTree% S152.output.hard.a,
  jointWordTree% S152.output.hard.b⟩
theorem cols153_ok : Represents cols153 S152.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols154 : Columns := ⟨jointWordTree% S153.output.up₀, jointWordTree% S153.output.hard.a,
  jointWordTree% S153.output.hard.b⟩
theorem cols154_ok : Represents cols154 S153.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols155 : Columns := ⟨jointWordTree% S154.output.up₀, jointWordTree% S154.output.hard.a,
  jointWordTree% S154.output.hard.b⟩
theorem cols155_ok : Represents cols155 S154.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols156 : Columns := ⟨jointWordTree% S155.output.up₀, jointWordTree% S155.output.hard.a,
  jointWordTree% S155.output.hard.b⟩
theorem cols156_ok : Represents cols156 S155.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols157 : Columns := ⟨jointWordTree% S156.output.up₀, jointWordTree% S156.output.hard.a,
  jointWordTree% S156.output.hard.b⟩
theorem cols157_ok : Represents cols157 S156.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols158 : Columns := ⟨jointWordTree% S157.output.up₀, jointWordTree% S157.output.hard.a,
  jointWordTree% S157.output.hard.b⟩
theorem cols158_ok : Represents cols158 S157.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols159 : Columns := ⟨jointWordTree% S158.output.up₀, jointWordTree% S158.output.hard.a,
  jointWordTree% S158.output.hard.b⟩
theorem cols159_ok : Represents cols159 S158.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
