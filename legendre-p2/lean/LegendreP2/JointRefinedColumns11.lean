module

public import LegendreP2.JointRefinedSteps11
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols176 : Columns := ⟨jointWordTree% anchor176.up₀, jointWordTree% anchor176.hard.a,
  jointWordTree% anchor176.hard.b⟩
theorem cols176_ok : Represents cols176 anchor176 := ⟨rfl,rfl,rfl⟩

noncomputable def cols177 : Columns := ⟨jointWordTree% S176.output.up₀, jointWordTree% S176.output.hard.a,
  jointWordTree% S176.output.hard.b⟩
theorem cols177_ok : Represents cols177 S176.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols178 : Columns := ⟨jointWordTree% S177.output.up₀, jointWordTree% S177.output.hard.a,
  jointWordTree% S177.output.hard.b⟩
theorem cols178_ok : Represents cols178 S177.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols179 : Columns := ⟨jointWordTree% S178.output.up₀, jointWordTree% S178.output.hard.a,
  jointWordTree% S178.output.hard.b⟩
theorem cols179_ok : Represents cols179 S178.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols180 : Columns := ⟨jointWordTree% S179.output.up₀, jointWordTree% S179.output.hard.a,
  jointWordTree% S179.output.hard.b⟩
theorem cols180_ok : Represents cols180 S179.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols181 : Columns := ⟨jointWordTree% S180.output.up₀, jointWordTree% S180.output.hard.a,
  jointWordTree% S180.output.hard.b⟩
theorem cols181_ok : Represents cols181 S180.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols182 : Columns := ⟨jointWordTree% S181.output.up₀, jointWordTree% S181.output.hard.a,
  jointWordTree% S181.output.hard.b⟩
theorem cols182_ok : Represents cols182 S181.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols183 : Columns := ⟨jointWordTree% S182.output.up₀, jointWordTree% S182.output.hard.a,
  jointWordTree% S182.output.hard.b⟩
theorem cols183_ok : Represents cols183 S182.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols184 : Columns := ⟨jointWordTree% S183.output.up₀, jointWordTree% S183.output.hard.a,
  jointWordTree% S183.output.hard.b⟩
theorem cols184_ok : Represents cols184 S183.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols185 : Columns := ⟨jointWordTree% S184.output.up₀, jointWordTree% S184.output.hard.a,
  jointWordTree% S184.output.hard.b⟩
theorem cols185_ok : Represents cols185 S184.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols186 : Columns := ⟨jointWordTree% S185.output.up₀, jointWordTree% S185.output.hard.a,
  jointWordTree% S185.output.hard.b⟩
theorem cols186_ok : Represents cols186 S185.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols187 : Columns := ⟨jointWordTree% S186.output.up₀, jointWordTree% S186.output.hard.a,
  jointWordTree% S186.output.hard.b⟩
theorem cols187_ok : Represents cols187 S186.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols188 : Columns := ⟨jointWordTree% S187.output.up₀, jointWordTree% S187.output.hard.a,
  jointWordTree% S187.output.hard.b⟩
theorem cols188_ok : Represents cols188 S187.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols189 : Columns := ⟨jointWordTree% S188.output.up₀, jointWordTree% S188.output.hard.a,
  jointWordTree% S188.output.hard.b⟩
theorem cols189_ok : Represents cols189 S188.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols190 : Columns := ⟨jointWordTree% S189.output.up₀, jointWordTree% S189.output.hard.a,
  jointWordTree% S189.output.hard.b⟩
theorem cols190_ok : Represents cols190 S189.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols191 : Columns := ⟨jointWordTree% S190.output.up₀, jointWordTree% S190.output.hard.a,
  jointWordTree% S190.output.hard.b⟩
theorem cols191_ok : Represents cols191 S190.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
