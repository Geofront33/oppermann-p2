module

public import LegendreP2.JointRefinedSteps16
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols256 : Columns := ⟨jointWordTree% anchor256.up₀, jointWordTree% anchor256.hard.a,
  jointWordTree% anchor256.hard.b⟩
theorem cols256_ok : Represents cols256 anchor256 := ⟨rfl,rfl,rfl⟩

noncomputable def cols257 : Columns := ⟨jointWordTree% S256.output.up₀, jointWordTree% S256.output.hard.a,
  jointWordTree% S256.output.hard.b⟩
theorem cols257_ok : Represents cols257 S256.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols258 : Columns := ⟨jointWordTree% S257.output.up₀, jointWordTree% S257.output.hard.a,
  jointWordTree% S257.output.hard.b⟩
theorem cols258_ok : Represents cols258 S257.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols259 : Columns := ⟨jointWordTree% S258.output.up₀, jointWordTree% S258.output.hard.a,
  jointWordTree% S258.output.hard.b⟩
theorem cols259_ok : Represents cols259 S258.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols260 : Columns := ⟨jointWordTree% S259.output.up₀, jointWordTree% S259.output.hard.a,
  jointWordTree% S259.output.hard.b⟩
theorem cols260_ok : Represents cols260 S259.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols261 : Columns := ⟨jointWordTree% S260.output.up₀, jointWordTree% S260.output.hard.a,
  jointWordTree% S260.output.hard.b⟩
theorem cols261_ok : Represents cols261 S260.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols262 : Columns := ⟨jointWordTree% S261.output.up₀, jointWordTree% S261.output.hard.a,
  jointWordTree% S261.output.hard.b⟩
theorem cols262_ok : Represents cols262 S261.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols263 : Columns := ⟨jointWordTree% S262.output.up₀, jointWordTree% S262.output.hard.a,
  jointWordTree% S262.output.hard.b⟩
theorem cols263_ok : Represents cols263 S262.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols264 : Columns := ⟨jointWordTree% S263.output.up₀, jointWordTree% S263.output.hard.a,
  jointWordTree% S263.output.hard.b⟩
theorem cols264_ok : Represents cols264 S263.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols265 : Columns := ⟨jointWordTree% S264.output.up₀, jointWordTree% S264.output.hard.a,
  jointWordTree% S264.output.hard.b⟩
theorem cols265_ok : Represents cols265 S264.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols266 : Columns := ⟨jointWordTree% S265.output.up₀, jointWordTree% S265.output.hard.a,
  jointWordTree% S265.output.hard.b⟩
theorem cols266_ok : Represents cols266 S265.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols267 : Columns := ⟨jointWordTree% S266.output.up₀, jointWordTree% S266.output.hard.a,
  jointWordTree% S266.output.hard.b⟩
theorem cols267_ok : Represents cols267 S266.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols268 : Columns := ⟨jointWordTree% S267.output.up₀, jointWordTree% S267.output.hard.a,
  jointWordTree% S267.output.hard.b⟩
theorem cols268_ok : Represents cols268 S267.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols269 : Columns := ⟨jointWordTree% S268.output.up₀, jointWordTree% S268.output.hard.a,
  jointWordTree% S268.output.hard.b⟩
theorem cols269_ok : Represents cols269 S268.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols270 : Columns := ⟨jointWordTree% S269.output.up₀, jointWordTree% S269.output.hard.a,
  jointWordTree% S269.output.hard.b⟩
theorem cols270_ok : Represents cols270 S269.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols271 : Columns := ⟨jointWordTree% S270.output.up₀, jointWordTree% S270.output.hard.a,
  jointWordTree% S270.output.hard.b⟩
theorem cols271_ok : Represents cols271 S270.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
