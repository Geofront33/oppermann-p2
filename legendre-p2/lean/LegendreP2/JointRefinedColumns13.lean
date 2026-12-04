module

public import LegendreP2.JointRefinedSteps13
public import LegendreP2.JointRefinedColumnDefs

@[expose] public section

namespace LegendreP2.Joint.Packed.Refined
open FiniteSieve
open BuchstabRead (Words)
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
noncomputable section
noncomputable def cols208 : Columns := ⟨jointWordTree% anchor208.up₀, jointWordTree% anchor208.hard.a,
  jointWordTree% anchor208.hard.b⟩
theorem cols208_ok : Represents cols208 anchor208 := ⟨rfl,rfl,rfl⟩

noncomputable def cols209 : Columns := ⟨jointWordTree% S208.output.up₀, jointWordTree% S208.output.hard.a,
  jointWordTree% S208.output.hard.b⟩
theorem cols209_ok : Represents cols209 S208.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols210 : Columns := ⟨jointWordTree% S209.output.up₀, jointWordTree% S209.output.hard.a,
  jointWordTree% S209.output.hard.b⟩
theorem cols210_ok : Represents cols210 S209.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols211 : Columns := ⟨jointWordTree% S210.output.up₀, jointWordTree% S210.output.hard.a,
  jointWordTree% S210.output.hard.b⟩
theorem cols211_ok : Represents cols211 S210.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols212 : Columns := ⟨jointWordTree% S211.output.up₀, jointWordTree% S211.output.hard.a,
  jointWordTree% S211.output.hard.b⟩
theorem cols212_ok : Represents cols212 S211.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols213 : Columns := ⟨jointWordTree% S212.output.up₀, jointWordTree% S212.output.hard.a,
  jointWordTree% S212.output.hard.b⟩
theorem cols213_ok : Represents cols213 S212.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols214 : Columns := ⟨jointWordTree% S213.output.up₀, jointWordTree% S213.output.hard.a,
  jointWordTree% S213.output.hard.b⟩
theorem cols214_ok : Represents cols214 S213.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols215 : Columns := ⟨jointWordTree% S214.output.up₀, jointWordTree% S214.output.hard.a,
  jointWordTree% S214.output.hard.b⟩
theorem cols215_ok : Represents cols215 S214.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols216 : Columns := ⟨jointWordTree% S215.output.up₀, jointWordTree% S215.output.hard.a,
  jointWordTree% S215.output.hard.b⟩
theorem cols216_ok : Represents cols216 S215.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols217 : Columns := ⟨jointWordTree% S216.output.up₀, jointWordTree% S216.output.hard.a,
  jointWordTree% S216.output.hard.b⟩
theorem cols217_ok : Represents cols217 S216.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols218 : Columns := ⟨jointWordTree% S217.output.up₀, jointWordTree% S217.output.hard.a,
  jointWordTree% S217.output.hard.b⟩
theorem cols218_ok : Represents cols218 S217.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols219 : Columns := ⟨jointWordTree% S218.output.up₀, jointWordTree% S218.output.hard.a,
  jointWordTree% S218.output.hard.b⟩
theorem cols219_ok : Represents cols219 S218.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols220 : Columns := ⟨jointWordTree% S219.output.up₀, jointWordTree% S219.output.hard.a,
  jointWordTree% S219.output.hard.b⟩
theorem cols220_ok : Represents cols220 S219.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols221 : Columns := ⟨jointWordTree% S220.output.up₀, jointWordTree% S220.output.hard.a,
  jointWordTree% S220.output.hard.b⟩
theorem cols221_ok : Represents cols221 S220.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols222 : Columns := ⟨jointWordTree% S221.output.up₀, jointWordTree% S221.output.hard.a,
  jointWordTree% S221.output.hard.b⟩
theorem cols222_ok : Represents cols222 S221.output := ⟨rfl,rfl,rfl⟩

noncomputable def cols223 : Columns := ⟨jointWordTree% S222.output.up₀, jointWordTree% S222.output.hard.a,
  jointWordTree% S222.output.hard.b⟩
theorem cols223_ok : Represents cols223 S222.output := ⟨rfl,rfl,rfl⟩

end
end LegendreP2.Joint.Packed.Refined
