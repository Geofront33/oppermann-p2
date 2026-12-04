import OppermannP2.HalfGreavesInitial50Packets0
import OppermannP2.HalfGreavesInitial50Packets1
import OppermannP2.HalfGreavesInitial50Packets2
import OppermannP2.HalfGreavesInitial50Packets3

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

open LegendreP2.FiniteSieve.Packed (Pair)
noncomputable def packetState : ℕ → Pair
  | 1 => state1
  | 2 => state2
  | 3 => state3
  | 4 => state4
  | 5 => state5
  | 6 => state6
  | 7 => state7
  | 8 => state8
  | 9 => state9
  | 10 => state10
  | 11 => state11
  | 12 => state12
  | 13 => state13
  | 14 => state14
  | 15 => state15
  | j => source row j

private theorem empty0 : packedRun row 0 = some (packetState 0) := by
  have e : used row 0 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty16 : packedRun row 16 = some (packetState 16) := by
  have e : used row 16 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty17 : packedRun row 17 = some (packetState 17) := by
  have e : used row 17 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty18 : packedRun row 18 = some (packetState 18) := by
  have e : used row 18 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty19 : packedRun row 19 = some (packetState 19) := by
  have e : used row 19 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty20 : packedRun row 20 = some (packetState 20) := by
  have e : used row 20 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

theorem packetTrace (j : ℕ) (hj : j < packetCount row) : packedRun row j = some (packetState j) := by
  change j < 21 at hj
  interval_cases j
  · exact empty0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact empty16
  · exact empty17
  · exact empty18
  · exact empty19
  · exact empty20

noncomputable def rowCost := cost row packetState

end OppermannP2.HalfGreaves.Reduced.Initial50
