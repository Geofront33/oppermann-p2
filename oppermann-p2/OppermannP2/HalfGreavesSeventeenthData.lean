import OppermannP2.HalfGreavesSeventeenthPackets0
import OppermannP2.HalfGreavesSeventeenthPackets1
import OppermannP2.HalfGreavesSeventeenthPackets2
import OppermannP2.HalfGreavesSeventeenthPackets3
import OppermannP2.HalfGreavesSeventeenthPackets4
import OppermannP2.HalfGreavesSeventeenthPackets5

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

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
  | 16 => state16
  | 17 => state17
  | 18 => state18
  | 19 => state19
  | 20 => state20
  | 21 => state21
  | 22 => state22
  | 23 => state23
  | j => source row j

private theorem empty0 : packedRun row 0 = some (packetState 0) := by
  have e : used row 0 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty24 : packedRun row 24 = some (packetState 24) := by
  have e : used row 24 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty25 : packedRun row 25 = some (packetState 25) := by
  have e : used row 25 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty26 : packedRun row 26 = some (packetState 26) := by
  have e : used row 26 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty27 : packedRun row 27 = some (packetState 27) := by
  have e : used row 27 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty28 : packedRun row 28 = some (packetState 28) := by
  have e : used row 28 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

private theorem empty29 : packedRun row 29 = some (packetState 29) := by
  have e : used row 29 = 0 := by decide
  unfold packedRun
  rw [e]
  rfl

theorem packetTrace (j : ℕ) (hj : j < packetCount row) : packedRun row j = some (packetState j) := by
  change j < 30 at hj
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
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact empty24
  · exact empty25
  · exact empty26
  · exact empty27
  · exact empty28
  · exact empty29

noncomputable def rowCost := cost row packetState

end OppermannP2.HalfGreaves.Reduced.Seventeenth
