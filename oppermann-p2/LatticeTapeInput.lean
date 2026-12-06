import LatticeRawTape
import RestartRunBlock

namespace MarkKernelPilot.LatticeTapeInput

open OppermannP2 HalfTerminalQuadratic Shared

theorem format : LatticeRawTape.length = terminalHigh+1 ∧
    LatticeRawTape.bits = LegendreP2.FiniteSieve.SimdWords.width ∧ LatticeRawTape.bias = LegendreP2.Joint.Packed.bias :=
  ⟨rfl,rfl,rfl⟩

private def column (m : ℕ) (up : Bool) := 2*m+(if up then 0 else 1)

def ofRaw (raw : LatticeRawTape) : RestartRunBlock.Tape :=
  ⟨⟨raw.upper,raw.lower,fun m up => raw.marked[column m up]?.getD 0⟩,
    fun m up => raw.demanded[column m up]?.getD 0⟩

end MarkKernelPilot.LatticeTapeInput
