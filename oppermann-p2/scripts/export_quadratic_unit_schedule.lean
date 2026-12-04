import OppermannP2.HalfTerminalQuadraticCompressedSchedule

open OppermannP2.HalfTerminalQuadratic.CompressedSchedule

def main : IO Unit := do
  for i in List.range count do
    let g := group i
    IO.println s!"{i+1}\t{g.score}\t{g.size}"
