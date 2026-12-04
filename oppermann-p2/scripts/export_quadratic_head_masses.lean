import OppermannP2.HalfTerminalQuadraticHeadMasses

open LegendreP2 LegendreP2.FiniteSieve
open Joint.PrimeSegments (recorded)
open OppermannP2.HalfTerminalQuadratic (headLowMasses)

/-- Export the already checked reciprocal mass tables used by `lowWord` and `middleWord`. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "provide one output path")
  let mut bytes := ByteArray.empty
  for mass in headLowMasses ++ ((Array.range 96).map fun j => (recorded j).upper) do
    unless mass < 2^128 do throw (IO.userError "reciprocal mass exceeds 128 bits")
    for j in [:16] do
      bytes := bytes.push ((mass >>> (8*j)).toUInt8)
  IO.FS.writeBinFile path bytes
