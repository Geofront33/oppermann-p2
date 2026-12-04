module

public import LegendreP2.DyadicWindowRead
meta import LegendreP2.DyadicWindowRead

@[expose] public section

open LegendreP2 LegendreP2.DyadicBlockMachine LegendreP2.DyadicBlockMachine.Fine
open LegendreP2.DyadicBlockMachine.Fine.Window LegendreP2.FiniteSieve.SimdWords
set_option maxRecDepth 100000

private partial def writeDigits (w count : ℕ) (bytes : ByteArray) : ByteArray := Id.run do
  if count≤12 then
    let mut bytes:=bytes
    for i in [:count] do
      let x:=digit w i
      for k in [:8] do bytes:=bytes.push ((x >>> (8*k)).toUInt8)
    return bytes
  let left:=count/2
  let bits:=width*left
  return writeDigits (w >>> bits) (count-left) (writeDigits (w % (2^bits)) left bytes)

/-- Export the upper and lower words of an arbitrary physical fine-sieve
window in the format used by survey_refund_mesh.py. -/
@[no_expose] def main (args : List String) : IO Unit := do
  let [path,masterS,widthS,firstS,lastS] := args
    | throw (IO.userError "usage: export_mesh_lanes.lean OUTPUT MASTER WIDTH FIRST LAST")
  let [some master,some K,some first,some last] := [masterS,widthS,firstS,lastS].map String.toNat?
    | throw (IO.userError "expected four natural-number parameters")
  unless K>0 && 8*K≤16*master+392 && 56≤4*first && first≤last do
    throw (IO.userError "invalid sieve window")
  let some start:=Window.seed master K | throw (IO.userError "seed overflow")
  let some firstWord:=Fine.run K 56 start (4*first-56) | throw (IO.userError "initial sieve overflow")
  let mut state:=firstWord
  let out←IO.FS.Handle.mk path .write
  for cut in [first:last+1] do
    out.write (writeDigits state.1 K (ByteArray.emptyWithCapacity (8*K)))
    out.write (writeDigits state.2 K (ByteArray.emptyWithCapacity (8*K)))
    if cut<last then
      let some next:=Fine.run K (4*cut) state 4 | throw (IO.userError s!"overflow after group {cut}")
      state:=next
