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

/-- Export the lower error words of the shared sieve for the optional witness
search. Every lane is a little-endian uint64 in increasing score. -/
@[no_expose] def main (args : List String) : IO Unit := do
  let (path,last) ← match args with
    | [path] => pure (path,386)
    | [path,limit] => match limit.toNat? with
      | some v => pure (path,v)
      | none => throw (IO.userError "the final cutoff must be an integer")
    | _ => throw (IO.userError "usage: export_refund_lanes.lean OUTPUT [LAST]")
  if last<212 then throw (IO.userError "the final cutoff must be at least 212")
  let K:=7689
  let some start:=Window.seed 3820 K | throw (IO.userError "seed overflow")
  let some first:=Fine.run K 56 start (4*212-56) | throw (IO.userError "initial sieve overflow")
  let mut state:=first
  let out←IO.FS.Handle.mk path .write
  for cut in [212:last+1] do
    out.write (writeDigits state.2 K (ByteArray.emptyWithCapacity (8*K)))
    if cut<last then
      let some next:=Fine.run K (4*cut) state 4 | throw (IO.userError s!"overflow after block {cut}")
      state:=next
