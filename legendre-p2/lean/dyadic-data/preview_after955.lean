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

/-- Sample base counts, last-21 marked-prime costs and lower sieve words for
the fixed cutoff 386 on the auxiliary height-1073 master window. -/
@[no_expose] def main (args : List String) : IO Unit := do
  let (binary,readout,params) ← match args with
    | [bin,out] => pure (bin,out,none)
    | [bin,out,params] => pure (bin,out,some params)
    | _ => throw (IO.userError "usage: preview_after955.lean LANES_OR_DASH ROWS [HEIGHT_Y_PAIRS]")
  let K:=8633
  let some seed:=Window.seed 4292 K | throw (IO.userError "high window seed overflow")
  let some first:=Fine.run K 56 seed (4*386-56) | throw (IO.userError "high window sieve overflow")
  if binary != "-" then
    let out←IO.FS.Handle.mk binary .write
    let mut w:=first
    for v in [386:581] do
      out.write (writeDigits w.2 K (ByteArray.emptyWithCapacity (8*K)))
      if v<580 then
        let some next:=Fine.run K (4*v) w 4 | throw (IO.userError s!"overflow after group {v}")
        w:=next
  let report←IO.FS.Handle.mk readout .write
  let mut pairs:=[]
  if let some file:=params then
    let content←IO.FS.readFile file
    for line in content.trimAscii.toString.splitOn "\n" do
      let [some h,some y]:=(line.splitOn " ").map String.toNat?
        | throw (IO.userError s!"malformed height/weight pair {line}")
      pairs:=(h,y)::pairs
  else
    for h in [955,965,972,980,990,1013,1032,1051,1070,1073] do
      for d in [48,44,40,36,32,28,24,20] do pairs:=(h,2*h-d)::pairs
  for (h,y) in pairs.reverse do
    let o:=Window.offset 4292 (4*h)
    let B:=Window.base first o
    let T:=Window.tail first o y ((y+3)/4-21)
    report.putStrLn s!"{h} {y} {B} {T}"
