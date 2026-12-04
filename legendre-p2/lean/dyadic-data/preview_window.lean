module

public import LegendreP2.DyadicWindowRead
public import LegendreP2.Certificate
meta import LegendreP2.DyadicWindowRead
meta import LegendreP2.Certificate

@[expose] public section

open LegendreP2 LegendreP2.DyadicBlockMachine LegendreP2.DyadicBlockMachine.Fine
open LegendreP2.DyadicBlockMachine.Fine.Window

/-- Recompute the proposed base and last 21 prime-bit bins in each published
height interval. The subsequent kernel certificate checks these integer readings. -/
def preview : IO Unit := do
  let K:=7689
  let some s:=Window.seed 3820 K | throw (IO.userError "seed overflow")
  let some w:=Fine.run K 56 s (4*212-56) | throw (IO.userError "failed to reach score 212")
  let mut w:=w
  for z in [212:387] do
    for (a,b,_) in Certificate.dyadicRows do
      if Dyadic.Z a=z then
        let y:=Dyadic.Y a
        let first:=(y+3)/4-21
        let o:=Window.offset 3820 a
        let bnum:=Window.base w o
        let tail:=Window.tail w o y first
        IO.println s!"{a} {b} {z} {y} {bnum} {tail}"
    if z<386 then
      let some next:=Fine.run K (4*z) w 4 | throw (IO.userError s!"failed after cutoff {z}")
      w:=next

#eval preview
