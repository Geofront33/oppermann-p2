module

public import LegendreP2.DyadicFineRead
public import LegendreP2.DyadicFineDiagonalPrice
public import LegendreP2.GreavesFullWheelFees

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter
open Finset
open Greaves.Wheel.Full (positive negative)
open FiniteSieve (ceilZ)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def wheelError (b : Bool) (x : ℕ) : ℕ :=
  let y:=(x+1)/2
  let z:=if b then 2310*positive y-480*(S:ℤ) else 480*(S:ℤ)+2310*negative y
  (ceilZ z 480).toNat

def price (b : Bool) (x : ℕ) := min (wheelFee [11,7,5] b x) (wheelError b x)

/-- Grid.upper encloses d/(n+1). The added unit covers its adjustment
to d/n for the whole sixteen-point-per-bit state. -/
def coord (a s : ℕ) := Grid.upper (8*(s:ℤ)-16*(a:ℤ))+1

def seedAt (a : ℕ) (b : Bool) (s : ℕ) := price b (coord a s)

def initial (a : ℕ) : Option Pair := do
  let hi←pack (seedAt a true) 0 4241
  let lo←pack (seedAt a false) 0 4241
  return (hi,lo)

def tailMarks (w : Pair) := ∑i∈Ico 236 257,readMarks 1027 (4*i) (min 1027 (4*i+4)) w

def refundBox (A v t l : ℕ) :=
  lowerMass v*lowerMass t*balance l*rDen*(A+1-1027-v-t)/(S^2*rNum v*1027)
def refundDiagonal (A v l : ℕ) :=
  lowerMass v*(lowerMass v-1)*balance l*rDen*(A+1-1027-v-v)/(2*S^2*rNum v*1027)

def refundAt (A v : ℕ) (w : Pair) :=
  (∑t∈Ioc v (1060-v),refundBox A v t (projected w false (v+t)))+
     refundDiagonal A v (projected w false (v+v))

end LegendreP2.DyadicBlockMachine.Fine.Quarter
