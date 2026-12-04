module

public import LegendreP2.GreavesBankGroups
public import LegendreP2.GreavesWheelSeed
public import LegendreP2.GreavesStride
public import LegendreP2.SimdImplementation

@[expose] public section

namespace LegendreP2.Greaves.First
open FiniteSieve
open Packed (Pair)
open Simd (words stage)
open SimdWords (width digit)
set_option maxRecDepth 100000

abbrev start := 15744
abbrev stop := 15808
abbrev Z := 2560
abbrev J := 31616
abbrev Y := 15871
abbrev T := 15745
abbrev top := 16383
abbrev shortTop := 4095

def lowerCut (a : ℕ) := (Grid.cell (a%128)).1*2^(a/128)/Grid.Q
def upperCut (b : ℕ) := Elementary.up ((Grid.cell (b%128)).2*2^(b/128)) Grid.Q

structure Descriptor where
  a : ℕ
  b : ℕ
  X : ℕ
  U : ℕ
  count : ℕ
  total : ℕ
  deriving Repr, DecidableEq

def cell (a b : ℕ) : Descriptor :=
  let t := Bank.numbers a b
  ⟨a,b,lowerCut a,upperCut b,t.1,t.2⟩

def Descriptor.group (s : Descriptor) : Group :=
  let l := Bank.lowMass s.count s.total
  let u := Bank.highMass s.total
  let f := Elementary.enclose Grid.Q s.X l u
  ⟨s.b,s.count,fun j=>(f j).1,Bank.hiCoeff Grid.Q s.U u⟩

def hard : List Descriptor := (List.range 576).map fun i=>cell (256+4*i) (260+4*i)
def narrow : List Descriptor := (List.range 8).map fun i=>cell (2560+32*i) (2592+32*i)
def broader : List Group := (List.range 80).map fun i=>Analytic.group Grid.Q top (2816+64*i) (2880+64*i)

def pack (f : ℕ→Pair) (a : ℕ) : ℕ→Pair
  | 0 => f a
  | k+1 =>
    let v := pack f a k
    let w := pack f (a+2^k) k
    ⟨v.a+(w.a <<< (width*2^k)), v.b+(w.b <<< (width*2^k))⟩

def seedCell (k : ℕ) : Pair :=
  let y := Grid.upper (((4*k:ℕ):ℤ)-(start+127:ℕ))
  ⟨(Wheel.Six.positive Grid.Q y).toNat,(-Wheel.Six.negative Grid.Q y).toNat⟩

def initial : Pair := pack seedCell 0 12

def compressed (b : Group) : Group := {b with score:=b.score/4}
def stages (bound : ℕ) (groups : List Group) (w : Pair) : Option Pair :=
  groups.foldlM (fun st b=>stage words bound (compressed b) st) w

def hardWords := stages shortTop (hard.map Descriptor.group) initial

def softGroups (l r : ℕ) (gs : List Group) :=
  let cutoff := min l (T-r)
  if cutoff≤Z || r=Y then []
  else (gs.filter fun b=>b.score≤cutoff).map fun b=>soften Grid.Q (T-r-b.score) (Y-r) b

def index (k : ℕ) := (k+3)/4
def capAt (w : Pair) (s : ℕ) := digit w.a s

def packet (hard : Pair) (gs : List Group) (l : ℕ) : Option (List ℕ) := do
  let r := min (l+32) Y
  let ix := index l
  let gs := softGroups l r gs
  let st ← stages (shortTop-ix) gs ⟨SimdWords.drop hard.a ix,SimdWords.drop hard.b ix⟩
  return (List.range (r-l)).map fun i=>
    let k := l+i
    let s := index (k+1)
    Elementary.up ((Y-k)*min (capAt hard s) (capAt st (s-ix))) Y

def prices (h : Pair) : Option (Array ℕ) := do
  let gs := narrow.map Descriptor.group ++ broader
  let ps ← (List.range ((Y-Z+31)/32)).mapM (fun j=> packet h gs (Z+32*j))
  return ps.flatten.toArray

def read (h : Pair) (p : Array ℕ) : ℤ :=
  let cost := fun k => p[k-Z]?.getD 0
  let small := ((List.range (2816-Z)).map fun j=>Elementary.up (cost (Z+j)*Bank.markedMass (Z+j)) Grid.Q).sum
  -- Run the same prefix maximum as mark_sum in descending order.
  let big := (List.range (Y-2816)).foldl (fun (st : ℕ×ℕ) j =>
    let k := Y-1-j
    let m := max st.1 (cost k)
    (m,st.2+Elementary.up m k)) (0,0)
  let marks := small+big.2+Elementary.up (big.1*400000) ((69*22)^3)
  let table : Table := ⟨fun _=>0,fun k=> -(digit h.b k:ℤ)⟩
  output Grid.Q table start stop 20 502 marks

def net : Option ℤ := do
  let h ← hardWords
  let p ← prices h
  return read h p

end LegendreP2.Greaves.First
