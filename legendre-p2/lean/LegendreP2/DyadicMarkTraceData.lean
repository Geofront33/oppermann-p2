module

public import LegendreP2.DyadicTraceArithmetic
public import LegendreP2.DyadicFourMarks

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DyadicBlockMachine.Trace
open Lean Meta Elab Term
set_option maxRecDepth 30000
set_option maxHeartbeats 0

/-- Small blocks of fixed-width records, indexed by a balanced binary tree. -/
inductive Bits
  | block (bits : ℕ)
  | split (leftSize : ℕ) (left right : Bits)

def Bits.atWord (width : ℕ) : Bits → ℕ → ℕ
  | .block w,k => (w >>> (width*k)) % (2^width)
  | .split s l r,k => if k<s then l.atWord width k else r.atWord width (k-s)

private partial def pack (bytes : ByteArray) (size start count : ℕ) : Expr := Id.run do
  if count≤24 then
    let mut w:=0
    for j in [:count*size] do
      w:=w ||| (bytes[start*size+j]!.toNat <<< (8*j))
    return mkApp (mkConst ``Bits.block) (mkNatLit w)
  let l:=count/2
  return mkApp3 (mkConst ``Bits.split) (mkNatLit l) (pack bytes size start l)
    (pack bytes size (start+l) (count-l))

structure Row where
  level : ℕ
  size : ℕ
  main : ℕ
  weight : ℕ
  normal : ℕ
  wordSum : ℕ
  normalSum : ℕ
  revised : ℕ
  cells : Bits

inductive Rows
  | leaf (value : Row)
  | split (leftSize : ℕ) (left right : Rows)

def Rows.atRow : Rows → ℕ → Row
  | .leaf value,_ => value
  | .split s l r,k => if k<s then l.atRow k else r.atRow (k-s)

private partial def makeRows (input : Array Expr) (start count : ℕ) : Expr := Id.run do
  if count≤1 then return mkApp (mkConst ``Rows.leaf) input[start]!
  let l:=count/2
  return mkApp3 (mkConst ``Rows.split) (mkNatLit l) (makeRows input start l)
    (makeRows input (start+l) (count-l))

private def sourceDir : TermElabM System.FilePath := do
  let some dir:=(System.FilePath.mk (←getFileName)).parent | throwError "missing source directory"
  return dir/".."/"dyadic-data"

elab "markedRectangles% " source:term : term => do
  let e ← elabTerm source (some (mkConst ``String))
  let .lit (.strVal input) := e | throwError "expected rectangle metadata"
  let bytes←IO.FS.readBinFile ((←sourceDir)/"rectangles-2096-2100.bin")
  let mut values : Array Expr := #[]
  let mut used:=0
  for (line,idx) in input.trimAscii.toString.splitOn "\n" |>.zipIdx do
    let [some a,some i,some j,some off,some size,some main,some w,some n,some total,some fees,
        some revised,some _] := (line.splitOn " ").map String.toNat? | throwError "invalid row {idx}"
    unless a=2096+idx/183 && i=53+idx%183 && off=used && 0<size && (used+size)*16≤bytes.size do
      throwError "unexpected rectangle interval at {idx}"
    let cells:=pack bytes 16 off size
    values:=values.push (mkAppN (mkConst ``Row.mk) ((#[j,size,main,w,n,total,fees,revised].map mkNatLit).push cells))
    used:=used+size
  unless values.size=732 && used*16=bytes.size do throwError "wrong rectangle table shape"
  return makeRows values 0 values.size

def rows : Rows := markedRectangles% (include_str ".."/"dyadic-data"/"rectangles-2096-2100.rows")

elab "markedModel%" : term => do
  let bytes←IO.FS.readBinFile ((←sourceDir)/"model-212.bin")
  unless bytes.size=1148*14*8 do throwError "wrong model snapshot shape"
  return pack bytes 8 0 (1148*14)

def model : Bits := markedModel%
def rawError (j : ℕ) := model.atWord 64 (14*j)
def modelErrorQ (j : ℕ) := Elementary.up (rawError j) 32
def profileQ (slack j : ℕ) := model.atWord 64 (14*j+(slack-2))
def row (a i : ℕ) := rows.atRow ((a-2096)*183+(i-53))
def Row.record (v : Row) (r : ℕ) := v.cells.atWord 128 r
def densityField (w : ℕ) := w % 2^48
def priceField (w : ℕ) := (w >>> 48) % 2^64
def tagField (w : ℕ) := w >>> 112
def rho (a i r : ℕ) := densityField ((row a i).record r)
def word (a i r : ℕ) := priceField ((row a i).record r)

def decode (i r tag : ℕ) : Method i r :=
  let k:=tag%8
  let j:=tag/8-1
  match k with
  | 1 => .completeModulus
  | 2 => .completePrime
  | 3 => if h : j<r then .truncateModulus ⟨j,h⟩ else .direct
  | 4 => if h : j < i then .truncatePrime ⟨j,h⟩ else .direct
  | _ => .direct

def method (a i r : ℕ) : Method i r := decode i r (tagField ((row a i).record r))

def densityAt (j r : ℕ) :=
  let ordinary:=Elementary.up (S*DyadicAxisDensity.squarefreePPM r) 1000000
  let slack:=(j+3)/4-r
  if slack≤15 then min ordinary (profileQ slack j) else ordinary

/-- All computations are bounded by the certified row size. -/
def cellOK (a i : ℕ) (v : Row) (r : ℕ) : Bool :=
  let x:=v.record r
  let m:=densityField x
  let meth:=decode i r (tagField x)
  m=densityAt v.level r && formula fastUpper a i r m meth=priceField x

def sumCells (v : Row) : ℕ → ℕ×ℕ
  | 0 => (0,0)
  | r+1 =>
    let old:=sumCells v r
    let fee:=priceField (v.record r)
    (old.1+fee,old.2+PriceWords.times v.normal fee)

def summaryOK (a i : ℕ) (v : Row) : Bool :=
  let ent:=Fine.Quarter.Candidates.entry a i
  let sums:=sumCells v v.size
  v.level=ent.1 && v.size=(v.level+3)/4-2 && v.weight=weightNum 1027 (4*i) &&
    v.normal=Elementary.up (S*124*212) 400 &&
    v.main=PriceWords.times (DyadicPrimeMass.weightedUpper S (4*i) (4*i+4) 1027)
      (S+modelErrorQ v.level) &&
    v.wordSum=sums.1 && v.normalSum=sums.2 &&
    v.revised=v.main+PriceWords.times v.weight v.normalSum && v.revised≤ent.2

def rowOK (a i : ℕ) (v : Row) : Bool :=
  summaryOK a i v && (List.range v.size).all (cellOK a i v)

end LegendreP2.DyadicBlockMachine.Trace
