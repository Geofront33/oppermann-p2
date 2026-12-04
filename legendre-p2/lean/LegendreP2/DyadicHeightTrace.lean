module

public import LegendreP2.DyadicMarkTraceRead
public import LegendreP2.DyadicRowMarks

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DyadicBlockMachine.Trace
open Lean Meta Elab Term Finset PriceWords

private def joinNodes (ctor : Name) (nodes : Array (Nat×Expr)) : Expr := Id.run do
  let mut q:=nodes
  for _ in [:nodes.size.log2+1] do
    let mut tmp:=#[]
    for i in [:(q.size+1)/2] do
      let (n,x):=q[2*i]!
      if let some (m,y):=q[2*i+1]? then
        tmp:=tmp.push (n+m,mkApp3 (mkConst ctor) (mkNatLit n) x y)
      else tmp:=tmp.push (n,x)
    q:=tmp
  return q[0]!.2

/-- A single reader for every consecutive set of whole or quarter height
rows. The file supplies proposed values; kernel proofs check them below. -/
elab "heightTrace% " first:num "," stride:num "," count:num "," left:num "," right:num "," path:str : term => do
  let a:=first.getNat
  let stride:=stride.getNat
  let count:=count.getNat
  let lo:=left.getNat
  let hi:=right.getNat
  unless 0<count && 0<stride && lo<hi do throwError "empty rectangle range"
  let some src:=(System.FilePath.mk (←getFileName)).parent | throwError "missing source directory"
  let base:=src/".."/"dyadic-data"
  let bytes←IO.FS.readBinFile (base/(path.getString++".bin"))
  let input←IO.FS.readFile (base/(path.getString++".rows"))
  let mut used:=0
  let mut rows : Array Expr := #[]
  for (line,k) in input.trimAscii.toString.splitOn "\n" |>.zipIdx do
    let [some score,some bit,some level,some off,some size,some main,some weight,some normal,
         some wordSum,some normalSum,some revised,some _] := (line.splitOn " ").map String.toNat?
      | throwError "malformed rectangle header"
    unless score=a+stride*(k/(hi-lo)) && bit=lo+k%(hi-lo) && off=used &&
        0<size && 16*(off+size)≤bytes.size do throwError "misplaced rectangle at {k}"
    let mut chunks : Array (Nat×Expr) := #[]
    for ci in [:((size+15)/16)] do
      let n:=min 16 (size-16*ci)
      let mut w:=0
      for b in [:(16*n)] do w:=w ||| (bytes[16*(off+16*ci)+b]!.toNat <<< (8*b))
      chunks:=chunks.push (n,mkApp (mkConst ``Bits.block) (mkNatLit w))
    let cells:=joinNodes ``Bits.split chunks
    let row:=mkAppN (mkConst ``Row.mk) ((#[level,size,main,weight,normal,wordSum,normalSum,revised].map mkNatLit).push cells)
    rows:=rows.push row
    used:=used+size
  unless rows.size=count*(hi-lo) && used*16=bytes.size do throwError "rectangle count mismatch"
  return joinNodes ``Rows.split (rows.map (fun r=>(1,mkApp (mkConst ``Rows.leaf) r)))

/-- Check the chosen fee, including clipped end bins and the terminal
model. All quantities here have immediate integer reductions. -/
def heightSummary (z Y i : ℕ) (err : ℕ→ℕ) (v : Row) : Bool :=
  let l:=max z (4*i)
  let u:=min Y (4*i+4)
  let sums:=sumCells v v.size
  v.level≥9 && v.size=(v.level+3)/4-2 && v.weight=weightNum Y l &&
    v.normal=PriceWords.scaled 124 (S*z) 400 &&
    v.main=times (DyadicPrimeMass.weightedUpper S l u Y) (S+err v.level) &&
    v.normalSum=sums.2 && v.revised=v.main+times v.weight v.normalSum

def heightCell (profile : ℕ→ℕ→ℕ) (a i : ℕ) (v : Row) (r : ℕ) : Bool :=
  let x:=v.record r
  let density:=densityField x
  density=supportWord profile ((v.level+3)/4) v.level r &&
    formula fastUpper a i r density (decode i r (tagField x))=priceField x

def heightRowOK (z Y a i : ℕ) (err : ℕ→ℕ) (profile : ℕ→ℕ→ℕ) (v : Row) : Bool :=
  heightSummary z Y i err v && (List.range v.size).all (heightCell profile a i v)

private theorem sums (v : Row) (k : ℕ) :
    (sumCells v k).2=∑r∈range k,times v.normal (priceField (v.record r)) := by
  induction k with
  | zero=>simp [sumCells]
  | succ k ih=>simp only [sumCells,ih,sum_range_succ]

theorem fee_of_heightRow (theta : DyadicPrimeMass.Theta4) {C : ℝ} (hd : Cutpoints.Dusart56 C)
    (bt : ExceptionalMean.BrunTitchmarsh) {a n z Y i : ℕ} (start : 80≤a) (hn : 0<n)
    (lo : (a:ℝ)≤DoubleMark.score (n^2+2*n)) (cut : 212≤z) (ends : z<Y)
    (il : z/4 ≤ i) (iu : i < (Y+3)/4) (mask : ℕ→ℕ→Bool) (err : ℕ→ℕ) (profile : ℕ→ℕ→ℕ)
    (v : Row) (tbl : TablesAtCut z mask err profile v.level) (ok : heightRowOK z Y a i err profile v=true) :
    (S:ℝ)*markRange n z Y (max z (4*i)) (min Y (4*i+4))≤(v.revised:ℝ)*((n:ℝ)*BlockSieve.V (prefixPrimes z)) := by
  simp only [heightRowOK,Bool.and_eq_true,heightSummary,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨nine,size⟩,weight⟩,normal⟩,main⟩,sum⟩,revised⟩,cells⟩:=ok
  let q:=(v.level+3)/4
  let m:=fun r=>decode i r (tagField (v.record r))
  apply fee_at_cut theta hd start hn lo cut ends il iu (by dsimp [q];omega : 3≤q)
    (by dsimp [q];omega : v.level≤4*q) mask err profile tbl m (fun r=>priceField (v.record r))
  · intro r _
    cases m r <;> first | trivial | exact bt
  · intro r live
    have h:=List.all_eq_true.mp cells r (List.mem_range.mpr (by simpa only [size] using live))
    simp only [heightCell,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [←h.1]
    exact ((price_eq (by omega) (m r)).symm.trans h.2).le
  · rw [revised,main,weight,sum,sums,size,normal]
    rfl

end LegendreP2.DyadicBlockMachine.Trace
