module

public import LegendreP2.JointProgram
public import LegendreP2.BuchstabTableTree

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Joint.Packed
open FiniteSieve
open BuchstabRead (Words)
open Lean Meta Elab Term

def chooseAt (k cut left right : ℕ) : ℕ := if k<cut then left else right

private partial def splitWord (word len : ℕ) : Lean.Expr := Id.run do
  if len≤32 then return mkApp (mkConst ``Words.leaf) (mkNatLit word)
  let n:=len/2
  let bits:=160*n
  return mkApp3 (mkConst ``Words.split) (mkNatLit n)
    (splitWord (word% (1 <<< bits)) n) (splitWord (word >>> bits) (len-n))

elab "jointWordTree% " word:term : term => do
  let input←elabTerm word (some (mkConst ``Nat))
  let some w←withTransparency .all (getNatValue? (←whnf input)) | throwError "unreadable joint word"
  return splitWord w 6560

/-- Evaluate a balanced series of cutoff tests.  The proposal selects only
one already verified stage. The guard in pick enforces its range and score. -/
elab "jointPick% " low:num : term => do
  let some dir := (System.FilePath.mk (←getFileName)).parent | throwError "missing directory"
  let bytes ← IO.FS.readBinFile (dir / ".." / "simd-data" / "joint25600-picks.bin")
  unless bytes.size==92720 do throwError "incorrect joint pick count {bytes.size}"
  let r:=(low.getNat-20736)/64
  let off:=r*18416+32*r*(r-1)
  let len:=18416+64*r
  let mut b:=#[]
  let mut prev:=97
  for j in [:len] do
    let x:=bytes[off+j]!.toNat
    if x != prev then
      b:=b.push (2048+j,x)
      prev:=x
  let rec build (x : Lean.Expr) (a end_ : ℕ) (fuel : ℕ) : Lean.Expr := Id.run do
    match fuel with
    | 0 => return mkNatLit (b[a]!.2)
    | fuel+1 =>
      if end_≤a+1 then return mkNatLit (b[a]!.2)
      let mid:=(a+end_)/2
      return mkApp4 (mkConst ``chooseAt) x (mkNatLit (b[mid]!.1))
        (build x a mid fuel) (build x mid end_ fuel)
  withLocalDeclD `k (mkConst ``Nat) fun x=>do
    mkLambdaFVars #[x] (build x 0 b.size 10)

end LegendreP2.Joint.Packed
