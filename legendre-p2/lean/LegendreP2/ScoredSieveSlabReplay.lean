module

public import LegendreP2.ScoredSieveAccounting
public import LegendreP2.ScoredSieveSlabs
public import LegendreP2.ProofNumeral
public meta import LegendreP2.ProofNumeral

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.ScoredSieve.Model
open Rosser.Groups.VectorWords Design Lean Elab Command Meta

theorem slab_from_quote (entry lo hi minus bounds target : ℕ) (s w : Words)
    (transition : run entry=some s → run hi=some w)
    (total : totalsOK lo hi minus bounds target w=true)
    (marks : (List.range 1024).all (markOK lo hi w.upper bounds)=true) :
    run entry=some s → SlabClaim lo hi := by
  intro old C hd bt theta n hL enc
  exact main_from_quote lo hi minus bounds target w total marks (transition old) hd bt theta hL enc

def scalar (data : ByteArray) (off : ℕ) := Id.run do
  let mut x:=0
  for j in [:8] do x:=x ||| (data[8*off+j]!.toNat <<< (8*j))
  return x

/-- Pack the proposed maximum of each consecutive group. The proofs check
each proposed maximum against the actual word of the sieve recurrence. -/
def readSlabBounds (data : ByteArray) (row width : ℕ) : ℕ × ℕ := Id.run do
  let offset := 1025 * row
  let count := 1024 / width
  let mut packed := 0
  for i in [:count] do
    let start := offset + 1 + (count - 1 - i) * width
    let mut bound := 0
    for j in [:width] do
      bound := max bound (scalar data (start + j))
    packed := (packed <<< 64) ||| bound
  return (scalar data offset, packed)

elab "verifyScoredSlab " index:num "," lo:num "," hi:num "," src:num "," net:num : command => liftTermElabM do
  let idx:=index.getNat
  let lo:=lo.getNat
  let hi:=hi.getNat
  let src:=src.getNat
  let some dir:=(System.FilePath.mk (←getFileName)).parent | throwError "missing source directory"
  let data←IO.FS.readBinFile (dir/".."/".."/"dyadic-data"/"scored-sieve-maxima.bin")
  unless data.size==240*1025*8 && idx<240 do throwError "incorrect number of slab witnesses"
  let (minus,buf) := readSlabBounds data idx 1
  let saved:=Name.str (Name.str (``at0).getPrefix s!"Block{src}") s!"at{hi}"
  let info←getConstInfo saved
  let some (_,_,s):=info.type.bindingDomain!.eq? | throwError "expected an entry state"
  let some (_,_,w):=info.type.bindingBody!.eq? | throwError "expected an exit state"
  let yes←mkEqRefl (mkConst ``Bool.true)
  let proof:=mkAppN (mkConst ``slab_from_quote)
    (#[mkRawNatLit src, mkRawNatLit lo, mkRawNatLit hi, mkRawNatLit minus,
      ProofNumeral.encode buf 4096, mkRawNatLit net.getNat, s.appArg!, w.appArg!, mkConst saved, yes, yes])
  let result:=mkApp2 (mkConst ``SlabClaim) (mkRawNatLit lo) (mkRawNatLit hi)
  addDecl (.thmDecl {name:=Name.str (←getCurrNamespace) s!"slab{idx}",type:=←mkArrow info.type.bindingDomain! result,value:=proof,levelParams:=[]})

end LegendreP2.ScoredSieve.Model
