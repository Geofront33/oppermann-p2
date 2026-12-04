module

public import LegendreP2.GreavesWheelBandBase
public meta import LegendreP2.GreavesWheelBandBase
public meta import LegendreP2.Grid

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Greaves.Wheel.Full
open Lean Elab Term Command Meta
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private partial def bandTree (xs : Array (ℕ×Band)) (a n : ℕ) : Expr := Id.run do
  if n≤1 then
    let v:=xs[a]!.2
    return mkApp (mkConst ``Bands.leaf) (mkApp2 (mkConst ``Band.mk) (mkNatLit v.low) (mkNatLit v.high))
  let m:=n/2
  return mkApp3 (mkConst ``Bands.split) (mkNatLit xs[a+m]!.1)
    (bandTree xs a m) (bandTree xs (a+m) (n-m))

/-- Propose an exact suffix envelope at each queried mesh index and at every
half-integer radius. Each leaf is verified on every one of its integer cells. -/
elab "wheelBandTree%" : term => do
  let some dir:=(System.FilePath.mk (←getFileName)).parent | throwError "missing source directory"
  let data←IO.FS.readBinFile (dir/".."/"greaves-data"/"wheel2310.bin")
  unless data.size=4622*8 do throwError "wrong corner-table shape"
  let base:=fun (j side : ℕ)=>Id.run do
    let mut x:=0
    for b in [:4] do x:=x ||| (data[8*j+4*side+b]!.toNat <<< (8*b))
    return x
  let l:=(Array.range 4622).map (base · 0)
  let h:=(Array.range 4622).map (base · 1)
  let mut cuts:=Array.replicate (boundMax+1) false
  for i in [:2561] do
    let x:=Grid.upper ((i:ℤ)-2048)
    let j:=64*Grid.Q/x
    if j<boundMax then cuts:=cuts.set! j true
  let mut lower:=far.low
  let mut upper:=far.high
  let mut items : Array (ℕ×Band):=#[]
  for i in [1:boundMax] do
    let j:=boundMax-i
    let k:=j/64;let rem:=j%64
    let lo:=blendNat l[k]! l[k+1]! rem
    let hi:=blendNat h[k]! h[k+1]! (rem+1)
    lower:=min lower (Grid.Q*128*lo/((j+1)^2))
    upper:=max upper (Elementary.up (Grid.Q*128*hi) (j^2))
    if j=1 || rem=0 || cuts[j]! then items:=items.push (j,⟨lower,upper⟩)
  let sorted:=items.reverse
  return bandTree sorted 0 sorted.size

def table : Bands := wheelBandTree%

private def checkedType (t : Expr) (a b : ℕ) : MetaM Expr :=
  mkEq (mkAppN (mkConst ``Bands.check) #[mkConst ``Grid.Q,mkConst ``lower,mkConst ``upper,t,mkNatLit a,mkNatLit b])
    (mkConst ``Bool.true)

private partial def certifyTree (ns : Name) (t : Expr) (a b depth : ℕ) : TermElabM (Expr×Expr) := do
  let tag:=ns++Name.mkSimple s!"part{a}to{b}"
  let mut value:=t
  let mut proof←mkEqRefl (mkConst ``Bool.true)
  if depth<8 then
    if t.getAppFn.constName?==some ``Bands.split then
      let #[ce,left,right]:=t.getAppArgs | throwError "invalid split"
      let some cut←getNatValue? (←withTransparency .all (whnf ce)) | throwError "expected natural cut, got {ce}"
      let (l,hl)←certifyTree ns left a (cut-1) (depth+1)
      let (r,hr)←certifyTree ns right cut b (depth+1)
      value:=mkApp3 (mkConst ``Bands.split) ce l r
      proof:=mkAppN (mkConst ``checked_join) #[mkNatLit a,mkNatLit b,ce,l,r,proof,proof,hl,hr]
  addDecl (forceExpose := true) (.defnDecl {name:=tag,type:=mkConst ``Bands,value,levelParams:=[],hints:=.regular 1,safety:=.safe})
  let p:=tag++`checked
  addDecl (.thmDecl {name:=p,type:=←checkedType (mkConst tag) a b,value:=proof,levelParams:=[]})
  return (mkConst tag,mkConst p)

elab "certifyWheelBands%" : command => liftTermElabM do
  let .defnInfo info←getConstInfo ``table | throwError "expected concrete wheel table"
  let (_,certificate)←certifyTree (←getCurrNamespace) info.value 1 (boundMax-1) 0
  let decl:Name:=(←getCurrNamespace)++`all_bands
  addDecl (.thmDecl {name:=decl,type:=←checkedType (mkConst ``table) 1 (boundMax-1),value:=certificate,levelParams:=[]})

certifyWheelBands%

theorem includes_far : (table.get (boundMax-1)).covers far := by decide +kernel

end LegendreP2.Greaves.Wheel.Full
