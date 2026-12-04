import OppermannP2.HalfJointRefinedFamilyPrices

/-! Decode the proposed stage runs and reduce the price certificate in
separate kernel-checked blocks. The exported proof uses `check_join`. -/

namespace OppermannP2.HalfJoint.RefinedFamily

open Lean Elab Term Meta
open LegendreP2.Joint.Packed (chooseAt)

set_option compiler.relaxedMetaCheck true

private partial def stageTree (runs : Array (ℕ×ℕ)) (score : Lean.Expr)
    (first limit : ℕ) : Lean.Expr :=
  if limit ≤ first+1 then mkNatLit runs[first]!.2 else
    let middle := first+(limit-first)/2
    mkApp4 (mkConst ``chooseAt) score (mkNatLit runs[middle]!.1)
      (stageTree runs score first middle) (stageTree runs score middle limit)

elab "refinedPicks% " file:str : term => do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing source directory"
  let bytes ← IO.FS.readBinFile (dir / ".." / "data" / file.getString)
  unless 0 < bytes.size && bytes.size % 4 == 0 do
    throwError "invalid refined stage run length"
  let u16 (i : ℕ) := bytes[i]!.toNat + 256*bytes[i+1]!.toNat
  let runs := (Array.range (bytes.size/4)).map fun i => (u16 (4*i),u16 (4*i+2))
  withLocalDeclD `k (mkConst ``Nat) fun score =>
    mkLambdaFVars #[score] (stageTree runs score 0 runs.size)

private structure Inputs where
  geometry : Lean.Expr
  high : Lean.Expr
  picked : Lean.Expr
  price : Lean.Expr

private def Inputs.args (inputs : Inputs) : Array Lean.Expr :=
  #[inputs.geometry,inputs.high,inputs.picked,inputs.price]

private partial def checkedBlock (tag : Name) (inputs : Inputs) (start length : ℕ) :
    TermElabM Lean.Expr := do
  let name := Name.str tag s!"block{start}_{length}"
  let yes := Lean.mkConst ``Bool.true
  let call := mkAppN (mkConst ``check) (inputs.args ++ #[mkNatLit start,mkNatLit length])
  let claim ← mkEq call yes
  let proof ← if length ≤ 32 then mkEqRefl yes else do
    let left := length/2
    let right := length-left
    let front ← checkedBlock tag inputs start left
    let back ← checkedBlock tag inputs (start+left) right
    pure (mkAppN (mkConst ``check_join) (inputs.args ++
      #[mkNatLit start,mkNatLit left,mkNatLit right,front,back]))
  addDecl (.thmDecl {name,type:=claim,value:=proof,levelParams:=[]})
  return mkConst name

elab "refinedCheck% " geo:term "," high:num "," selected:term "," quotes:term "," start:num "," length:num : term => do
  let g ← elabTermAndSynthesize geo (some (mkConst ``Geometry))
  let funType ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
  let pick ← elabTermAndSynthesize selected (some funType)
  let price ← elabTermAndSynthesize quotes (some funType)
  checkedBlock ((← getCurrNamespace) ++ `refinedCheck) ⟨g,mkNatLit high.getNat,pick,price⟩
    start.getNat length.getNat

end OppermannP2.HalfJoint.RefinedFamily
