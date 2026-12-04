import LegendreP2.ScoredSieveSlabReplay

/-!
This module reads only the proof terms of the compiled Legendre slab
certificates. Keeping it independent of the analytic comparison helps
bound memory while checking many slabs.
-/

namespace OppermannP2.TailA10Upstream

open LegendreP2 ScoredSieve.Model Rosser.Groups.VectorWords

/-- Numerical evidence for one Slab, independent of the physical height. -/
def Certified (lo hi : ℕ) : Prop :=
  ∃ (w : Words) (minus bounds target : ℕ), run hi = some w ∧
    totalsOK lo hi minus bounds target w = true ∧
    (List.range 1024).all (markOK lo hi w.upper bounds) = true

private theorem cert_of_quote (entry lo hi minus bounds target : ℕ) (s w : Words)
    (transition : run entry=some s → run hi=some w)
    (total : totalsOK lo hi minus bounds target w=true)
    (marks : (List.range 1024).all (markOK lo hi w.upper bounds)=true)
    (before : run entry=some s) : Certified lo hi :=
  ⟨w, minus, bounds, target, transition before, total, marks⟩

open Lean Elab Term Command Meta

private def quotedSlab (i : ℕ) : TermElabM (Expr × Expr × ℕ) := do
  let model := (``LegendreP2.ScoredSieve.Model.slab_from_quote).getPrefix
  let original := Name.str (Name.str model "Certificates") s!"slab{i}"
  let .thmInfo info ← getConstInfo original | throwError "expected an upstream slab theorem"
  let proof := info.value.consumeMData
  let args := proof.getAppArgs
  unless proof.getAppFn.constName? == some ``LegendreP2.ScoredSieve.Model.slab_from_quote && args.size == 11 do
    throwError "unexpected proof form for upstream slab {i}"
  let some entry := args[0]!.rawNatLit? | throwError "missing slab entry address"
  let claim := mkApp2 (mkConst ``Certified) args[1]! args[2]!
  let type ← mkArrow info.type.bindingDomain! claim
  return (type, mkAppN (mkConst ``cert_of_quote) args, entry)

/-- Read the separately checked numerical premises of an upstream slab theorem. -/
elab "reuseA10Slab " index:num " as " label:ident : command => liftTermElabM do
  let (type, proof, entry) ← quotedSlab index.getNat
  let before := Name.str ((``LegendreP2.ScoredSieve.Model.at0).getPrefix) s!"at{entry}"
  let name := (←getCurrNamespace) ++ label.getId
  addDecl (.thmDecl {name, levelParams:=[], type:=type.bindingBody!, value:=mkApp proof (mkConst before)})

/-- Keep the already checked entry checkpoint separate while transcribing
the numerical proof, so each batch imports just its own block. -/
elab "reuseA10SlabFromEntry " index:num " as " label:ident : command => liftTermElabM do
  let (type, proof, _) ← quotedSlab index.getNat
  addDecl (.thmDecl {name:= (←getCurrNamespace) ++ label.getId, levelParams:=[], type, value:=proof})

end OppermannP2.TailA10Upstream
