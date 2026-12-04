import OppermannP2.HalfJointImplicitBand
import OppermannP2.HalfJointImplicitFirstPrices
import OppermannP2.HalfJointRefinedFamilyReplay

/-! Kernel certificates for a row's four-score quotations and marked sum. -/

namespace OppermannP2.HalfJoint.ImplicitJoint.Band

open LegendreP2 FiniteSieve BuchstabRead Joint.Packed
open SimdWords (digit)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open JointDusart (TailTheta mass_edge_of_theta)
open ImplicitGroups (MassEdgeBound)
open HalfGreaves (MarkPrefixBound mark_prefix_error)

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [local irreducible] roughWord

instance {G : Geometry} (R : Row G) (states : ℕ→State) (cap : ℕ) (price : ℕ→ℕ) (i k : ℕ) :
    Decidable (Quote R states cap price i k) := by unfold Quote; infer_instance

def check {G : Geometry} (R : Row G) (states : ℕ→State) (cap : ℕ)
    (picked price : ℕ→ℕ) (first count : ℕ) : Bool :=
  (List.range' first count).all fun j => decide (Quote R states cap price (picked (4*j)) (4*j))

theorem check_join {G : Geometry} {R : Row G} {states : ℕ→State} {cap : ℕ}
    {picked price : ℕ→ℕ} {first left right : ℕ} (front : check R states cap picked price first left=true)
    (back : check R states cap picked price (first+left) right=true) :
    check R states cap picked price first (left+right)=true := by
  unfold check at *
  rw [←List.range'_append_1,List.all_append,front,back,Bool.true_and]

theorem word_of_scan {Y : ℕ} {f : ℕ→ℕ} {result : ℕ×ℕ} {small : ℕ}
    (scan : ScanCert (fun k=>f (2816+k)) 0 (Y-2816) (0,0) result)
    (bank : BuchstabTwoCut.smallFee f (SimdReadData.flatBins 15)=small) :
    markWord 15 Y f=small+(result.2+Elementary.up (400000*result.1) ((69*22)^3)) := by
  unfold ScanCert at scan
  rw [scanFrom_zero] at scan
  simp only [markWord,BuchstabTwoCut.highFee,←SimdReadData.flatBins_eq (k:=15)
    (by decide) (by decide),bank,scan]

theorem holdsAt_of_check_of_mass {G : Geometry} (R : Row G)
    (massBound : MassEdgeBound) (prefixError : MarkPrefixBound)
    {n cap roughCost marks : ℕ} {states : ℕ→State} {picked price : ℕ→ℕ}
    (row : InFiniteScore G.lo R.hi n)
    (init : Family.start roughWord=some (states 0))
    (steps : ∀ j < cap, Family.update roughWord (states j) (group j)=some (states (j+1)))
    (roughRead : digit roughWord.b G.offset=roughCost)
    (marksRead : markWord 15 R.height price=marks)
    (price_four : ∀ k, price (4*(k/4))=price k)
    (checked : check R states cap picked price 480 ((R.height+3)/4-480)=true)
    (margin : marks+squareWords G.lo R.hi 15 R.height Grid.Q<grossWord roughCost R.hi R.height) :
    HoldsAt n := by
  apply holdsAt_of_quotes_of_mass R massBound prefixError (states:=states) (picked:=fun k=>picked (4*(k/4)))
    row init steps roughRead marksRead ?_ margin
  intro k lo high
  have first : 480 ≤ k/4 := by omega
  have last : k/4<480+((R.height+3)/4-480) := by have h := R.height_floor; omega
  have quote := List.all_eq_true.mp checked (k/4) (List.mem_range'_1.mpr ⟨first,last⟩)
  exact quote_of_four (price_four k) (of_decide_eq_true quote)

theorem holdsAt_of_check {G : Geometry} (R : Row G) (theta : Theta4) (root : ThetaRoot) (tail : TailTheta)
    {n cap roughCost marks : ℕ} {states : ℕ→State} {picked price : ℕ→ℕ}
    (row : InFiniteScore G.lo R.hi n)
    (init : Family.start roughWord=some (states 0))
    (steps : ∀ j < cap, Family.update roughWord (states j) (group j)=some (states (j+1)))
    (roughRead : digit roughWord.b G.offset=roughCost)
    (marksRead : markWord 15 R.height price=marks)
    (price_four : ∀ k, price (4*(k/4))=price k)
    (checked : check R states cap picked price 480 ((R.height+3)/4-480)=true)
    (margin : marks+squareWords G.lo R.hi 15 R.height Grid.Q<grossWord roughCost R.hi R.height) :
    HoldsAt n :=
  holdsAt_of_check_of_mass R (mass_edge_of_theta root tail) (mark_prefix_error theta root)
    row init steps roughRead marksRead price_four checked margin

section Replay

open Lean Elab Term Meta

private partial def quoteBlock (tag : Name) (args : Array Lean.Expr) (first count : ℕ) :
    TermElabM Lean.Expr := do
  let name := Name.str tag s!"part{first}_{count}"
  let yes := Lean.mkConst ``Bool.true
  let claim ← mkEq (mkAppN (Lean.mkConst ``OppermannP2.HalfJoint.ImplicitJoint.Band.check)
    (args++#[mkNatLit first,mkNatLit count])) yes
  let proof ← if count ≤ 16 then mkEqRefl yes else do
    let mid := count/2
    let last := count-mid
    let front ← quoteBlock tag args first mid
    let back ← quoteBlock tag args (first+mid) last
    pure (mkAppN (Lean.mkConst ``OppermannP2.HalfJoint.ImplicitJoint.Band.check_join)
      (args++#[mkNatLit first,mkNatLit mid,mkNatLit last,front,back]))
  addDecl (.thmDecl {name,type:=claim,value:=proof,levelParams:=[]})
  return Lean.mkConst name

elab "implicitBandQuotes% " geo:term "," row:term "," table:term "," cap:num ","
    picks:term "," fees:term "," first:num "," count:num : term => do
  let geo ← elabTermAndSynthesize geo (some (Lean.mkConst ``Geometry))
  let row ← elabTermAndSynthesize row (some (mkApp (Lean.mkConst ``OppermannP2.HalfJoint.ImplicitJoint.Band.Row) geo))
  let tableType ← mkArrow (Lean.mkConst ``Nat) (Lean.mkConst ``LegendreP2.Joint.Packed.State)
  let table ← elabTermAndSynthesize table (some tableType)
  let fnType ← mkArrow (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
  let picks ← elabTermAndSynthesize picks (some fnType)
  let fees ← elabTermAndSynthesize fees (some fnType)
  quoteBlock ((← getCurrNamespace) ++ `implicitBandReplay)
    #[geo,row,table,mkNatLit cap.getNat,picks,fees] first.getNat count.getNat

end Replay

#print axioms holdsAt_of_check_of_mass

end OppermannP2.HalfJoint.ImplicitJoint.Band
