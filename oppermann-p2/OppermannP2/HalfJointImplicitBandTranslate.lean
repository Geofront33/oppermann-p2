import OppermannP2.HalfJointImplicitBandPrices

/-! A translated score row can reuse a checked quotation when it selects
the same stage and absolute lane. Its new height changes only the affine
factor multiplying the positive hard-table entry. -/

namespace OppermannP2.HalfJoint.ImplicitJoint.Band.Translate

open LegendreP2 FiniteSieve Joint.Packed
open Joint (linear)
open SimdWords (digit)
open private tilt_nonnegative from OppermannP2.HalfJointImplicitBand

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure Shift {G₀ G : Geometry} (old : Row G₀) (next : Row G) (lanes : ℕ) : Prop where
  lower : G₀.lo+4*lanes=G.lo
  higher : old.hi≤next.hi

private theorem address_translate {G₀ G : Geometry} {old : Row G₀} {next : Row G} {lanes : ℕ}
    (shift : Shift old next lanes) (j : ℕ) :
    address G (4*(j+lanes)) = address G₀ (4*j) := by
  have a := G.offset_eq
  have b := G₀.offset_eq
  have lo := shift.lower
  have g := G.limit
  have g₀ := G₀.limit
  unfold Geometry.shift at a b
  unfold address
  omega

def adjustment {G₀ G : Geometry} (old : Row G₀) (next : Row G) (lanes : ℕ) (s : State) (j : ℕ) : ℤ :=
  let difference := (next.height:ℤ)-old.height-4*lanes
  if difference = 0 then 0 else difference*digit s.hard.a (address G (4*j))

private theorem adjustment_eq {G₀ G : Geometry} (old : Row G₀) (next : Row G) (lanes : ℕ)
    (s : State) (j : ℕ) : adjustment old next lanes s j =
      ((next.height:ℤ)-old.height-4*lanes)*digit s.hard.a (address G (4*j)) := by
  unfold adjustment
  dsimp only
  split <;> simp_all

theorem raw_translate {G₀ G : Geometry} {old : Row G₀} {next : Row G} {lanes : ℕ}
    (shift : Shift old next lanes) (s : State) (j : ℕ) :
    raw next s (4*(j+lanes)) = raw old s (4*j)+adjustment old next lanes s (j+lanes) := by
  have addr := address_translate shift j
  have p₀ := tilt_nonnegative old (4*j)
  have p := tilt_nonnegative next (4*(j+lanes))
  rw [adjustment_eq]
  unfold raw
  dsimp only
  rw [addr] at p ⊢
  simp only [linear, ite_eq_left p₀, ite_eq_left p]
  push_cast
  ring

theorem quote_translate {G₀ G : Geometry} {old : Row G₀} {next : Row G} {lanes : ℕ}
    (shift : Shift old next lanes) {states : ℕ→State} {cap i j : ℕ} {oldPrice price : ℕ→ℕ}
    (read : Quote old states cap oldPrice i (4*j))
    (paid : (old.height:ℤ)*oldPrice (4*j)+adjustment old next lanes (states i) (j+lanes) ≤
      (next.height:ℤ)*price (4*(j+lanes))) : Quote next states cap price i (4*(j+lanes)) := by
  obtain ⟨capFits,tooEarly,available,quoted⟩ := read
  have high := shift.higher
  have hm := old.heightFits
  have hn := next.heightFits
  refine ⟨capFits,by omega,by unfold Row.height at *; omega,?_⟩
  rw [raw_translate shift]
  exact (add_le_add quoted le_rfl).trans paid

def Inherited {G₀ G : Geometry} (old : Row G₀) (next : Row G) (states : ℕ→State) (lanes : ℕ)
    (oldPick oldPrice picked price : ℕ→ℕ) (j : ℕ) : Prop :=
  480 ≤ j-lanes ∧ j-lanes < (old.height+3)/4 ∧ picked (4*j)=oldPick (4*(j-lanes)) ∧
  (old.height:ℤ)*oldPrice (4*(j-lanes))+adjustment old next lanes (states (picked (4*j))) j ≤
    (next.height:ℤ)*price (4*j)

instance {G₀ G : Geometry} (old : Row G₀) (next : Row G) (states : ℕ→State) (lanes : ℕ)
    (oldPick oldPrice picked price : ℕ→ℕ) (j : ℕ) :
    Decidable (Inherited old next states lanes oldPick oldPrice picked price j) := by
  unfold Inherited
  infer_instance

def check {G₀ G : Geometry} (old : Row G₀) (next : Row G) (states : ℕ→State) (cap lanes : ℕ)
    (oldPick oldPrice picked price : ℕ→ℕ) (first count : ℕ) : Bool :=
  (List.range' first count).all fun j =>
    if Inherited old next states lanes oldPick oldPrice picked price j then true
    else decide (Quote next states cap price (picked (4*j)) (4*j))

theorem check_join {G₀ G : Geometry} {old : Row G₀} {next : Row G} {states : ℕ→State} {cap lanes : ℕ}
    {oldPick oldPrice picked price : ℕ→ℕ} {first left right : ℕ}
    (front : check old next states cap lanes oldPick oldPrice picked price first left=true)
    (back : check old next states cap lanes oldPick oldPrice picked price (first+left) right=true) :
    check old next states cap lanes oldPick oldPrice picked price first (left+right)=true := by
  unfold check at *
  rw [←List.range'_append_1,List.all_append,front,back,Bool.true_and]

theorem check_of_translate {G₀ G : Geometry} {old : Row G₀} {next : Row G} {states : ℕ→State}
    {cap lanes : ℕ} {oldPick oldPrice picked price : ℕ→ℕ} {first count : ℕ}
    (shift : Shift old next lanes)
    (oldChecked : Band.check old states cap oldPick oldPrice 480 ((old.height+3)/4-480)=true)
    (checked : check old next states cap lanes oldPick oldPrice picked price first count=true) :
    Band.check next states cap picked price first count=true := by
  apply List.all_eq_true.mpr
  intro j hj
  have read := List.all_eq_true.mp checked j hj
  by_cases inherit : Inherited old next states lanes oldPick oldPrice picked price j
  · obtain ⟨lo,hi,same,paid⟩ := inherit
    have found := of_decide_eq_true
      (List.all_eq_true.mp oldChecked (j-lanes) (List.mem_range'_1.mpr ⟨lo,by omega⟩))
    apply decide_eq_true
    have addr : j-lanes+lanes=j := by omega
    rw [←same] at found
    simpa only [addr] using quote_translate shift found (by simpa only [addr] using paid)
  · simpa only [ite_eq_right inherit] using read

section Replay

open Lean Elab Term Meta

private partial def quoteBlock (tag : Name) (args : Array Lean.Expr) (first count : ℕ) : TermElabM Lean.Expr := do
  let name := Name.str tag s!"part{first}_{count}"
  let yes := Lean.mkConst ``Bool.true
  let claim ← mkEq (mkAppN (Lean.mkConst ``OppermannP2.HalfJoint.ImplicitJoint.Band.Translate.check)
    (args++#[mkNatLit first,mkNatLit count])) yes
  let proof ← if count ≤ 16 then mkEqRefl yes else do
    let left := count/2
    let right := count-left
    let front ← quoteBlock tag args first left
    let back ← quoteBlock tag args (first+left) right
    pure (mkAppN (Lean.mkConst ``OppermannP2.HalfJoint.ImplicitJoint.Band.Translate.check_join)
      (args++#[mkNatLit first,mkNatLit left,mkNatLit right,front,back]))
  addDecl (.thmDecl {name,type:=claim,value:=proof,levelParams:=[]})
  return Lean.mkConst name

elab "implicitTranslatedBandQuotes% " oldGeo:term "," nextGeo:term "," oldRow:term "," nextRow:term ","
    table:term "," cap:num "," lanes:num "," oldPicks:term "," oldFees:term "," newPicks:term ","
    newFees:term "," first:num "," count:num : term => do
  let g₀ ← elabTermAndSynthesize oldGeo (some (Lean.mkConst ``Geometry))
  let g ← elabTermAndSynthesize nextGeo (some (Lean.mkConst ``Geometry))
  let old ← elabTermAndSynthesize oldRow (some (mkApp (Lean.mkConst ``OppermannP2.HalfJoint.ImplicitJoint.Band.Row) g₀))
  let next ← elabTermAndSynthesize nextRow (some (mkApp (Lean.mkConst ``OppermannP2.HalfJoint.ImplicitJoint.Band.Row) g))
  let tableType ← mkArrow (Lean.mkConst ``Nat) (Lean.mkConst ``LegendreP2.Joint.Packed.State)
  let table ← elabTermAndSynthesize table (some tableType)
  let fnType ← mkArrow (Lean.mkConst ``Nat) (Lean.mkConst ``Nat)
  let oldPick ← elabTermAndSynthesize oldPicks (some fnType)
  let oldPrice ← elabTermAndSynthesize oldFees (some fnType)
  let picked ← elabTermAndSynthesize newPicks (some fnType)
  let price ← elabTermAndSynthesize newFees (some fnType)
  quoteBlock ((← getCurrNamespace) ++ `implicitTranslatedReplay)
    #[g₀,g,old,next,table,mkNatLit cap.getNat,mkNatLit lanes.getNat,oldPick,oldPrice,picked,price]
    first.getNat count.getNat

end Replay

#print axioms check_of_translate

end OppermannP2.HalfJoint.ImplicitJoint.Band.Translate
