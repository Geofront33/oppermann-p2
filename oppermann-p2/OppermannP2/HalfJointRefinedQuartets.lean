import OppermannP2.HalfJointRefinedFamilyReplay

/-! The first score in each four-score group bounds the affine fee at
the other three scores, which share its marked column and address. -/

namespace OppermannP2.HalfJoint.RefinedFamily

open LegendreP2 FiniteSieve
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Packed (amount)
open Lean Elab Term Meta

noncomputable section

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option compiler.relaxedMetaCheck true

def shareFour (f : ℕ → ℕ) (k : ℕ) : ℕ := f (4*(k/4))

private theorem shareFour_same (f : ℕ → ℕ) (k : ℕ) : shareFour f (4*(k/4))=shareFour f k := by
  unfold shareFour
  rw [Nat.mul_div_cancel_left _ (by decide)]

private theorem address_same (G : Geometry) (k : ℕ) : address G (4*(k/4))=address G k := by
  unfold address
  omega

private theorem tilt_nonneg (G : Geometry) {hi : ℕ} (wide : G.low ≤ hi) (hhi : 336 ≤ hi) (k : ℕ) :
    0 ≤ (height hi:ℤ)-k-amount 0 (address G k) := by
  have shape : G.low+4*G.offset=25728 := by
    unfold Geometry.low Geometry.shift
    have := G.inside
    omega
  have castShape : (G.low:ℤ)+4*(G.offset:ℤ)=25728 := by exact_mod_cast shape
  have heightI : (height hi:ℤ)=(hi:ℤ)-336 := by
    unfold height
    rw [Nat.cast_sub hhi,Nat.cast_ofNat]
  have rounded : k+1≤4*((k+4)/4) := by omega
  unfold address amount Joint.Packed.intercept Joint.Packed.Y
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,heightI]
  omega

private theorem raw_mono (G : Geometry) {hi : ℕ} (wide : G.low ≤ hi) (hhi : 336 ≤ hi) (i k : ℕ) :
    raw (height hi) i (address G k) k ≤ raw (height hi) i (address G k) (4*(k/4)) := by
  let x := address G k
  let c := LegendreP2.Joint.Packed.Refined.columns i
  have current : 0 ≤ (height hi:ℤ)-k-amount 0 x := tilt_nonneg G wide hhi k
  have preceding : 0 ≤ (height hi:ℤ)-(4*(k/4):ℕ)-amount 0 x := by omega
  unfold raw
  change (c.marked.cell x:ℤ)-Joint.Packed.bias +
    linear ((height hi:ℤ)-k-amount 0 x) (c.positive.cell x) (-(c.lower.cell x:ℤ)) ≤
      (c.marked.cell x:ℤ)-Joint.Packed.bias +
        linear ((height hi:ℤ)-(4*(k/4):ℕ)-amount 0 x) (c.positive.cell x) (-(c.lower.cell x:ℤ))
  simp only [linear,ite_eq_left current,ite_eq_left preceding]
  apply add_le_add (le_refl _)
  exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)

theorem admissible_four (G : Geometry) {hi : ℕ} {picked price : ℕ → ℕ} {k : ℕ}
    (wide : G.low ≤ hi) (hhi : 336 ≤ hi)
    (tested : admissible G hi (shareFour picked) (shareFour price) (4*(k/4))) :
    admissible G hi (shareFour picked) (shareFour price) k := by
  unfold admissible at tested ⊢
  rw [shareFour_same picked,shareFour_same price,address_same] at tested
  exact ⟨tested.1,tested.2.1.trans (by omega),tested.2.2.1,
    (raw_mono G wide hhi (shareFour picked k) k).trans tested.2.2.2⟩

def checkFour (G : Geometry) (hi : ℕ) (picked price : ℕ → ℕ) (start length : ℕ) : Bool :=
  (List.range' start length).all (fun j => decide (admissible G hi (shareFour picked) (shareFour price) (4*j)))

theorem checkFour_join {G : Geometry} {hi : ℕ} {picked price : ℕ → ℕ} {start left right : ℕ}
    (before : checkFour G hi picked price start left = true)
    (after : checkFour G hi picked price (start+left) right = true) :
    checkFour G hi picked price start (left+right) = true := by
  unfold checkFour at *
  rw [← List.range'_append_1,List.all_append,before,after,Bool.true_and]

theorem full_of_four (G : Geometry) {hi : ℕ} {picked price : ℕ → ℕ}
    (wide : G.low ≤ hi) (hY : 2048 ≤ height hi) (aligned : 4 ∣ height hi)
    (subtest : checkFour G hi picked price 512 ((height hi-2048)/4) = true) :
    check G hi (shareFour picked) (shareFour price) 2048 (height hi-2048) = true := by
  have hhi : 336 ≤ hi := by unfold height at hY; omega
  have integer : 4*((height hi-2048)/4)=height hi-2048 := by
    exact Nat.mul_div_cancel' (Nat.dvd_sub aligned (by decide))
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨low,high⟩ := List.mem_range'_1.mp hk
  have hk' : k/4 ∈ List.range' 512 ((height hi-2048)/4) :=
    List.mem_range'_1.mpr ⟨by omega,by omega⟩
  have h := of_decide_eq_true (List.all_eq_true.mp subtest _ hk')
  exact decide_eq_true (admissible_four G wide hhi h)

private partial def fourBlock (tag : Name) (inputs : Array Lean.Expr) (start length : ℕ) :
    TermElabM Lean.Expr := do
  let name := Name.str tag s!"block{start}_{length}"
  let yes := Lean.mkConst ``Bool.true
  let call := mkAppN (mkConst ``checkFour) (inputs ++ #[mkNatLit start,mkNatLit length])
  let claim ← mkEq call yes
  let proof ← if length ≤ 32 then mkEqRefl yes else do
    let left := length/2
    let right := length-left
    let front ← fourBlock tag inputs start left
    let back ← fourBlock tag inputs (start+left) right
    pure (mkAppN (mkConst ``checkFour_join) (inputs ++
      #[mkNatLit start,mkNatLit left,mkNatLit right,front,back]))
  addDecl (.thmDecl {name,type:=claim,value:=proof,levelParams:=[]})
  return mkConst name

elab "refinedCheckFour% " geo:term "," high:num "," selected:term "," quotes:term "," start:num "," length:num : term => do
  let g ← elabTermAndSynthesize geo (some (mkConst ``Geometry))
  let funType ← mkArrow (mkConst ``Nat) (mkConst ``Nat)
  let pick ← elabTermAndSynthesize selected (some funType)
  let price ← elabTermAndSynthesize quotes (some funType)
  fourBlock ((← getCurrNamespace) ++ `refinedCheckFour) #[g,mkNatLit high.getNat,pick,price]
    start.getNat length.getNat

end
end OppermannP2.HalfJoint.RefinedFamily
