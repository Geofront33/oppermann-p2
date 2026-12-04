import OppermannP2.HalfJointImplicitBandTranslate

/-! Translate the high-score quotations of a checked reference row of the same width. -/

namespace OppermannP2.HalfJoint.ImplicitJoint.Band

open LegendreP2 FiniteSieve Joint.Packed

set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 2000000

def sharedPick (lanes cut : ℕ) (newPick oldPick : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k/4<cut then newPick (4*(k/4)) else oldPick (4*(k/4-lanes))

def sharedFee (lanes cut oldHeight newHeight : ℕ) (newFee oldFee : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j<cut then newFee j else (oldHeight*oldFee (4*(j-lanes))) ⌈/⌉ newHeight

theorem check_of_shared_tail {G₀ G : Geometry} {old : Row G₀} {next : Row G}
    {states : ℕ → State} {cap lanes cut : ℕ} {oldPick oldFee newPick newFee : ℕ → ℕ}
    (shift : Translate.Shift old next lanes) (height : next.height=old.height+4*lanes)
    (first : 480+lanes ≤ cut) (space : cut ≤ (next.height+3)/4)
    (donor : check old states cap oldPick oldFee 480 ((old.height+3)/4-480)=true)
    (head : check next states cap newPick (fun k=>newFee (k/4)) 480 (cut-480)=true) :
    check next states cap (sharedPick lanes cut newPick oldPick)
      (fun k=>sharedFee lanes cut old.height next.height newFee oldFee (k/4))
      480 ((next.height+3)/4-480)=true := by
  apply List.all_eq_true.mpr
  intro j member
  obtain ⟨base,room⟩ := List.mem_range'_1.mp member
  have oldTall := old.height_floor
  have div : 4*j/4=j := Nat.mul_div_cancel_left j (by decide)
  by_cases early : j<cut
  · have checked := of_decide_eq_true (List.all_eq_true.mp head j
      (List.mem_range'_1.mpr ⟨base,by omega⟩))
    apply decide_eq_true
    simpa only [sharedPick,sharedFee,Quote,div,ite_eq_left early] using checked
  · let i := j-lanes
    have live : i+lanes=j := by dsimp [i]; omega
    have oldFits : 480 ≤ i ∧ i<480+((old.height+3)/4-480) := by dsimp [i]; omega
    have checked := of_decide_eq_true (List.all_eq_true.mp donor i (List.mem_range'_1.mpr oldFits))
    have heightInt : (next.height:ℤ) = old.height+4*lanes := by exact_mod_cast height
    have noAdjustment :
        Translate.adjustment old next lanes (states (oldPick (4*i))) (i+lanes)=0 := by
      simp [Translate.adjustment,heightInt]
    have positive : 0<next.height := (by decide : 0<2816).trans_le next.height_floor
    have rounded : old.height*oldFee (4*i) ≤ next.height*((old.height*oldFee (4*i)) ⌈/⌉ next.height) := by
      simpa only [smul_eq_mul,mul_comm] using
        (le_smul_ceilDiv (a:=next.height) (b:=old.height*oldFee (4*i)) positive)
    have toInt : (old.height:ℤ)*oldFee (4*i) ≤
        (next.height:ℤ)*((old.height*oldFee (4*i)) ⌈/⌉ next.height : ℕ) := by exact_mod_cast rounded
    have translated := Translate.quote_translate (states:=states)
      (price:=fun k=>sharedFee lanes cut old.height next.height newFee oldFee (k/4))
      shift checked (by
        rw [noAdjustment,add_zero,live,div]
        simpa only [sharedFee,ite_eq_right early,i] using toInt)
    apply decide_eq_true
    rw [live] at translated
    simpa only [sharedPick,div,ite_eq_right early,i] using translated

#print axioms check_of_shared_tail

end OppermannP2.HalfJoint.ImplicitJoint.Band
