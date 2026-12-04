import OppermannP2.Analytic.AdaptiveD9BandPairSlack
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.PairRoutes
import OppermannP2.Analytic.AdaptiveD9CompactBand2124Through2138.PairIndex

/-! The same fixed pair geometry is valid on both parities and is checked
only at the initial height. -/

namespace OppermannP2.AdaptiveD9CompactBand2124Through2138

open AdaptivePairSpatialWord
open AdaptivePairRepriced (Choice profile)
open BrunBudget

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def pairExpressionFor (i : ℕ) (c : Choice) : PairExpression :=
  spatialExpression 207 c.p c.q c.level (fun k => (profile c k).2) (pairRoute i)

def PairRouteGeometry (i : ℕ) (c : Choice) : Prop :=
  48≤c.p ∧ 48≤c.q ∧ 109≤c.p+c.q ∧ c.p+c.q≤173 ∧
    (pairExpressionFor i c).Fits 2124 ∧ ∀ k : Fin 15, (profile c (k.val+1)).2≤unit

private def pairRouteCheck (i : ℕ) (c : Choice) : Bool :=
  Nat.ble 48 c.p && Nat.ble 48 c.q && Nat.ble 109 (c.p+c.q) && Nat.ble (c.p+c.q) 173 &&
    (pairExpressionFor i c).fitsCheck 2124 && c.support.toList.all (fun v => Nat.ble v.2 unit)

private theorem routeCheck_sound {i : ℕ} {c : Choice} (passed : pairRouteCheck i c=true) : PairRouteGeometry i c := by
  simp only [pairRouteCheck,Bool.and_eq_true_iff,Nat.ble_eq,and_assoc] at passed
  obtain ⟨p,q,lo,hi,form,support⟩ := passed
  refine ⟨p,q,lo,hi,PairExpression.fitsCheck_sound form,?_⟩
  intro k
  unfold profile
  cases chosen : c.support[k.val+1-1]? with
  | none => exact Nat.zero_le unit
  | some v =>
    change v.2≤unit
    have located : c.support.toList[k.val+1-1]?=some v := by simpa only [Array.getElem?_toList] using chosen
    have member : v∈c.support.toList := List.mem_of_getElem? located
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp support v member)

def PairGeometryBlock (start count : ℕ) : Prop :=
  ((choiceData.extract start (start+count)).toList.zipIdx start).all
    (fun item => pairRouteCheck item.2 item.1)=true

instance (start count : ℕ) : Decidable (PairGeometryBlock start count) := by
  unfold PairGeometryBlock
  infer_instance

set_option maxHeartbeats 1000000 in
theorem routeGeometry_of_block {start count : ℕ} {i : Fin 709} (checked : PairGeometryBlock start count)
    (lo : start ≤ i.val) (upper : i.val < start+count) : PairRouteGeometry i.val (routeChoice i) := by
  have size : 709 ≤ choiceData.size := by decide +kernel
  have fit : i.val < choiceData.size := i.isLt.trans_le size
  have read : (choiceData.extract start (start+count))[i.val-start]?=some (routeChoice i) := by
    have live : i.val-start < min (start+count) choiceData.size - start :=
      Nat.sub_lt_sub_right lo (lt_min upper fit)
    rw [Array.getElem?_extract_of_lt live]
    have idx : start+(i.val-start)=i.val := Nat.add_sub_of_le lo
    simp only [idx,routeChoice,getElem!_pos choiceData i.val fit]
  have member : (routeChoice i,i.val) ∈ (choiceData.extract start (start+count)).toList.zipIdx start :=
    List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨lo,by simpa only [Array.getElem?_toList] using read⟩
  have geometryWord : pairRouteCheck i.val (routeChoice i)=true :=
    List.all_eq_true.mp checked (routeChoice i,i.val) member
  exact routeCheck_sound (i:=i.val) (c:=routeChoice i) geometryWord

#print axioms routeGeometry_of_block

end OppermannP2.AdaptiveD9CompactBand2124Through2138
