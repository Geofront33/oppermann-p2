import OppermannP2.Analytic.AdaptiveD9BandMarkerWideRange
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.AnalyticGeometry
import OppermannP2.Analytic.AdaptiveD9CompactBand2233Through2251.CommonChord

/-! Both parities use the same marked columns. The two anchors differ by
one, so the trim has slope one half in local height on both parities. -/

namespace OppermannP2.AdaptiveD9CompactBand2233Through2251

open Finset Real BrunBudget
open VariableD9MarkerBanks (cell)
open WeightedFirstMarkedData (Column)
open AdaptiveD9CompactRows.MarkersAt231 (markerBank)
open AdaptiveD9CompactMarkerBank.Extended (relativeWord)
open private sum_convex from OppermannP2.Analytic.AdaptiveD9BandColumnModel

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

noncomputable section

def markedModel (phase : Fin 2) (h : ℝ) : ℝ :=
  ∑ i∈Icc 57 252, match columns i with
    | none => 0
    | some col => columnModel packedPower 231 (2233+phase.val) i (relativeWord markerBank col.level)
        col (1091+h/2) h

def markedSlack (Y : ℝ) : ℝ :=
  ∑ i∈Icc 57 252, match columns i with
    | none => 0
    | some col => columnSlack packedPower 231 i (relativeWord markerBank col.level) col Y

theorem markedModel_convex (phase : Fin 2) : ConvexOn ℝ (Set.Ici 0) (markedModel phase) := by
  unfold markedModel
  apply sum_convex
  intro i used
  have hi := (mem_Icc.mp used).2
  obtain ⟨col,found⟩ := analytic_column i (mem_Icc.mp used).1 hi
  rw [found]
  have uk : max 231 (4*i) ≤ 1008 := max_le (by decide) (Nat.mul_le_mul_left 4 hi)
  have upper : ((max 231 (4*i):ℕ):ℝ) ≤ 1008 := by exact_mod_cast uk
  have distance : ((max 231 (4*i):ℕ):ℝ) ≤ 1091 := by linarith only [upper]
  have room : 2*(1/2:ℝ) ≤ (3*log 2/32)*(1091-((max 231 (4*i):ℕ):ℝ)) := by
    have ll : (0.69:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
    have lp : 0≤log (2:ℝ) := by positivity
    nlinarith only [ll,mul_nonneg lp (show 0 ≤ 1008-((max 231 (4*i):ℕ):ℝ) by linarith only [upper])]
  apply (column_convex packedPower 231 (2233+phase.val) i (relativeWord markerBank col.level) col
    (A:=1091) (B:=1/2) (by norm_num) distance room).congr
  intro h _
  dsimp only
  rw [show (1091:ℝ)+(1/2)*h=1091+h/2 by ring]

theorem markedModel_between (phase : Fin 2) (j : Fin (parityLength phase)) :
    let k := liftParity phase j
    (markedModel phase (2*j.val) ≤ (trim k:ℝ)*analyticMarkedFor packedPower k) ∧
    ((trim k:ℝ)*analyticMarkedFor packedPower k ≤ markedModel phase (2*j.val)+markedSlack (trim k)) := by
  let k := liftParity phase j
  obtain ⟨height,trim_eq⟩ := parity_parameters phase j
  have trim_at : trim k=1091+j.val := trim_eq
  have basic : 1091 ≤ trim k := by rw [trim_at]; exact Nat.le_add_right 1091 j.val
  have yh : 0 < trim k := (by decide : 0 < 1091).trans_le basic
  have cut : 231 ≤ trim k := (by decide : 231 ≤ 1091).trans basic
  have coord : (1091+(2*(j.val:ℝ))/2:ℝ)=trim k := by rw [trim_at]; push_cast; ring
  have applied (i : ℕ) (used : i∈Icc 57 252) :
      let current := match columns i with
        | none => 0
        | some col => columnModel packedPower 231 (2233+phase.val) i (relativeWord markerBank col.level)
          col (1091+(2*(j.val:ℝ))/2) (2*j.val)
      let slack := match columns i with
        | none => 0
        | some col => columnSlack packedPower 231 i (relativeWord markerBank col.level) col (trim k)
      current ≤ (trim k:ℝ)*markedFor packedPower k i ∧
        (trim k:ℝ)*markedFor packedPower k i ≤ current+slack := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp used
    obtain ⟨col,found⟩ := analytic_column i lo hi
    have maximum := Nat.mul_le_mul_left 4 (Nat.add_le_add_right hi 1)
    have within : 4*(i+1) ≤ trim k := maximum.trans ((by decide : 4*(252+1)≤1091).trans basic)
    have cap := analytic_spatial_cap (a:=localHeight k) lo hi (Nat.le_add_right 2233 k.val) found
    have fit (r : ℕ) (hr : r∈range col.modulusEnd) (l q : ℕ) (direct : (cell col r).method=.direct l q) :
        (cell col r).density=0 ∨ WeightedMarkedD5.exponentNumerator (2233+phase.val+2*j.val) i r ≤ -8 := by
      rw [←height]
      exact (analytic_direct_range lo hi found ⟨r,mem_range.mp hr⟩ k direct).imp id (fun h => h.2.trans (by decide))
    have resultLo := column_lower_wide_with_relative packedPower packedPower_envelope 231 (relativeWord markerBank col.level) (2233+phase.val) (2*j.val)
      (trim k) i col yh cut within fit
    rw [height] at cap
    have resultHi := column_upper_with_relative packedPower packedPower_envelope 231 (relativeWord markerBank col.level) (2233+phase.val) (2*j.val)
      (trim k) i col yh cut within cap
    rw [markedFor_eq packedPower k i found,found,coord]
    simp only [markedForOn, AdaptiveD9CompactMarkerBank.Extended.bandMarkWordWith]
    rw [←height] at resultLo resultHi
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using And.intro resultLo resultHi
  simp only [markedModel,markedSlack,analyticMarkedFor,Nat.cast_sum,mul_sum,←sum_add_distrib]
  exact ⟨sum_le_sum (s:=Icc 57 252) (fun i used => (applied i used).1),
    sum_le_sum (s:=Icc 57 252) (fun i used => (applied i used).2)⟩

#print axioms parity_parameters
#print axioms markedModel_convex
#print axioms markedModel_between

end
end OppermannP2.AdaptiveD9CompactBand2233Through2251
