import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.PhysicalPair
import OppermannP2.Analytic.AdaptiveD9BandSignedCredit
import OppermannP2.Analytic.AdaptiveD9BandPairSlices
import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.PairGeometry
import OppermannP2.Analytic.AdaptiveD9CompactBand2293Through2325.CommonChord

/-! The signed refund keeps a fixed set of slices on either parity. Its
continuous model is concave and the rounding cost is bounded uniformly. -/

namespace OppermannP2.AdaptiveD9CompactBand2293Through2325

open Finset Real BrunBudget
open AdaptiveD9CompactPairCredit
open AdaptivePairHarmonic (cut)
open AdaptivePairSpatialWord
open AdaptivePairRepriced (profile)
open AdaptiveD9CompactPairBanks (bandPrice)
open private sum_convex from OppermannP2.Analytic.AdaptiveD9BandColumnModel

set_option Elab.async false
set_option maxHeartbeats 0

noncomputable section

def selectedSlices (phase : Fin 2) (i : Fin 392) : Finset RefundSlice :=
  univ.filter (fun s => pairSliceSelected phase i.val (sliceCode s))

def routeExpression (i : Fin 392) : PairExpression := pairExpressionFor i.val (routeChoice i)

def routeMass (i : Fin 392) := sliceMass 239 (routeChoice i).p (routeChoice i).q (routeChoice i).error

private def routeWeightBase (phase : Fin 2) (i : Fin 392) : RefundSlice→ℝ
  | none => 1176+phase.val-((cut (routeChoice i).p+cut (routeChoice i).q:ℕ):ℝ)
  | some _ => 1

private def routeWeightSlope : RefundSlice→ℝ
  | none => 1/2
  | some _ => 0

def fixedPairModel (phase : Fin 2) (i : Fin 392) (h : ℝ) : ℝ :=
  signedPairModel (selectedSlices phase i) (routeMass i)
    (fun s => routeWeightBase phase i s+routeWeightSlope s*h) sliceDenominator
    ((routeExpression i).model (2293+phase.val) h)

def fixedPairWord (phase : Fin 2) (j : Fin (parityLength phase)) (i : Fin 392) : ℤ :=
  let k := liftParity phase j
  let c := routeChoice i
  let Y := trim k
  let w := ((routeExpression i).fastEval (localHeight k)).getD 0
  signedPairWord (selectedSlices phase i) (routeMass i)
    (sliceWeight (localHeight k+1) Y c.p c.q) sliceDenominator w Y

private theorem route_cut_range (i : Fin 392) :
    516≤cut (routeChoice i).p+cut (routeChoice i).q ∧ cut (routeChoice i).p+cut (routeChoice i).q≤740 := by
  obtain ⟨lo,hi⟩ := route_geometry_gaps i
  unfold cut
  omega

private theorem route_weight_convex (phase : Fin 2) (i : Fin 392) (s : RefundSlice) :
    0≤routeWeightBase phase i s ∧ 0≤routeWeightSlope s ∧
      2*routeWeightSlope s≤(3*log 2/32)*routeWeightBase phase i s := by
  have room : ((cut (routeChoice i).p+cut (routeChoice i).q:ℕ):ℝ)≤740 := by
    exact_mod_cast (route_cut_range i).2
  have lower : 436≤routeWeightBase phase i none := by
    unfold routeWeightBase
    linarith only [room,Nat.cast_nonneg (α:=ℝ) phase.val]
  have ll : (0.69:ℝ)≤log 2 := by linarith only [log_two_gt_d9]
  have lp : 0≤log (2:ℝ) := by positivity
  cases s
  · refine ⟨by linarith only [lower],by norm_num [routeWeightSlope],?_⟩
    have t := mul_nonneg lp (show 0≤routeWeightBase phase i none-436 by linarith only [lower])
    unfold routeWeightSlope
    nlinarith only [ll,t]
  · refine ⟨by norm_num [routeWeightBase],by norm_num [routeWeightSlope],?_⟩
    simp only [routeWeightBase,routeWeightSlope,mul_zero,mul_one]
    positivity

theorem fixedPairModel_concave (phase : Fin 2) (i : Fin 392) :
    ConcaveOn ℝ (Set.Ici 0) (fixedPairModel phase i) :=
  signedPairModel_concave _ _ _ _ _ _ _ (fun s _ => route_weight_convex phase i s)

private theorem route_gap (phase : Fin 2) (j : Fin (parityLength phase)) (i : Fin 392) :
    trim (liftParity phase j)+cut (routeChoice i).p+cut (routeChoice i).q≤localHeight (liftParity phase j)+1 := by
  obtain ⟨height,Y⟩ := parity_parameters phase j
  rw [height,Y]
  have cap := (route_cut_range i).2
  omega

private theorem fixed_weight_eq (phase : Fin 2) (j : Fin (parityLength phase)) (i : Fin 392) (s : RefundSlice) :
    let k := liftParity phase j
    routeWeightBase phase i s+routeWeightSlope s*(2*j.val)=
      (sliceWeight (localHeight k+1) (trim k) (routeChoice i).p (routeChoice i).q s:ℝ) := by
  cases s with
  | some s => simp [routeWeightBase,routeWeightSlope,sliceWeight]
  | none =>
    obtain ⟨height,Y⟩ := parity_parameters phase j
    have gap := route_gap phase j i
    have fit := j.isLt
    simp only [height,Y,routeWeightBase,routeWeightSlope,sliceWeight]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring

private theorem fixed_weight_sum (phase : Fin 2) (j : Fin (parityLength phase)) (i : Fin 392) :
    let k := liftParity phase j
    (∑ s ∈ selectedSlices phase i,
      (sliceWeight (localHeight k+1) (trim k) (routeChoice i).p (routeChoice i).q s:ℝ)/sliceDenominator s) ≤ 1367/2 := by
  let k := liftParity phase j
  let w := sliceWeight (localHeight k+1) (trim k) (routeChoice i).p (routeChoice i).q
  change (∑ s∈selectedSlices phase i, (w s:ℝ)/sliceDenominator s) ≤ _
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans
  have main : w none≤676 := by
    obtain ⟨height,Y⟩ := parity_parameters phase j
    have lo := (route_cut_range i).1
    have phaseFit := phase.isLt
    have ordinalFit := j.isLt
    unfold parityLength AdaptiveD9BandAxes.axisLength at ordinalFit
    unfold w k
    rw [height,Y]
    simp only [sliceWeight]
    omega
  have cast : (w none:ℝ)≤676 := by exact_mod_cast main
  simp only [Fintype.sum_option,Fintype.sum_sum_type,sliceDenominator,Nat.cast_one,div_one]
  have e (s : Fin 15 ⊕ Fin 15) : w (some s)=1 := rfl
  simp only [e,Nat.cast_one,Nat.cast_ofNat,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [cast]

private theorem selected_slice_count (phase : Fin 2) (i : Fin 392) :
    (selectedSlices phase i).card≤31 := by
  have count := card_le_card (subset_univ (selectedSlices phase i))
  exact count.trans (by decide)

private theorem route_prices (phase : Fin 2) (j : Fin (parityLength phase)) (i : Fin 392) :
    let k := liftParity phase j
    let c := routeChoice i
    let e := routeExpression i
    ∃ w, e.fastEval (localHeight k)=some w ∧
      spatialWith 239 (localHeight k) c.p c.q c.level (fun l => (profile c l).2) (pairRoute i.val)=some w ∧
      WordEnvelope w (e.model (2293+phase.val) (2*j.val)) e.slack := by
  have fit := route_expression_fit i (show 2293≤2293+phase.val by omega)
  obtain ⟨w,paid,env⟩ := (routeExpression i).envelope (2293+phase.val) (2*j.val) fit
  rw [←(parity_parameters phase j).1] at paid
  refine ⟨w,by rw [PairExpression.fastEval_eq]; exact paid,?_ ,?_⟩
  · exact (spatialExpression_eval ..).symm.trans paid
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using env

theorem fixedPairWord_le (phase : Fin 2) (j : Fin (parityLength phase)) (i : Fin 392) :
    (trim (liftParity phase j):ℝ)*(fixedPairWord phase j i:ℝ) ≤ fixedPairModel phase i (2*j.val) := by
  obtain ⟨w,read,_,env⟩ := route_prices phase j i
  have trim_eq := (parity_parameters phase j).2
  have yp : 0 < trim (liftParity phase j) := by omega
  have firstBound := signedPairWord_le_model (selectedSlices phase i) (routeMass i)
    (sliceWeight (localHeight (liftParity phase j)+1) (trim (liftParity phase j)) (routeChoice i).p (routeChoice i).q)
    sliceDenominator env.below yp (fun s _ => sliceDenominator_pos s)
  unfold fixedPairWord fixedPairModel
  dsimp only
  rw [read]
  simp only [Option.getD_some]
  simpa only [fixed_weight_eq phase j i] using firstBound

theorem fixedPairModel_le (phase : Fin 2) (j : Fin (parityLength phase)) (i : Fin 392) :
    let k := liftParity phase j
    fixedPairModel phase i (2*j.val) ≤ (trim k:ℝ)*bandPrice 239 (localHeight k) (localHeight k+1)
      (trim k) choices (routeKey i)+(trim k:ℝ)*10000 := by
  let k := liftParity phase j
  let c := routeChoice i
  let weights := sliceWeight (localHeight k+1) (trim k) c.p c.q
  let active := selectedSlices phase i
  let e := routeExpression i
  obtain ⟨w,_,route,env⟩ := route_prices phase j i
  have trim_eq : trim k=1118+j.val := (parity_parameters phase j).2
  have trim_min : 1118 ≤ trim k := by rw [trim_eq]; exact Nat.le_add_right ..
  have yp : 0 < trim k := (by decide : 0<1118).trans_le trim_min
  have budget := signedPairModel_le_clipped (subset_univ active) (routeMass i) weights sliceDenominator
    env.above yp (fun s _ => sliceDenominator_pos s)
  have routeLower := fixed_route_refund_le (routeChoice_found i) (route_gap phase j i) (pairRoute i.val) route
  have clipped : (∑ s : RefundSlice, (((routeMass i s-w)*weights s/(sliceDenominator s*trim k):ℕ):ℝ)) ≤
      bandPrice 239 (localHeight k) (localHeight k+1) (trim k) choices (routeKey i) := by
    rw [←Nat.cast_sum]
    apply Nat.cast_le.mpr
    unfold routeMass weights
    rw [←refundWord_sum_slices]
    exact routeLower
  have positive : (0:ℝ)≤trim k := by positivity
  have sumWeight := fixed_weight_sum phase j i
  have massCost : (∑ s∈active, (weights s:ℝ)/sliceDenominator s)≤1367/2 := sumWeight
  have weightPos : 0≤∑ s∈active, (weights s:ℝ)/sliceDenominator s := by positivity
  have opt : e.slack≤15646 := route_expression_slack i
  have err := mul_le_mul opt massCost weightPos (by norm_num : (0:ℝ)≤15646)
  have castCount : (active.card:ℝ)≤31 := by exact_mod_cast selected_slice_count phase i
  have ex := mul_le_mul_of_nonneg_right castCount positive
  have yy : (1118:ℝ)≤trim k := by exact_mod_cast trim_min
  have actual := mul_le_mul_of_nonneg_left clipped positive
  unfold fixedPairModel
  simp only [fixed_weight_eq phase j i]
  linarith only [budget,err,ex,yy,actual]

def analyticPairModel (phase : Fin 2) (h : ℝ) : ℝ := ∑ i : Fin 392, fixedPairModel phase i h

def analyticPairWord (phase : Fin 2) (j : Fin (parityLength phase)) : ℤ := ∑ i : Fin 392, fixedPairWord phase j i

theorem analyticPairModel_concave (phase : Fin 2) : ConcaveOn ℝ (Set.Ici 0) (analyticPairModel phase) := by
  have convex := sum_convex (univ:Finset (Fin 392)) (fun i h => -fixedPairModel phase i h)
    (fun i _ => (fixedPairModel_concave phase i).neg)
  apply convex.neg.congr
  intro h _
  simp [analyticPairModel,Finset.sum_neg_distrib]

theorem analyticPairWord_le (phase : Fin 2) (j : Fin (parityLength phase)) :
    (trim (liftParity phase j):ℝ)*(analyticPairWord phase j:ℝ) ≤ analyticPairModel phase (2*j.val) := by
  simp only [analyticPairWord,analyticPairModel,Int.cast_sum,mul_sum]
  exact sum_le_sum (fun i _ => fixedPairWord_le phase j i)

theorem analyticPairModel_le (phase : Fin 2) (j : Fin (parityLength phase)) :
    let k := liftParity phase j
    analyticPairModel phase (2*j.val) ≤ (trim k:ℝ)*partitionedAnalyticCredit k+(trim k:ℝ)*3920000 := by
  let k := liftParity phase j
  let price := bandPrice 239 (localHeight k) (localHeight k+1) (trim k) choices
  have axis : AdaptiveD9BandAxes.phase k=phase := AdaptiveD9BandAxes.phase_lift phase j
  let unpaid := fun b => if b∈physicalBoxes phase then 0 else price b
  have receipt : (∑ i : Fin 392, unpaid (routeKey i))≤partitionedAnalyticCredit k := by
    have checked := routed_credit_le k
    change _ ≤ partitionedAnalyticCredit k
    simpa only [axis,unpaid,price] using checked
  have each (i : Fin 392) : fixedPairModel phase i (2*j.val) ≤
      (trim k:ℝ)*unpaid (routeKey i)+(trim k:ℝ)*10000 := by
    by_cases paid : routeKey i∈physicalBoxes phase
    · have empty : selectedSlices phase i=∅ := by
        ext s
        simp [selectedSlices,paid_route_not_selected phase i (sliceCode s) paid]
      simp only [fixedPairModel,signedPairModel,empty,Finset.sum_empty,unpaid,ite_eq_left paid,
        Nat.cast_zero,mul_zero,zero_add]
      positivity
    · simpa only [unpaid,ite_eq_right paid,price] using fixedPairModel_le phase j i
  have all := sum_le_sum (s:=(univ:Finset (Fin 392))) (fun i _ => each i)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←Nat.cast_sum] at all
  have receiptCast : ((∑ i : Fin 392, unpaid (routeKey i):ℕ):ℝ) ≤ (partitionedAnalyticCredit k:ℝ) := by
    exact_mod_cast receipt
  have yp : (0:ℝ)≤trim k := by positivity
  have credit := mul_le_mul_of_nonneg_left receiptCast yp
  have allow : ((392:ℕ):ℝ)*10000 ≤ 3920000 := by norm_num
  exact all.trans (add_le_add credit (mul_le_mul_of_nonneg_left allow yp))

#print axioms analyticPairModel_concave
#print axioms analyticPairWord_le
#print axioms analyticPairModel_le

end
end OppermannP2.AdaptiveD9CompactBand2293Through2325
