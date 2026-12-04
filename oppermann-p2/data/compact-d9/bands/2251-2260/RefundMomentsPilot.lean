import OppermannP2.Analytic.AdaptiveD9CompactBand2251Through2260.EndpointComputations
import OppermannP2.Analytic.AdaptiveD9BandRefundMoments

namespace OppermannP2.AdaptiveD9CompactBand2251Through2260

open Finset AdaptiveD9CompactPairCredit
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000



def saved0 : Array RefundMoments := #[
  ⟨some 1511134882, 22730209332, 30⟩,
  ⟨some 1489699837, 22407383552, 30⟩,
  ⟨some 1468864195, 22093596330, 30⟩,
  ⟨some 1448603468, 21788477911, 30⟩,
  ⟨some 1428893971, 21491670776, 30⟩,
  ⟨some 1409713670, 21202842267, 30⟩,
  ⟨some 1391041423, 20921673295, 30⟩,
  ⟨some 1372857390, 20647864370, 30⟩,
  ⟨some 1355142613, 20381129397, 30⟩,
  ⟨some 1337879201, 20121198357, 30⟩,
  ⟨some 1321050092, 19867813755, 30⟩,
  ⟨some 1304639121, 19620731685, 30⟩,
  ⟨some 1277843661, 19217490637, 30⟩,
  ⟨some 1241900293, 18676693019, 30⟩,
  ⟨some 1215888422, 18285271216, 30⟩,
  ⟨some 1180417080, 17751609348, 30⟩,
  ⟨some 1155096186, 17370610734, 30⟩,
  ⟨some 1120000311, 16842629488, 30⟩
]

def saved1 : Array RefundMoments := #[
  ⟨some 1511134882, 22730209332, 30⟩,
  ⟨some 1489699837, 22407383552, 30⟩,
  ⟨some 1468864195, 22093596330, 30⟩,
  ⟨some 1448603468, 21788477911, 30⟩,
  ⟨some 1428893971, 21491670776, 30⟩,
  ⟨some 1409713670, 21202842267, 30⟩,
  ⟨some 1391041423, 20921673295, 30⟩,
  ⟨some 1372857390, 20647864370, 30⟩,
  ⟨some 1355142613, 20381129397, 30⟩,
  ⟨some 1337879201, 20121198357, 30⟩,
  ⟨some 1321050092, 19867813755, 30⟩,
  ⟨some 1304639121, 19620731685, 30⟩,
  ⟨some 1277843661, 19217490637, 30⟩,
  ⟨some 1241900293, 18676693019, 30⟩,
  ⟨some 1215888422, 18285271216, 30⟩,
  ⟨some 1180417080, 17751609348, 30⟩,
  ⟨some 1155096186, 17370610734, 30⟩,
  ⟨some 1120000311, 16842629488, 30⟩
]


def savedMoments (phase : Fin 2) (i : ℕ) : RefundMoments :=
  ((if phase.val=0 then saved0 else saved1)[i]?).getD ⟨none,0,0⟩

def actualMoments (phase : Fin 2) (i : ℕ) : RefundMoments :=
  let c := choiceData[i]!
  let slices := (univ : Finset RefundSlice).filter (fun s => pairSliceSelected phase i (sliceCode s))
  refundMoments slices (sliceMass 232 c.p c.q c.error)

def cachedQuarter (phase : Fin 2) (j : Fin (parityLength phase)) : ℤ :=
  ∑ i ∈ range 18,
    let k := liftParity phase j
    let c := choiceData[i]!
    let w := ((pairExpressionFor i c).fastEval (localHeight k)).getD 0
    (savedMoments phase i).read (sliceWeight (localHeight k+1) (trim k) c.p c.q none) w

set_option profiler true in
theorem sharedMoments (phase : Fin 2) (i : Fin 18) : actualMoments phase i.val = savedMoments phase i.val := by
  revert phase i
  decide +kernel


set_option profiler true in
theorem comparisonOriginal0 : pairEndpointPart 0 ⟨0, by decide⟩ 0 18 = 13156598768 := by
  decide +kernel

set_option profiler true in
theorem comparisonCached0 : (4:ℤ)*1100*13156598768 ≤ cachedQuarter 0 ⟨0, by decide⟩ := by
  decide +kernel



set_option profiler true in
theorem comparisonOriginal1 : pairEndpointPart 0 ⟨4, by decide⟩ 0 18 = 13253080167 := by
  decide +kernel

set_option profiler true in
theorem comparisonCached1 : (4:ℤ)*1104*13253080167 ≤ cachedQuarter 0 ⟨4, by decide⟩ := by
  decide +kernel



set_option profiler true in
theorem comparisonOriginal2 : pairEndpointPart 1 ⟨0, by decide⟩ 0 18 = 13187839199 := by
  decide +kernel

set_option profiler true in
theorem comparisonCached2 : (4:ℤ)*1100*13187839199 ≤ cachedQuarter 1 ⟨0, by decide⟩ := by
  decide +kernel



set_option profiler true in
theorem comparisonOriginal3 : pairEndpointPart 1 ⟨3, by decide⟩ 0 18 = 13259853970 := by
  decide +kernel

set_option profiler true in
theorem comparisonCached3 : (4:ℤ)*1103*13259853970 ≤ cachedQuarter 1 ⟨3, by decide⟩ := by
  decide +kernel



theorem cache_correct (phase : Fin 2) (j : Fin (parityLength phase)) :
    cachedQuarter phase j = ∑ i ∈ range 18,
      let k := liftParity phase j
      let c := choiceData[i]!
      let w := ((pairExpressionFor i c).fastEval (localHeight k)).getD 0
      (actualMoments phase i).read (sliceWeight (localHeight k+1) (trim k) c.p c.q none) w := by
  unfold cachedQuarter
  apply sum_congr rfl
  intro i used
  rw [show actualMoments phase i = savedMoments phase i from sharedMoments phase ⟨i,mem_range.mp used⟩]

#print axioms sharedMoments
#print axioms cache_correct

end OppermannP2.AdaptiveD9CompactBand2251Through2260
