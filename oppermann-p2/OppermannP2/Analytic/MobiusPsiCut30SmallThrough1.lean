import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

private def cacheWords : ℕ → ℤ
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1≤k) (hi : k≤1) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact ((by decide +kernel : ¬IsPrimePow 1) power).elim

private def cachedStep := cutSmallCached point cap 1 1 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1) (last:=1)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1 : PsiCarry := cutState% cachedStep, 1, small0

private theorem checked : walk cachedStep 1 small0 = small1 := by
  decide +kernel

theorem smallCorrect1 : SmallCorrect point cap small1 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 1 smallCorrect0
  rwa [checked] at exactState

#print axioms smallCorrect1

end OppermannP2.MobiusChebyshev.Anchor30.Cut
