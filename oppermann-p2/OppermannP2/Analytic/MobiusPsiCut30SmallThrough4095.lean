import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough4078

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term4079

private def stepPoint : ℕ := point/4079
private def beginState : IntegerCarry := ⟨cutAt point cap/4079+1,0⟩

private def state256 : IntegerCarry := ⟨258,-666⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-879⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1025,-2253⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨263237,-30⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

theorem excluded4079 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4079 = state1024.value :=
  excluded_of_chunks (rounds:=1024) (by decide) through1024 (by decide)

end term4079

namespace term4091

private def stepPoint : ℕ := point/4091
private def beginState : IntegerCarry := ⟨cutAt point cap/4091+1,0⟩

private def state256 : IntegerCarry := ⟨258,-655⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-873⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1030,-2238⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1022 : IntegerCarry := ⟨262465,-16⟩

private theorem step1022 : IntegerCarry.advance stepPoint Base18.values 254 state768 = state1022 := by
  decide +kernel

private theorem through1022 : IntegerCarry.advance stepPoint Base18.values 1022 beginState = state1022 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 254 beginState).trans
    (by rw [through768,step1022])

theorem excluded4091 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4091 = state1022.value :=
  excluded_of_chunks (rounds:=1022) (by decide) through1022 (by decide)

end term4091

namespace term4093

private def stepPoint : ℕ := point/4093
private def beginState : IntegerCarry := ⟨cutAt point cap/4093+1,0⟩

private def state256 : IntegerCarry := ⟨258,-668⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-880⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1029,-2251⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1022 : IntegerCarry := ⟨262337,-26⟩

private theorem step1022 : IntegerCarry.advance stepPoint Base18.values 254 state768 = state1022 := by
  decide +kernel

private theorem through1022 : IntegerCarry.advance stepPoint Base18.values 1022 beginState = state1022 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 254 beginState).trans
    (by rw [through768,step1022])

theorem excluded4093 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4093 = state1022.value :=
  excluded_of_chunks (rounds:=1022) (by decide) through1022 (by decide)

end term4093

private def cacheWords : ℕ → ℤ
  | 4079 => -30
  | 4091 => -16
  | 4093 => -26
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 4079≤k) (hi : k≤4095) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term4079.excluded4079
  · exact ((by decide +kernel : ¬IsPrimePow 4080) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4081) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4082) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4083) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4084) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4085) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4086) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4087) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4088) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4089) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4090) power).elim
  · exact term4091.excluded4091
  · exact ((by decide +kernel : ¬IsPrimePow 4092) power).elim
  · exact term4093.excluded4093
  · exact ((by decide +kernel : ¬IsPrimePow 4094) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4095) power).elim

private def cachedStep := cutSmallCached point cap 4079 4095 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=4079) (last:=4095)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small4095 : PsiCarry := cutState% cachedStep, 17, small4078

private theorem checked : walk cachedStep 17 small4078 = small4095 := by
  decide +kernel

theorem smallCorrect4095 : SmallCorrect point cap small4095 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 17 smallCorrect4078
  rwa [checked] at exactState

#print axioms smallCorrect4095

end OppermannP2.MobiusChebyshev.Anchor30.Cut
