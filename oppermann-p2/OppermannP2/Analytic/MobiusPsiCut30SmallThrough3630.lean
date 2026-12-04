import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough3448

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term3449

private def stepPoint : ℕ := point/3449
private def beginState : IntegerCarry := ⟨cutAt point cap/3449+1,0⟩

private def state256 : IntegerCarry := ⟨258,-544⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1381⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨900,-1875⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3460,-6608⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1113 : IntegerCarry := ⟨311320,-145⟩

private theorem step1113 : IntegerCarry.advance stepPoint Base18.values 89 state1024 = state1113 := by
  decide +kernel

private theorem through1113 : IntegerCarry.advance stepPoint Base18.values 1113 beginState = state1113 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 89 beginState).trans
    (by rw [through1024,step1113])

theorem excluded3449 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3449 = state1113.value :=
  excluded_of_chunks (rounds:=1113) (by decide) through1113 (by decide)

end term3449

namespace term3457

private def stepPoint : ℕ := point/3457
private def beginState : IntegerCarry := ⟨cutAt point cap/3457+1,0⟩

private def state256 : IntegerCarry := ⟨258,-553⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1390⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨901,-1876⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3490,-6676⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1112 : IntegerCarry := ⟨310600,-151⟩

private theorem step1112 : IntegerCarry.advance stepPoint Base18.values 88 state1024 = state1112 := by
  decide +kernel

private theorem through1112 : IntegerCarry.advance stepPoint Base18.values 1112 beginState = state1112 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 88 beginState).trans
    (by rw [through1024,step1112])

theorem excluded3457 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3457 = state1112.value :=
  excluded_of_chunks (rounds:=1112) (by decide) through1112 (by decide)

end term3457

namespace term3461

private def stepPoint : ℕ := point/3461
private def beginState : IntegerCarry := ⟨cutAt point cap/3461+1,0⟩

private def state256 : IntegerCarry := ⟨258,-554⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1380⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨902,-1860⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3526,-6707⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1111 : IntegerCarry := ⟨310241,-149⟩

private theorem step1111 : IntegerCarry.advance stepPoint Base18.values 87 state1024 = state1111 := by
  decide +kernel

private theorem through1111 : IntegerCarry.advance stepPoint Base18.values 1111 beginState = state1111 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 87 beginState).trans
    (by rw [through1024,step1111])

theorem excluded3461 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3461 = state1111.value :=
  excluded_of_chunks (rounds:=1111) (by decide) through1111 (by decide)

end term3461

namespace term3463

private def stepPoint : ℕ := point/3463
private def beginState : IntegerCarry := ⟨cutAt point cap/3463+1,0⟩

private def state256 : IntegerCarry := ⟨258,-568⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1394⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨902,-1879⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3524,-6716⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1111 : IntegerCarry := ⟨310062,-164⟩

private theorem step1111 : IntegerCarry.advance stepPoint Base18.values 87 state1024 = state1111 := by
  decide +kernel

private theorem through1111 : IntegerCarry.advance stepPoint Base18.values 1111 beginState = state1111 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 87 beginState).trans
    (by rw [through1024,step1111])

theorem excluded3463 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3463 = state1111.value :=
  excluded_of_chunks (rounds:=1111) (by decide) through1111 (by decide)

end term3463

namespace term3467

private def stepPoint : ℕ := point/3467
private def beginState : IntegerCarry := ⟨cutAt point cap/3467+1,0⟩

private def state256 : IntegerCarry := ⟨258,-548⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1375⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨901,-1853⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3520,-6690⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1111 : IntegerCarry := ⟨309704,-147⟩

private theorem step1111 : IntegerCarry.advance stepPoint Base18.values 87 state1024 = state1111 := by
  decide +kernel

private theorem through1111 : IntegerCarry.advance stepPoint Base18.values 1111 beginState = state1111 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 87 beginState).trans
    (by rw [through1024,step1111])

theorem excluded3467 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3467 = state1111.value :=
  excluded_of_chunks (rounds:=1111) (by decide) through1111 (by decide)

end term3467

namespace term3469

private def stepPoint : ℕ := point/3469
private def beginState : IntegerCarry := ⟨cutAt point cap/3469+1,0⟩

private def state256 : IntegerCarry := ⟨258,-558⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1376⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨903,-1850⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3558,-6729⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1110 : IntegerCarry := ⟨309525,-150⟩

private theorem step1110 : IntegerCarry.advance stepPoint Base18.values 86 state1024 = state1110 := by
  decide +kernel

private theorem through1110 : IntegerCarry.advance stepPoint Base18.values 1110 beginState = state1110 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 86 beginState).trans
    (by rw [through1024,step1110])

theorem excluded3469 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3469 = state1110.value :=
  excluded_of_chunks (rounds:=1110) (by decide) through1110 (by decide)

end term3469

namespace term3481

private def stepPoint : ℕ := point/3481
private def beginState : IntegerCarry := ⟨cutAt point cap/3481+1,0⟩

private def state256 : IntegerCarry := ⟨258,-581⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1392⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨905,-1859⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3629,-6946⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1108 : IntegerCarry := ⟨308458,-178⟩

private theorem step1108 : IntegerCarry.advance stepPoint Base18.values 84 state1024 = state1108 := by
  decide +kernel

private theorem through1108 : IntegerCarry.advance stepPoint Base18.values 1108 beginState = state1108 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 84 beginState).trans
    (by rw [through1024,step1108])

theorem excluded3481 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3481 = state1108.value :=
  excluded_of_chunks (rounds:=1108) (by decide) through1108 (by decide)

end term3481

namespace term3491

private def stepPoint : ℕ := point/3491
private def beginState : IntegerCarry := ⟨cutAt point cap/3491+1,0⟩

private def state256 : IntegerCarry := ⟨258,-563⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1358⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨905,-1822⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3662,-7075⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1107 : IntegerCarry := ⟨307575,-156⟩

private theorem step1107 : IntegerCarry.advance stepPoint Base18.values 83 state1024 = state1107 := by
  decide +kernel

private theorem through1107 : IntegerCarry.advance stepPoint Base18.values 1107 beginState = state1107 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 83 beginState).trans
    (by rw [through1024,step1107])

theorem excluded3491 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3491 = state1107.value :=
  excluded_of_chunks (rounds:=1107) (by decide) through1107 (by decide)

end term3491

namespace term3499

private def stepPoint : ℕ := point/3499
private def beginState : IntegerCarry := ⟨cutAt point cap/3499+1,0⟩

private def state256 : IntegerCarry := ⟨258,-568⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1358⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨908,-1816⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3743,-7378⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1105 : IntegerCarry := ⟨306872,-162⟩

private theorem step1105 : IntegerCarry.advance stepPoint Base18.values 81 state1024 = state1105 := by
  decide +kernel

private theorem through1105 : IntegerCarry.advance stepPoint Base18.values 1105 beginState = state1105 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 81 beginState).trans
    (by rw [through1024,step1105])

theorem excluded3499 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3499 = state1105.value :=
  excluded_of_chunks (rounds:=1105) (by decide) through1105 (by decide)

end term3499

namespace term3511

private def stepPoint : ℕ := point/3511
private def beginState : IntegerCarry := ⟨cutAt point cap/3511+1,0⟩

private def state256 : IntegerCarry := ⟨258,-588⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1355⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨908,-1811⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3776,-7537⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1104 : IntegerCarry := ⟨305823,-162⟩

private theorem step1104 : IntegerCarry.advance stepPoint Base18.values 80 state1024 = state1104 := by
  decide +kernel

private theorem through1104 : IntegerCarry.advance stepPoint Base18.values 1104 beginState = state1104 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 80 beginState).trans
    (by rw [through1024,step1104])

theorem excluded3511 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3511 = state1104.value :=
  excluded_of_chunks (rounds:=1104) (by decide) through1104 (by decide)

end term3511

namespace term3517

private def stepPoint : ℕ := point/3517
private def beginState : IntegerCarry := ⟨cutAt point cap/3517+1,0⟩

private def state256 : IntegerCarry := ⟨258,-598⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1363⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨909,-1826⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3817,-7733⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1103 : IntegerCarry := ⟨305301,-180⟩

private theorem step1103 : IntegerCarry.advance stepPoint Base18.values 79 state1024 = state1103 := by
  decide +kernel

private theorem through1103 : IntegerCarry.advance stepPoint Base18.values 1103 beginState = state1103 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 79 beginState).trans
    (by rw [through1024,step1103])

theorem excluded3517 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3517 = state1103.value :=
  excluded_of_chunks (rounds:=1103) (by decide) through1103 (by decide)

end term3517

namespace term3527

private def stepPoint : ℕ := point/3527
private def beginState : IntegerCarry := ⟨cutAt point cap/3527+1,0⟩

private def state256 : IntegerCarry := ⟨258,-577⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1318⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨912,-1786⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3904,-8033⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1101 : IntegerCarry := ⟨304435,-158⟩

private theorem step1101 : IntegerCarry.advance stepPoint Base18.values 77 state1024 = state1101 := by
  decide +kernel

private theorem through1101 : IntegerCarry.advance stepPoint Base18.values 1101 beginState = state1101 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 77 beginState).trans
    (by rw [through1024,step1101])

theorem excluded3527 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3527 = state1101.value :=
  excluded_of_chunks (rounds:=1101) (by decide) through1101 (by decide)

end term3527

namespace term3529

private def stepPoint : ℕ := point/3529
private def beginState : IntegerCarry := ⟨cutAt point cap/3529+1,0⟩

private def state256 : IntegerCarry := ⟨258,-589⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1336⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨911,-1792⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3901,-8034⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1101 : IntegerCarry := ⟨304263,-166⟩

private theorem step1101 : IntegerCarry.advance stepPoint Base18.values 77 state1024 = state1101 := by
  decide +kernel

private theorem through1101 : IntegerCarry.advance stepPoint Base18.values 1101 beginState = state1101 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 77 beginState).trans
    (by rw [through1024,step1101])

theorem excluded3529 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3529 = state1101.value :=
  excluded_of_chunks (rounds:=1101) (by decide) through1101 (by decide)

end term3529

namespace term3533

private def stepPoint : ℕ := point/3533
private def beginState : IntegerCarry := ⟨cutAt point cap/3533+1,0⟩

private def state256 : IntegerCarry := ⟨258,-582⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1321⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨913,-1792⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3947,-8120⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1100 : IntegerCarry := ⟨303918,-163⟩

private theorem step1100 : IntegerCarry.advance stepPoint Base18.values 76 state1024 = state1100 := by
  decide +kernel

private theorem through1100 : IntegerCarry.advance stepPoint Base18.values 1100 beginState = state1100 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 76 beginState).trans
    (by rw [through1024,step1100])

theorem excluded3533 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3533 = state1100.value :=
  excluded_of_chunks (rounds:=1100) (by decide) through1100 (by decide)

end term3533

namespace term3539

private def stepPoint : ℕ := point/3539
private def beginState : IntegerCarry := ⟨cutAt point cap/3539+1,0⟩

private def state256 : IntegerCarry := ⟨258,-611⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1332⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨914,-1809⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3993,-8284⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1099 : IntegerCarry := ⟨303403,-183⟩

private theorem step1099 : IntegerCarry.advance stepPoint Base18.values 75 state1024 = state1099 := by
  decide +kernel

private theorem through1099 : IntegerCarry.advance stepPoint Base18.values 1099 beginState = state1099 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 75 beginState).trans
    (by rw [through1024,step1099])

theorem excluded3539 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3539 = state1099.value :=
  excluded_of_chunks (rounds:=1099) (by decide) through1099 (by decide)

end term3539

namespace term3541

private def stepPoint : ℕ := point/3541
private def beginState : IntegerCarry := ⟨cutAt point cap/3541+1,0⟩

private def state256 : IntegerCarry := ⟨258,-603⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1325⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨914,-1794⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3990,-8271⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1099 : IntegerCarry := ⟨303232,-174⟩

private theorem step1099 : IntegerCarry.advance stepPoint Base18.values 75 state1024 = state1099 := by
  decide +kernel

private theorem through1099 : IntegerCarry.advance stepPoint Base18.values 1099 beginState = state1099 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 75 beginState).trans
    (by rw [through1024,step1099])

theorem excluded3541 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3541 = state1099.value :=
  excluded_of_chunks (rounds:=1099) (by decide) through1099 (by decide)

end term3541

namespace term3547

private def stepPoint : ℕ := point/3547
private def beginState : IntegerCarry := ⟨cutAt point cap/3547+1,0⟩

private def state256 : IntegerCarry := ⟨258,-586⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1297⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨915,-1777⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4037,-8403⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1098 : IntegerCarry := ⟨302719,-157⟩

private theorem step1098 : IntegerCarry.advance stepPoint Base18.values 74 state1024 = state1098 := by
  decide +kernel

private theorem through1098 : IntegerCarry.advance stepPoint Base18.values 1098 beginState = state1098 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 74 beginState).trans
    (by rw [through1024,step1098])

theorem excluded3547 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3547 = state1098.value :=
  excluded_of_chunks (rounds:=1098) (by decide) through1098 (by decide)

end term3547

namespace term3557

private def stepPoint : ℕ := point/3557
private def beginState : IntegerCarry := ⟨cutAt point cap/3557+1,0⟩

private def state256 : IntegerCarry := ⟨258,-628⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1321⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨918,-1801⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4136,-8796⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1096 : IntegerCarry := ⟨301868,-189⟩

private theorem step1096 : IntegerCarry.advance stepPoint Base18.values 72 state1024 = state1096 := by
  decide +kernel

private theorem through1096 : IntegerCarry.advance stepPoint Base18.values 1096 beginState = state1096 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 72 beginState).trans
    (by rw [through1024,step1096])

theorem excluded3557 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3557 = state1096.value :=
  excluded_of_chunks (rounds:=1096) (by decide) through1096 (by decide)

end term3557

namespace term3559

private def stepPoint : ℕ := point/3559
private def beginState : IntegerCarry := ⟨cutAt point cap/3559+1,0⟩

private def state256 : IntegerCarry := ⟨258,-614⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1307⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨918,-1795⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4133,-8785⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1096 : IntegerCarry := ⟨301698,-186⟩

private theorem step1096 : IntegerCarry.advance stepPoint Base18.values 72 state1024 = state1096 := by
  decide +kernel

private theorem through1096 : IntegerCarry.advance stepPoint Base18.values 1096 beginState = state1096 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 72 beginState).trans
    (by rw [through1024,step1096])

theorem excluded3559 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3559 = state1096.value :=
  excluded_of_chunks (rounds:=1096) (by decide) through1096 (by decide)

end term3559

namespace term3571

private def stepPoint : ℕ := point/3571
private def beginState : IntegerCarry := ⟨cutAt point cap/3571+1,0⟩

private def state256 : IntegerCarry := ⟨258,-665⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1341⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨920,-1838⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4235,-9151⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1094 : IntegerCarry := ⟨300684,-233⟩

private theorem step1094 : IntegerCarry.advance stepPoint Base18.values 70 state1024 = state1094 := by
  decide +kernel

private theorem through1094 : IntegerCarry.advance stepPoint Base18.values 1094 beginState = state1094 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 70 beginState).trans
    (by rw [through1024,step1094])

theorem excluded3571 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3571 = state1094.value :=
  excluded_of_chunks (rounds:=1094) (by decide) through1094 (by decide)

end term3571

namespace term3581

private def stepPoint : ℕ := point/3581
private def beginState : IntegerCarry := ⟨cutAt point cap/3581+1,0⟩

private def state256 : IntegerCarry := ⟨258,-653⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1322⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨920,-1829⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4284,-9238⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1093 : IntegerCarry := ⟨299845,-222⟩

private theorem step1093 : IntegerCarry.advance stepPoint Base18.values 69 state1024 = state1093 := by
  decide +kernel

private theorem through1093 : IntegerCarry.advance stepPoint Base18.values 1093 beginState = state1093 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 69 beginState).trans
    (by rw [through1024,step1093])

theorem excluded3581 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3581 = state1093.value :=
  excluded_of_chunks (rounds:=1093) (by decide) through1093 (by decide)

end term3581

namespace term3583

private def stepPoint : ℕ := point/3583
private def beginState : IntegerCarry := ⟨cutAt point cap/3583+1,0⟩

private def state256 : IntegerCarry := ⟨258,-660⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1323⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨923,-1846⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4344,-9302⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1092 : IntegerCarry := ⟨299677,-228⟩

private theorem step1092 : IntegerCarry.advance stepPoint Base18.values 68 state1024 = state1092 := by
  decide +kernel

private theorem through1092 : IntegerCarry.advance stepPoint Base18.values 1092 beginState = state1092 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 68 beginState).trans
    (by rw [through1024,step1092])

theorem excluded3583 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3583 = state1092.value :=
  excluded_of_chunks (rounds:=1092) (by decide) through1092 (by decide)

end term3583

namespace term3593

private def stepPoint : ℕ := point/3593
private def beginState : IntegerCarry := ⟨cutAt point cap/3593+1,0⟩

private def state256 : IntegerCarry := ⟨258,-645⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1295⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨923,-1827⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4395,-9375⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1091 : IntegerCarry := ⟨298843,-201⟩

private theorem step1091 : IntegerCarry.advance stepPoint Base18.values 67 state1024 = state1091 := by
  decide +kernel

private theorem through1091 : IntegerCarry.advance stepPoint Base18.values 1091 beginState = state1091 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 67 beginState).trans
    (by rw [through1024,step1091])

theorem excluded3593 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3593 = state1091.value :=
  excluded_of_chunks (rounds:=1091) (by decide) through1091 (by decide)

end term3593

namespace term3607

private def stepPoint : ℕ := point/3607
private def beginState : IntegerCarry := ⟨cutAt point cap/3607+1,0⟩

private def state256 : IntegerCarry := ⟨258,-635⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1263⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨925,-1829⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4511,-9529⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1089 : IntegerCarry := ⟨297683,-190⟩

private theorem step1089 : IntegerCarry.advance stepPoint Base18.values 65 state1024 = state1089 := by
  decide +kernel

private theorem through1089 : IntegerCarry.advance stepPoint Base18.values 1089 beginState = state1089 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 65 beginState).trans
    (by rw [through1024,step1089])

theorem excluded3607 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3607 = state1089.value :=
  excluded_of_chunks (rounds:=1089) (by decide) through1089 (by decide)

end term3607

namespace term3613

private def stepPoint : ℕ := point/3613
private def beginState : IntegerCarry := ⟨cutAt point cap/3613+1,0⟩

private def state256 : IntegerCarry := ⟨258,-606⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1233⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨926,-1803⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4573,-9483⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1088 : IntegerCarry := ⟨297189,-162⟩

private theorem step1088 : IntegerCarry.advance stepPoint Base18.values 64 state1024 = state1088 := by
  decide +kernel

private theorem through1088 : IntegerCarry.advance stepPoint Base18.values 1088 beginState = state1088 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 64 beginState).trans
    (by rw [through1024,step1088])

theorem excluded3613 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3613 = state1088.value :=
  excluded_of_chunks (rounds:=1088) (by decide) through1088 (by decide)

end term3613

namespace term3617

private def stepPoint : ℕ := point/3617
private def beginState : IntegerCarry := ⟨cutAt point cap/3617+1,0⟩

private def state256 : IntegerCarry := ⟨258,-597⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1210⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨928,-1795⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4639,-9524⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1087 : IntegerCarry := ⟨296860,-142⟩

private theorem step1087 : IntegerCarry.advance stepPoint Base18.values 63 state1024 = state1087 := by
  decide +kernel

private theorem through1087 : IntegerCarry.advance stepPoint Base18.values 1087 beginState = state1087 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 63 beginState).trans
    (by rw [through1024,step1087])

theorem excluded3617 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3617 = state1087.value :=
  excluded_of_chunks (rounds:=1087) (by decide) through1087 (by decide)

end term3617

namespace term3623

private def stepPoint : ℕ := point/3623
private def beginState : IntegerCarry := ⟨cutAt point cap/3623+1,0⟩

private def state256 : IntegerCarry := ⟨258,-595⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1204⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨930,-1809⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4705,-9586⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1086 : IntegerCarry := ⟨296369,-145⟩

private theorem step1086 : IntegerCarry.advance stepPoint Base18.values 62 state1024 = state1086 := by
  decide +kernel

private theorem through1086 : IntegerCarry.advance stepPoint Base18.values 1086 beginState = state1086 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 62 beginState).trans
    (by rw [through1024,step1086])

theorem excluded3623 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3623 = state1086.value :=
  excluded_of_chunks (rounds:=1086) (by decide) through1086 (by decide)

end term3623

private def cacheWords : ℕ → ℤ
  | 3449 => -145
  | 3457 => -151
  | 3461 => -149
  | 3463 => -164
  | 3467 => -147
  | 3469 => -150
  | 3481 => -178
  | 3491 => -156
  | 3499 => -162
  | 3511 => -162
  | 3517 => -180
  | 3527 => -158
  | 3529 => -166
  | 3533 => -163
  | 3539 => -183
  | 3541 => -174
  | 3547 => -157
  | 3557 => -189
  | 3559 => -186
  | 3571 => -233
  | 3581 => -222
  | 3583 => -228
  | 3593 => -201
  | 3607 => -190
  | 3613 => -162
  | 3617 => -142
  | 3623 => -145
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 3449≤k) (hi : k≤3630) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term3449.excluded3449
  · exact ((by decide +kernel : ¬IsPrimePow 3450) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3451) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3452) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3453) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3454) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3455) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3456) power).elim
  · exact term3457.excluded3457
  · exact ((by decide +kernel : ¬IsPrimePow 3458) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3459) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3460) power).elim
  · exact term3461.excluded3461
  · exact ((by decide +kernel : ¬IsPrimePow 3462) power).elim
  · exact term3463.excluded3463
  · exact ((by decide +kernel : ¬IsPrimePow 3464) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3465) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3466) power).elim
  · exact term3467.excluded3467
  · exact ((by decide +kernel : ¬IsPrimePow 3468) power).elim
  · exact term3469.excluded3469
  · exact ((by decide +kernel : ¬IsPrimePow 3470) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3471) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3472) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3473) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3474) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3475) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3476) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3477) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3478) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3479) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3480) power).elim
  · exact term3481.excluded3481
  · exact ((by decide +kernel : ¬IsPrimePow 3482) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3483) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3484) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3485) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3486) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3487) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3488) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3489) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3490) power).elim
  · exact term3491.excluded3491
  · exact ((by decide +kernel : ¬IsPrimePow 3492) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3493) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3494) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3495) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3496) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3497) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3498) power).elim
  · exact term3499.excluded3499
  · exact ((by decide +kernel : ¬IsPrimePow 3500) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3501) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3502) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3503) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3504) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3505) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3506) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3507) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3508) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3509) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3510) power).elim
  · exact term3511.excluded3511
  · exact ((by decide +kernel : ¬IsPrimePow 3512) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3513) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3514) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3515) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3516) power).elim
  · exact term3517.excluded3517
  · exact ((by decide +kernel : ¬IsPrimePow 3518) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3519) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3520) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3521) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3522) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3523) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3524) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3525) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3526) power).elim
  · exact term3527.excluded3527
  · exact ((by decide +kernel : ¬IsPrimePow 3528) power).elim
  · exact term3529.excluded3529
  · exact ((by decide +kernel : ¬IsPrimePow 3530) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3531) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3532) power).elim
  · exact term3533.excluded3533
  · exact ((by decide +kernel : ¬IsPrimePow 3534) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3535) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3536) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3537) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3538) power).elim
  · exact term3539.excluded3539
  · exact ((by decide +kernel : ¬IsPrimePow 3540) power).elim
  · exact term3541.excluded3541
  · exact ((by decide +kernel : ¬IsPrimePow 3542) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3543) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3544) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3545) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3546) power).elim
  · exact term3547.excluded3547
  · exact ((by decide +kernel : ¬IsPrimePow 3548) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3549) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3550) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3551) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3552) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3553) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3554) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3555) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3556) power).elim
  · exact term3557.excluded3557
  · exact ((by decide +kernel : ¬IsPrimePow 3558) power).elim
  · exact term3559.excluded3559
  · exact ((by decide +kernel : ¬IsPrimePow 3560) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3561) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3562) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3563) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3564) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3565) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3566) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3567) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3568) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3569) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3570) power).elim
  · exact term3571.excluded3571
  · exact ((by decide +kernel : ¬IsPrimePow 3572) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3573) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3574) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3575) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3576) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3577) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3578) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3579) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3580) power).elim
  · exact term3581.excluded3581
  · exact ((by decide +kernel : ¬IsPrimePow 3582) power).elim
  · exact term3583.excluded3583
  · exact ((by decide +kernel : ¬IsPrimePow 3584) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3585) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3586) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3587) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3588) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3589) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3590) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3591) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3592) power).elim
  · exact term3593.excluded3593
  · exact ((by decide +kernel : ¬IsPrimePow 3594) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3595) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3596) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3597) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3598) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3599) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3600) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3601) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3602) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3603) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3604) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3605) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3606) power).elim
  · exact term3607.excluded3607
  · exact ((by decide +kernel : ¬IsPrimePow 3608) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3609) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3610) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3611) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3612) power).elim
  · exact term3613.excluded3613
  · exact ((by decide +kernel : ¬IsPrimePow 3614) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3615) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3616) power).elim
  · exact term3617.excluded3617
  · exact ((by decide +kernel : ¬IsPrimePow 3618) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3619) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3620) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3621) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3622) power).elim
  · exact term3623.excluded3623
  · exact ((by decide +kernel : ¬IsPrimePow 3624) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3625) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3626) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3627) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3628) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3629) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3630) power).elim

private def cachedStep := cutSmallCached point cap 3449 3630 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=3449) (last:=3630)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small3630 : PsiCarry := cutState% cachedStep, 182, small3448

private theorem checked : walk cachedStep 182 small3448 = small3630 := by
  decide +kernel

theorem smallCorrect3630 : SmallCorrect point cap small3630 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 182 smallCorrect3448
  rwa [checked] at exactState

#print axioms smallCorrect3630

end OppermannP2.MobiusChebyshev.Anchor30.Cut
