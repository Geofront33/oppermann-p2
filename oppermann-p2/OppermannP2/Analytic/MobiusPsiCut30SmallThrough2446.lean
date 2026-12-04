import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough2296

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term2297

private def stepPoint : ℕ := point/2297
private def beginState : IntegerCarry := ⟨cutAt point cap/2297+1,0⟩

private def state256 : IntegerCarry := ⟨258,-547⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1168⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨782,-1981⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1367,-2714⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5436,-10228⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1365 : IntegerCarry := ⟨467454,-163⟩

private theorem step1365 : IntegerCarry.advance stepPoint Base18.values 85 state1280 = state1365 := by
  decide +kernel

private theorem through1365 : IntegerCarry.advance stepPoint Base18.values 1365 beginState = state1365 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 85 beginState).trans
    (by rw [through1280,step1365])

theorem excluded2297 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2297 = state1365.value :=
  excluded_of_chunks (rounds:=1365) (by decide) through1365 (by decide)

end term2297

namespace term2309

private def stepPoint : ℕ := point/2309
private def beginState : IntegerCarry := ⟨cutAt point cap/2309+1,0⟩

private def state256 : IntegerCarry := ⟨258,-593⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1207⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨783,-1988⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1376,-2705⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5672,-11128⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1361 : IntegerCarry := ⟨465025,-189⟩

private theorem step1361 : IntegerCarry.advance stepPoint Base18.values 81 state1280 = state1361 := by
  decide +kernel

private theorem through1361 : IntegerCarry.advance stepPoint Base18.values 1361 beginState = state1361 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 81 beginState).trans
    (by rw [through1280,step1361])

theorem excluded2309 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2309 = state1361.value :=
  excluded_of_chunks (rounds:=1361) (by decide) through1361 (by decide)

end term2309

namespace term2311

private def stepPoint : ℕ := point/2311
private def beginState : IntegerCarry := ⟨cutAt point cap/2311+1,0⟩

private def state256 : IntegerCarry := ⟨258,-606⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1223⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨783,-2000⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1375,-2720⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5667,-11136⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1361 : IntegerCarry := ⟨464623,-206⟩

private theorem step1361 : IntegerCarry.advance stepPoint Base18.values 81 state1280 = state1361 := by
  decide +kernel

private theorem through1361 : IntegerCarry.advance stepPoint Base18.values 1361 beginState = state1361 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 81 beginState).trans
    (by rw [through1280,step1361])

theorem excluded2311 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2311 = state1361.value :=
  excluded_of_chunks (rounds:=1361) (by decide) through1361 (by decide)

end term2311

namespace term2333

private def stepPoint : ℕ := point/2333
private def beginState : IntegerCarry := ⟨cutAt point cap/2333+1,0⟩

private def state256 : IntegerCarry := ⟨258,-611⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1179⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨785,-1890⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1391,-2642⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨6137,-12716⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1354 : IntegerCarry := ⟨460241,-183⟩

private theorem step1354 : IntegerCarry.advance stepPoint Base18.values 74 state1280 = state1354 := by
  decide +kernel

private theorem through1354 : IntegerCarry.advance stepPoint Base18.values 1354 beginState = state1354 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 74 beginState).trans
    (by rw [through1280,step1354])

theorem excluded2333 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2333 = state1354.value :=
  excluded_of_chunks (rounds:=1354) (by decide) through1354 (by decide)

end term2333

namespace term2339

private def stepPoint : ℕ := point/2339
private def beginState : IntegerCarry := ⟨cutAt point cap/2339+1,0⟩

private def state256 : IntegerCarry := ⟨258,-558⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1130⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨784,-1833⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1392,-2575⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨6204,-12868⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1353 : IntegerCarry := ⟨459061,-121⟩

private theorem step1353 : IntegerCarry.advance stepPoint Base18.values 73 state1280 = state1353 := by
  decide +kernel

private theorem through1353 : IntegerCarry.advance stepPoint Base18.values 1353 beginState = state1353 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 73 beginState).trans
    (by rw [through1280,step1353])

theorem excluded2339 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2339 = state1353.value :=
  excluded_of_chunks (rounds:=1353) (by decide) through1353 (by decide)

end term2339

namespace term2341

private def stepPoint : ℕ := point/2341
private def beginState : IntegerCarry := ⟨cutAt point cap/2341+1,0⟩

private def state256 : IntegerCarry := ⟨258,-545⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1122⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨785,-1809⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1395,-2566⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨6284,-13199⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1352 : IntegerCarry := ⟨458669,-123⟩

private theorem step1352 : IntegerCarry.advance stepPoint Base18.values 72 state1280 = state1352 := by
  decide +kernel

private theorem through1352 : IntegerCarry.advance stepPoint Base18.values 1352 beginState = state1352 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 72 beginState).trans
    (by rw [through1280,step1352])

theorem excluded2341 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2341 = state1352.value :=
  excluded_of_chunks (rounds:=1352) (by decide) through1352 (by decide)

end term2341

namespace term2347

private def stepPoint : ℕ := point/2347
private def beginState : IntegerCarry := ⟨cutAt point cap/2347+1,0⟩

private def state256 : IntegerCarry := ⟨258,-508⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1076⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨785,-1758⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1400,-2535⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨6444,-13661⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1350 : IntegerCarry := ⟨457496,-86⟩

private theorem step1350 : IntegerCarry.advance stepPoint Base18.values 70 state1280 = state1350 := by
  decide +kernel

private theorem through1350 : IntegerCarry.advance stepPoint Base18.values 1350 beginState = state1350 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 70 beginState).trans
    (by rw [through1280,step1350])

theorem excluded2347 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2347 = state1350.value :=
  excluded_of_chunks (rounds:=1350) (by decide) through1350 (by decide)

end term2347

namespace term2351

private def stepPoint : ℕ := point/2351
private def beginState : IntegerCarry := ⟨cutAt point cap/2351+1,0⟩

private def state256 : IntegerCarry := ⟨258,-504⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1054⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨785,-1725⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1401,-2514⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨6525,-13793⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1349 : IntegerCarry := ⟨456718,-60⟩

private theorem step1349 : IntegerCarry.advance stepPoint Base18.values 69 state1280 = state1349 := by
  decide +kernel

private theorem through1349 : IntegerCarry.advance stepPoint Base18.values 1349 beginState = state1349 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 69 beginState).trans
    (by rw [through1280,step1349])

theorem excluded2351 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2351 = state1349.value :=
  excluded_of_chunks (rounds:=1349) (by decide) through1349 (by decide)

end term2351

namespace term2357

private def stepPoint : ℕ := point/2357
private def beginState : IntegerCarry := ⟨cutAt point cap/2357+1,0⟩

private def state256 : IntegerCarry := ⟨258,-482⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1040⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨786,-1687⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1407,-2519⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨6700,-14026⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1347 : IntegerCarry := ⟨455555,-41⟩

private theorem step1347 : IntegerCarry.advance stepPoint Base18.values 67 state1280 = state1347 := by
  decide +kernel

private theorem through1347 : IntegerCarry.advance stepPoint Base18.values 1347 beginState = state1347 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 67 beginState).trans
    (by rw [through1280,step1347])

theorem excluded2357 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2357 = state1347.value :=
  excluded_of_chunks (rounds:=1347) (by decide) through1347 (by decide)

end term2357

namespace term2371

private def stepPoint : ℕ := point/2371
private def beginState : IntegerCarry := ⟨cutAt point cap/2371+1,0⟩

private def state256 : IntegerCarry := ⟨258,-478⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1014⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨787,-1637⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1416,-2551⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7077,-14342⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1343 : IntegerCarry := ⟨452865,-29⟩

private theorem step1343 : IntegerCarry.advance stepPoint Base18.values 63 state1280 = state1343 := by
  decide +kernel

private theorem through1343 : IntegerCarry.advance stepPoint Base18.values 1343 beginState = state1343 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 63 beginState).trans
    (by rw [through1280,step1343])

theorem excluded2371 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2371 = state1343.value :=
  excluded_of_chunks (rounds:=1343) (by decide) through1343 (by decide)

end term2371

namespace term2377

private def stepPoint : ℕ := point/2377
private def beginState : IntegerCarry := ⟨cutAt point cap/2377+1,0⟩

private def state256 : IntegerCarry := ⟨258,-464⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1007⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨786,-1621⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1417,-2557⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7171,-14414⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1342 : IntegerCarry := ⟨451722,-25⟩

private theorem step1342 : IntegerCarry.advance stepPoint Base18.values 62 state1280 = state1342 := by
  decide +kernel

private theorem through1342 : IntegerCarry.advance stepPoint Base18.values 1342 beginState = state1342 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 62 beginState).trans
    (by rw [through1280,step1342])

theorem excluded2377 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2377 = state1342.value :=
  excluded_of_chunks (rounds:=1342) (by decide) through1342 (by decide)

end term2377

namespace term2381

private def stepPoint : ℕ := point/2381
private def beginState : IntegerCarry := ⟨cutAt point cap/2381+1,0⟩

private def state256 : IntegerCarry := ⟨258,-490⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1018⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨786,-1630⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1419,-2589⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7274,-14517⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1341 : IntegerCarry := ⟨450963,-36⟩

private theorem step1341 : IntegerCarry.advance stepPoint Base18.values 61 state1280 = state1341 := by
  decide +kernel

private theorem through1341 : IntegerCarry.advance stepPoint Base18.values 1341 beginState = state1341 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 61 beginState).trans
    (by rw [through1280,step1341])

theorem excluded2381 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2381 = state1341.value :=
  excluded_of_chunks (rounds:=1341) (by decide) through1341 (by decide)

end term2381

namespace term2383

private def stepPoint : ℕ := point/2383
private def beginState : IntegerCarry := ⟨cutAt point cap/2383+1,0⟩

private def state256 : IntegerCarry := ⟨258,-497⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1020⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨787,-1619⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1422,-2602⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7387,-14749⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1340 : IntegerCarry := ⟨450585,-40⟩

private theorem step1340 : IntegerCarry.advance stepPoint Base18.values 60 state1280 = state1340 := by
  decide +kernel

private theorem through1340 : IntegerCarry.advance stepPoint Base18.values 1340 beginState = state1340 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 60 beginState).trans
    (by rw [through1280,step1340])

theorem excluded2383 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2383 = state1340.value :=
  excluded_of_chunks (rounds:=1340) (by decide) through1340 (by decide)

end term2383

namespace term2389

private def stepPoint : ℕ := point/2389
private def beginState : IntegerCarry := ⟨cutAt point cap/2389+1,0⟩

private def state256 : IntegerCarry := ⟨258,-517⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1033⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨788,-1623⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1427,-2644⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7618,-14967⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1338 : IntegerCarry := ⟨449453,-49⟩

private theorem step1338 : IntegerCarry.advance stepPoint Base18.values 58 state1280 = state1338 := by
  decide +kernel

private theorem through1338 : IntegerCarry.advance stepPoint Base18.values 1338 beginState = state1338 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 58 beginState).trans
    (by rw [through1280,step1338])

theorem excluded2389 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2389 = state1338.value :=
  excluded_of_chunks (rounds:=1338) (by decide) through1338 (by decide)

end term2389

namespace term2393

private def stepPoint : ℕ := point/2393
private def beginState : IntegerCarry := ⟨cutAt point cap/2393+1,0⟩

private def state256 : IntegerCarry := ⟨258,-536⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1038⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨788,-1614⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1429,-2663⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7737,-14967⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1337 : IntegerCarry := ⟨448702,-70⟩

private theorem step1337 : IntegerCarry.advance stepPoint Base18.values 57 state1280 = state1337 := by
  decide +kernel

private theorem through1337 : IntegerCarry.advance stepPoint Base18.values 1337 beginState = state1337 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 57 beginState).trans
    (by rw [through1280,step1337])

theorem excluded2393 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2393 = state1337.value :=
  excluded_of_chunks (rounds:=1337) (by decide) through1337 (by decide)

end term2393

namespace term2399

private def stepPoint : ℕ := point/2399
private def beginState : IntegerCarry := ⟨cutAt point cap/2399+1,0⟩

private def state256 : IntegerCarry := ⟨258,-491⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-992⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨787,-1565⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1430,-2629⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7853,-15016⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1336 : IntegerCarry := ⟨447579,-21⟩

private theorem step1336 : IntegerCarry.advance stepPoint Base18.values 56 state1280 = state1336 := by
  decide +kernel

private theorem through1336 : IntegerCarry.advance stepPoint Base18.values 1336 beginState = state1336 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 56 beginState).trans
    (by rw [through1280,step1336])

theorem excluded2399 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2399 = state1336.value :=
  excluded_of_chunks (rounds:=1336) (by decide) through1336 (by decide)

end term2399

namespace term2401

private def stepPoint : ℕ := point/2401
private def beginState : IntegerCarry := ⟨cutAt point cap/2401+1,0⟩

private def state256 : IntegerCarry := ⟨258,-491⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-981⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨788,-1539⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1434,-2628⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7986,-15274⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1335 : IntegerCarry := ⟨447207,-14⟩

private theorem step1335 : IntegerCarry.advance stepPoint Base18.values 55 state1280 = state1335 := by
  decide +kernel

private theorem through1335 : IntegerCarry.advance stepPoint Base18.values 1335 beginState = state1335 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 55 beginState).trans
    (by rw [through1280,step1335])

theorem excluded2401 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2401 = state1335.value :=
  excluded_of_chunks (rounds:=1335) (by decide) through1335 (by decide)

end term2401

namespace term2411

private def stepPoint : ℕ := point/2411
private def beginState : IntegerCarry := ⟨cutAt point cap/2411+1,0⟩

private def state256 : IntegerCarry := ⟨258,-436⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-915⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨789,-1456⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1442,-2590⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨8403,-16354⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1332 : IntegerCarry := ⟨445352,49⟩

private theorem step1332 : IntegerCarry.advance stepPoint Base18.values 52 state1280 = state1332 := by
  decide +kernel

private theorem through1332 : IntegerCarry.advance stepPoint Base18.values 1332 beginState = state1332 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 52 beginState).trans
    (by rw [through1280,step1332])

theorem excluded2411 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2411 = state1332.value :=
  excluded_of_chunks (rounds:=1332) (by decide) through1332 (by decide)

end term2411

namespace term2417

private def stepPoint : ℕ := point/2417
private def beginState : IntegerCarry := ⟨cutAt point cap/2417+1,0⟩

private def state256 : IntegerCarry := ⟨258,-434⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-913⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨788,-1435⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1443,-2587⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨8544,-16635⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1331 : IntegerCarry := ⟨444246,48⟩

private theorem step1331 : IntegerCarry.advance stepPoint Base18.values 51 state1280 = state1331 := by
  decide +kernel

private theorem through1331 : IntegerCarry.advance stepPoint Base18.values 1331 beginState = state1331 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 51 beginState).trans
    (by rw [through1280,step1331])

theorem excluded2417 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2417 = state1331.value :=
  excluded_of_chunks (rounds:=1331) (by decide) through1331 (by decide)

end term2417

namespace term2423

private def stepPoint : ℕ := point/2423
private def beginState : IntegerCarry := ⟨cutAt point cap/2423+1,0⟩

private def state256 : IntegerCarry := ⟨258,-465⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-933⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨789,-1450⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1449,-2623⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨8863,-17474⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1329 : IntegerCarry := ⟨443146,24⟩

private theorem step1329 : IntegerCarry.advance stepPoint Base18.values 49 state1280 = state1329 := by
  decide +kernel

private theorem through1329 : IntegerCarry.advance stepPoint Base18.values 1329 beginState = state1329 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 49 beginState).trans
    (by rw [through1280,step1329])

theorem excluded2423 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2423 = state1329.value :=
  excluded_of_chunks (rounds:=1329) (by decide) through1329 (by decide)

end term2423

namespace term2437

private def stepPoint : ℕ := point/2437
private def beginState : IntegerCarry := ⟨cutAt point cap/2437+1,0⟩

private def state256 : IntegerCarry := ⟨258,-512⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-971⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨790,-1449⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1459,-2674⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨9579,-19497⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1325 : IntegerCarry := ⟨440600,-2⟩

private theorem step1325 : IntegerCarry.advance stepPoint Base18.values 45 state1280 = state1325 := by
  decide +kernel

private theorem through1325 : IntegerCarry.advance stepPoint Base18.values 1325 beginState = state1325 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 45 beginState).trans
    (by rw [through1280,step1325])

theorem excluded2437 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2437 = state1325.value :=
  excluded_of_chunks (rounds:=1325) (by decide) through1325 (by decide)

end term2437

namespace term2441

private def stepPoint : ℕ := point/2441
private def beginState : IntegerCarry := ⟨cutAt point cap/2441+1,0⟩

private def state256 : IntegerCarry := ⟨258,-492⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-954⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨790,-1423⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1462,-2673⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨9776,-20090⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1324 : IntegerCarry := ⟨439878,10⟩

private theorem step1324 : IntegerCarry.advance stepPoint Base18.values 44 state1280 = state1324 := by
  decide +kernel

private theorem through1324 : IntegerCarry.advance stepPoint Base18.values 1324 beginState = state1324 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 44 beginState).trans
    (by rw [through1280,step1324])

theorem excluded2441 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2441 = state1324.value :=
  excluded_of_chunks (rounds:=1324) (by decide) through1324 (by decide)

end term2441

private def cacheWords : ℕ → ℤ
  | 2297 => -163
  | 2309 => -189
  | 2311 => -206
  | 2333 => -183
  | 2339 => -121
  | 2341 => -123
  | 2347 => -86
  | 2351 => -60
  | 2357 => -41
  | 2371 => -29
  | 2377 => -25
  | 2381 => -36
  | 2383 => -40
  | 2389 => -49
  | 2393 => -70
  | 2399 => -21
  | 2401 => -14
  | 2411 => 49
  | 2417 => 48
  | 2423 => 24
  | 2437 => -2
  | 2441 => 10
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 2297≤k) (hi : k≤2446) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term2297.excluded2297
  · exact ((by decide +kernel : ¬IsPrimePow 2298) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2299) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2300) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2301) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2302) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2303) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2304) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2305) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2306) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2307) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2308) power).elim
  · exact term2309.excluded2309
  · exact ((by decide +kernel : ¬IsPrimePow 2310) power).elim
  · exact term2311.excluded2311
  · exact ((by decide +kernel : ¬IsPrimePow 2312) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2313) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2314) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2315) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2316) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2317) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2318) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2319) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2320) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2321) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2322) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2323) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2324) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2325) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2326) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2327) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2328) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2329) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2330) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2331) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2332) power).elim
  · exact term2333.excluded2333
  · exact ((by decide +kernel : ¬IsPrimePow 2334) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2335) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2336) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2337) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2338) power).elim
  · exact term2339.excluded2339
  · exact ((by decide +kernel : ¬IsPrimePow 2340) power).elim
  · exact term2341.excluded2341
  · exact ((by decide +kernel : ¬IsPrimePow 2342) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2343) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2344) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2345) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2346) power).elim
  · exact term2347.excluded2347
  · exact ((by decide +kernel : ¬IsPrimePow 2348) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2349) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2350) power).elim
  · exact term2351.excluded2351
  · exact ((by decide +kernel : ¬IsPrimePow 2352) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2353) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2354) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2355) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2356) power).elim
  · exact term2357.excluded2357
  · exact ((by decide +kernel : ¬IsPrimePow 2358) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2359) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2360) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2361) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2362) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2363) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2364) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2365) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2366) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2367) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2368) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2369) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2370) power).elim
  · exact term2371.excluded2371
  · exact ((by decide +kernel : ¬IsPrimePow 2372) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2373) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2374) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2375) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2376) power).elim
  · exact term2377.excluded2377
  · exact ((by decide +kernel : ¬IsPrimePow 2378) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2379) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2380) power).elim
  · exact term2381.excluded2381
  · exact ((by decide +kernel : ¬IsPrimePow 2382) power).elim
  · exact term2383.excluded2383
  · exact ((by decide +kernel : ¬IsPrimePow 2384) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2385) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2386) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2387) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2388) power).elim
  · exact term2389.excluded2389
  · exact ((by decide +kernel : ¬IsPrimePow 2390) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2391) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2392) power).elim
  · exact term2393.excluded2393
  · exact ((by decide +kernel : ¬IsPrimePow 2394) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2395) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2396) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2397) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2398) power).elim
  · exact term2399.excluded2399
  · exact ((by decide +kernel : ¬IsPrimePow 2400) power).elim
  · exact term2401.excluded2401
  · exact ((by decide +kernel : ¬IsPrimePow 2402) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2403) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2404) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2405) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2406) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2407) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2408) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2409) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2410) power).elim
  · exact term2411.excluded2411
  · exact ((by decide +kernel : ¬IsPrimePow 2412) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2413) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2414) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2415) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2416) power).elim
  · exact term2417.excluded2417
  · exact ((by decide +kernel : ¬IsPrimePow 2418) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2419) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2420) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2421) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2422) power).elim
  · exact term2423.excluded2423
  · exact ((by decide +kernel : ¬IsPrimePow 2424) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2425) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2426) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2427) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2428) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2429) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2430) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2431) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2432) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2433) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2434) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2435) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2436) power).elim
  · exact term2437.excluded2437
  · exact ((by decide +kernel : ¬IsPrimePow 2438) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2439) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2440) power).elim
  · exact term2441.excluded2441
  · exact ((by decide +kernel : ¬IsPrimePow 2442) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2443) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2444) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2445) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2446) power).elim

private def cachedStep := cutSmallCached point cap 2297 2446 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=2297) (last:=2446)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small2446 : PsiCarry := cutState% cachedStep, 150, small2296

private theorem checked : walk cachedStep 150 small2296 = small2446 := by
  decide +kernel

theorem smallCorrect2446 : SmallCorrect point cap small2446 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 150 smallCorrect2296
  rwa [checked] at exactState

#print axioms smallCorrect2446

end OppermannP2.MobiusChebyshev.Anchor30.Cut
