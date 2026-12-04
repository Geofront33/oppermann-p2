import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough1330

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1331

private def stepPoint : ℕ := point/1331
private def beginState : IntegerCarry := ⟨cutAt point cap/1331+1,0⟩

private def state256 : IntegerCarry := ⟨258,-695⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-920⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨806,-1425⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1647,-3548⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1268 : IntegerCarry := ⟨403360,-29⟩

private theorem step1268 : IntegerCarry.advance stepPoint Base18.values 244 state1024 = state1268 := by
  decide +kernel

private theorem through1268 : IntegerCarry.advance stepPoint Base18.values 1268 beginState = state1268 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 244 beginState).trans
    (by rw [through1024,step1268])

theorem excluded1331 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1331 = state1268.value :=
  excluded_of_chunks (rounds:=1268) (by decide) through1268 (by decide)

end term1331

namespace term1361

private def stepPoint : ℕ := point/1361
private def beginState : IntegerCarry := ⟨cutAt point cap/1361+1,0⟩

private def state256 : IntegerCarry := ⟨258,-629⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-864⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨810,-1440⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1708,-3481⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1254 : IntegerCarry := ⟨394468,34⟩

private theorem step1254 : IntegerCarry.advance stepPoint Base18.values 230 state1024 = state1254 := by
  decide +kernel

private theorem through1254 : IntegerCarry.advance stepPoint Base18.values 1254 beginState = state1254 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 230 beginState).trans
    (by rw [through1024,step1254])

theorem excluded1361 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1361 = state1254.value :=
  excluded_of_chunks (rounds:=1254) (by decide) through1254 (by decide)

end term1361

namespace term1367

private def stepPoint : ℕ := point/1367
private def beginState : IntegerCarry := ⟨cutAt point cap/1367+1,0⟩

private def state256 : IntegerCarry := ⟨258,-663⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-903⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨812,-1493⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1723,-3466⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1251 : IntegerCarry := ⟨392737,-9⟩

private theorem step1251 : IntegerCarry.advance stepPoint Base18.values 227 state1024 = state1251 := by
  decide +kernel

private theorem through1251 : IntegerCarry.advance stepPoint Base18.values 1251 beginState = state1251 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 227 beginState).trans
    (by rw [through1024,step1251])

theorem excluded1367 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1367 = state1251.value :=
  excluded_of_chunks (rounds:=1251) (by decide) through1251 (by decide)

end term1367

namespace term1369

private def stepPoint : ℕ := point/1369
private def beginState : IntegerCarry := ⟨cutAt point cap/1369+1,0⟩

private def state256 : IntegerCarry := ⟨258,-710⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-956⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨812,-1552⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1728,-3490⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1250 : IntegerCarry := ⟨392163,-52⟩

private theorem step1250 : IntegerCarry.advance stepPoint Base18.values 226 state1024 = state1250 := by
  decide +kernel

private theorem through1250 : IntegerCarry.advance stepPoint Base18.values 1250 beginState = state1250 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 226 beginState).trans
    (by rw [through1024,step1250])

theorem excluded1369 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1369 = state1250.value :=
  excluded_of_chunks (rounds:=1250) (by decide) through1250 (by decide)

end term1369

namespace term1373

private def stepPoint : ℕ := point/1373
private def beginState : IntegerCarry := ⟨cutAt point cap/1373+1,0⟩

private def state256 : IntegerCarry := ⟨258,-684⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-936⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨813,-1534⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1738,-3397⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1248 : IntegerCarry := ⟨391021,-33⟩

private theorem step1248 : IntegerCarry.advance stepPoint Base18.values 224 state1024 = state1248 := by
  decide +kernel

private theorem through1248 : IntegerCarry.advance stepPoint Base18.values 1248 beginState = state1248 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 224 beginState).trans
    (by rw [through1024,step1248])

theorem excluded1373 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1373 = state1248.value :=
  excluded_of_chunks (rounds:=1248) (by decide) through1248 (by decide)

end term1373

namespace term1381

private def stepPoint : ℕ := point/1381
private def beginState : IntegerCarry := ⟨cutAt point cap/1381+1,0⟩

private def state256 : IntegerCarry := ⟨258,-731⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-979⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨814,-1595⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1752,-3340⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1245 : IntegerCarry := ⟨388756,-73⟩

private theorem step1245 : IntegerCarry.advance stepPoint Base18.values 221 state1024 = state1245 := by
  decide +kernel

private theorem through1245 : IntegerCarry.advance stepPoint Base18.values 1245 beginState = state1245 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 221 beginState).trans
    (by rw [through1024,step1245])

theorem excluded1381 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1381 = state1245.value :=
  excluded_of_chunks (rounds:=1245) (by decide) through1245 (by decide)

end term1381

namespace term1399

private def stepPoint : ℕ := point/1399
private def beginState : IntegerCarry := ⟨cutAt point cap/1399+1,0⟩

private def state256 : IntegerCarry := ⟨258,-656⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-918⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨819,-1604⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1802,-3079⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1236 : IntegerCarry := ⟨383754,-2⟩

private theorem step1236 : IntegerCarry.advance stepPoint Base18.values 212 state1024 = state1236 := by
  decide +kernel

private theorem through1236 : IntegerCarry.advance stepPoint Base18.values 1236 beginState = state1236 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 212 beginState).trans
    (by rw [through1024,step1236])

theorem excluded1399 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1399 = state1236.value :=
  excluded_of_chunks (rounds:=1236) (by decide) through1236 (by decide)

end term1399

namespace term1409

private def stepPoint : ℕ := point/1409
private def beginState : IntegerCarry := ⟨cutAt point cap/1409+1,0⟩

private def state256 : IntegerCarry := ⟨258,-653⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-944⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨820,-1649⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1824,-3128⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1232 : IntegerCarry := ⟨381030,-17⟩

private theorem step1232 : IntegerCarry.advance stepPoint Base18.values 208 state1024 = state1232 := by
  decide +kernel

private theorem through1232 : IntegerCarry.advance stepPoint Base18.values 1232 beginState = state1232 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 208 beginState).trans
    (by rw [through1024,step1232])

theorem excluded1409 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1409 = state1232.value :=
  excluded_of_chunks (rounds:=1232) (by decide) through1232 (by decide)

end term1409

namespace term1423

private def stepPoint : ℕ := point/1423
private def beginState : IntegerCarry := ⟨cutAt point cap/1423+1,0⟩

private def state256 : IntegerCarry := ⟨258,-624⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-922⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨822,-1672⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1859,-3291⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1226 : IntegerCarry := ⟨377282,-4⟩

private theorem step1226 : IntegerCarry.advance stepPoint Base18.values 202 state1024 = state1226 := by
  decide +kernel

private theorem through1226 : IntegerCarry.advance stepPoint Base18.values 1226 beginState = state1226 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 202 beginState).trans
    (by rw [through1024,step1226])

theorem excluded1423 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1423 = state1226.value :=
  excluded_of_chunks (rounds:=1226) (by decide) through1226 (by decide)

end term1423

namespace term1427

private def stepPoint : ℕ := point/1427
private def beginState : IntegerCarry := ⟨cutAt point cap/1427+1,0⟩

private def state256 : IntegerCarry := ⟨258,-607⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-918⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨824,-1684⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1872,-3386⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1224 : IntegerCarry := ⟨376224,11⟩

private theorem step1224 : IntegerCarry.advance stepPoint Base18.values 200 state1024 = state1224 := by
  decide +kernel

private theorem through1224 : IntegerCarry.advance stepPoint Base18.values 1224 beginState = state1224 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 200 beginState).trans
    (by rw [through1024,step1224])

theorem excluded1427 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1427 = state1224.value :=
  excluded_of_chunks (rounds:=1224) (by decide) through1224 (by decide)

end term1427

namespace term1429

private def stepPoint : ℕ := point/1429
private def beginState : IntegerCarry := ⟨cutAt point cap/1429+1,0⟩

private def state256 : IntegerCarry := ⟨258,-635⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-931⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨824,-1700⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1879,-3471⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1223 : IntegerCarry := ⟨375697,-3⟩

private theorem step1223 : IntegerCarry.advance stepPoint Base18.values 199 state1024 = state1223 := by
  decide +kernel

private theorem through1223 : IntegerCarry.advance stepPoint Base18.values 1223 beginState = state1223 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 199 beginState).trans
    (by rw [through1024,step1223])

theorem excluded1429 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1429 = state1223.value :=
  excluded_of_chunks (rounds:=1223) (by decide) through1223 (by decide)

end term1429

namespace term1433

private def stepPoint : ℕ := point/1433
private def beginState : IntegerCarry := ⟨cutAt point cap/1433+1,0⟩

private def state256 : IntegerCarry := ⟨258,-637⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-937⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨824,-1726⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1883,-3558⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1222 : IntegerCarry := ⟨374649,-25⟩

private theorem step1222 : IntegerCarry.advance stepPoint Base18.values 198 state1024 = state1222 := by
  decide +kernel

private theorem through1222 : IntegerCarry.advance stepPoint Base18.values 1222 beginState = state1222 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 198 beginState).trans
    (by rw [through1024,step1222])

theorem excluded1433 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1433 = state1222.value :=
  excluded_of_chunks (rounds:=1222) (by decide) through1222 (by decide)

end term1433

namespace term1439

private def stepPoint : ℕ := point/1439
private def beginState : IntegerCarry := ⟨cutAt point cap/1439+1,0⟩

private def state256 : IntegerCarry := ⟨258,-615⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-924⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨826,-1727⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1904,-3719⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1219 : IntegerCarry := ⟨373087,-3⟩

private theorem step1219 : IntegerCarry.advance stepPoint Base18.values 195 state1024 = state1219 := by
  decide +kernel

private theorem through1219 : IntegerCarry.advance stepPoint Base18.values 1219 beginState = state1219 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 195 beginState).trans
    (by rw [through1024,step1219])

theorem excluded1439 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1439 = state1219.value :=
  excluded_of_chunks (rounds:=1219) (by decide) through1219 (by decide)

end term1439

namespace term1447

private def stepPoint : ℕ := point/1447
private def beginState : IntegerCarry := ⟨cutAt point cap/1447+1,0⟩

private def state256 : IntegerCarry := ⟨258,-544⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-874⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨827,-1709⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1923,-3817⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1216 : IntegerCarry := ⟨371024,43⟩

private theorem step1216 : IntegerCarry.advance stepPoint Base18.values 192 state1024 = state1216 := by
  decide +kernel

private theorem through1216 : IntegerCarry.advance stepPoint Base18.values 1216 beginState = state1216 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 192 beginState).trans
    (by rw [through1024,step1216])

theorem excluded1447 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1447 = state1216.value :=
  excluded_of_chunks (rounds:=1216) (by decide) through1216 (by decide)

end term1447

namespace term1451

private def stepPoint : ℕ := point/1451
private def beginState : IntegerCarry := ⟨cutAt point cap/1451+1,0⟩

private def state256 : IntegerCarry := ⟨258,-493⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-834⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨828,-1674⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1938,-3859⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1214 : IntegerCarry := ⟨370001,91⟩

private theorem step1214 : IntegerCarry.advance stepPoint Base18.values 190 state1024 = state1214 := by
  decide +kernel

private theorem through1214 : IntegerCarry.advance stepPoint Base18.values 1214 beginState = state1214 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 190 beginState).trans
    (by rw [through1024,step1214])

theorem excluded1451 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1451 = state1214.value :=
  excluded_of_chunks (rounds:=1214) (by decide) through1214 (by decide)

end term1451

namespace term1453

private def stepPoint : ℕ := point/1453
private def beginState : IntegerCarry := ⟨cutAt point cap/1453+1,0⟩

private def state256 : IntegerCarry := ⟨258,-491⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-814⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨829,-1664⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1945,-3867⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1213 : IntegerCarry := ⟨369492,111⟩

private theorem step1213 : IntegerCarry.advance stepPoint Base18.values 189 state1024 = state1213 := by
  decide +kernel

private theorem through1213 : IntegerCarry.advance stepPoint Base18.values 1213 beginState = state1213 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 189 beginState).trans
    (by rw [through1024,step1213])

theorem excluded1453 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1453 = state1213.value :=
  excluded_of_chunks (rounds:=1213) (by decide) through1213 (by decide)

end term1453

namespace term1459

private def stepPoint : ℕ := point/1459
private def beginState : IntegerCarry := ⟨cutAt point cap/1459+1,0⟩

private def state256 : IntegerCarry := ⟨258,-465⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-812⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨829,-1686⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1958,-3913⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1211 : IntegerCarry := ⟨367972,120⟩

private theorem step1211 : IntegerCarry.advance stepPoint Base18.values 187 state1024 = state1211 := by
  decide +kernel

private theorem through1211 : IntegerCarry.advance stepPoint Base18.values 1211 beginState = state1211 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 187 beginState).trans
    (by rw [through1024,step1211])

theorem excluded1459 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1459 = state1211.value :=
  excluded_of_chunks (rounds:=1211) (by decide) through1211 (by decide)

end term1459

namespace term1471

private def stepPoint : ℕ := point/1471
private def beginState : IntegerCarry := ⟨cutAt point cap/1471+1,0⟩

private def state256 : IntegerCarry := ⟨258,-446⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-826⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨832,-1752⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1995,-4079⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1206 : IntegerCarry := ⟨364971,109⟩

private theorem step1206 : IntegerCarry.advance stepPoint Base18.values 182 state1024 = state1206 := by
  decide +kernel

private theorem through1206 : IntegerCarry.advance stepPoint Base18.values 1206 beginState = state1206 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 182 beginState).trans
    (by rw [through1024,step1206])

theorem excluded1471 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1471 = state1206.value :=
  excluded_of_chunks (rounds:=1206) (by decide) through1206 (by decide)

end term1471

namespace term1481

private def stepPoint : ℕ := point/1481
private def beginState : IntegerCarry := ⟨cutAt point cap/1481+1,0⟩

private def state256 : IntegerCarry := ⟨258,-367⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-764⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨834,-1717⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2026,-4151⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1202 : IntegerCarry := ⟨362506,174⟩

private theorem step1202 : IntegerCarry.advance stepPoint Base18.values 178 state1024 = state1202 := by
  decide +kernel

private theorem through1202 : IntegerCarry.advance stepPoint Base18.values 1202 beginState = state1202 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 178 beginState).trans
    (by rw [through1024,step1202])

theorem excluded1481 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1481 = state1202.value :=
  excluded_of_chunks (rounds:=1202) (by decide) through1202 (by decide)

end term1481

namespace term1483

private def stepPoint : ℕ := point/1483
private def beginState : IntegerCarry := ⟨cutAt point cap/1483+1,0⟩

private def state256 : IntegerCarry := ⟨258,-337⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-755⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨835,-1711⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2034,-4158⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1201 : IntegerCarry := ⟨362017,182⟩

private theorem step1201 : IntegerCarry.advance stepPoint Base18.values 177 state1024 = state1201 := by
  decide +kernel

private theorem through1201 : IntegerCarry.advance stepPoint Base18.values 1201 beginState = state1201 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 177 beginState).trans
    (by rw [through1024,step1201])

theorem excluded1483 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1483 = state1201.value :=
  excluded_of_chunks (rounds:=1201) (by decide) through1201 (by decide)

end term1483

namespace term1487

private def stepPoint : ℕ := point/1487
private def beginState : IntegerCarry := ⟨cutAt point cap/1487+1,0⟩

private def state256 : IntegerCarry := ⟨258,-376⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-808⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨836,-1757⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2052,-4259⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1199 : IntegerCarry := ⟨361043,148⟩

private theorem step1199 : IntegerCarry.advance stepPoint Base18.values 175 state1024 = state1199 := by
  decide +kernel

private theorem through1199 : IntegerCarry.advance stepPoint Base18.values 1199 beginState = state1199 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 175 beginState).trans
    (by rw [through1024,step1199])

theorem excluded1487 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1487 = state1199.value :=
  excluded_of_chunks (rounds:=1199) (by decide) through1199 (by decide)

end term1487

namespace term1489

private def stepPoint : ℕ := point/1489
private def beginState : IntegerCarry := ⟨cutAt point cap/1489+1,0⟩

private def state256 : IntegerCarry := ⟨258,-358⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-794⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨837,-1752⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2061,-4297⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1198 : IntegerCarry := ⟨360559,157⟩

private theorem step1198 : IntegerCarry.advance stepPoint Base18.values 174 state1024 = state1198 := by
  decide +kernel

private theorem through1198 : IntegerCarry.advance stepPoint Base18.values 1198 beginState = state1198 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 174 beginState).trans
    (by rw [through1024,step1198])

theorem excluded1489 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1489 = state1198.value :=
  excluded_of_chunks (rounds:=1198) (by decide) through1198 (by decide)

end term1489

namespace term1493

private def stepPoint : ℕ := point/1493
private def beginState : IntegerCarry := ⟨cutAt point cap/1493+1,0⟩

private def state256 : IntegerCarry := ⟨258,-308⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-752⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨837,-1699⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2067,-4280⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1197 : IntegerCarry := ⟨359593,205⟩

private theorem step1197 : IntegerCarry.advance stepPoint Base18.values 173 state1024 = state1197 := by
  decide +kernel

private theorem through1197 : IntegerCarry.advance stepPoint Base18.values 1197 beginState = state1197 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 173 beginState).trans
    (by rw [through1024,step1197])

theorem excluded1493 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1493 = state1197.value :=
  excluded_of_chunks (rounds:=1197) (by decide) through1197 (by decide)

end term1493

namespace term1499

private def stepPoint : ℕ := point/1499
private def beginState : IntegerCarry := ⟨cutAt point cap/1499+1,0⟩

private def state256 : IntegerCarry := ⟨258,-292⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-759⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨839,-1704⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2095,-4354⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1194 : IntegerCarry := ⟨358153,196⟩

private theorem step1194 : IntegerCarry.advance stepPoint Base18.values 170 state1024 = state1194 := by
  decide +kernel

private theorem through1194 : IntegerCarry.advance stepPoint Base18.values 1194 beginState = state1194 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 170 beginState).trans
    (by rw [through1024,step1194])

theorem excluded1499 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1499 = state1194.value :=
  excluded_of_chunks (rounds:=1194) (by decide) through1194 (by decide)

end term1499

private def cacheWords : ℕ → ℤ
  | 1331 => -29
  | 1361 => 34
  | 1367 => -9
  | 1369 => -52
  | 1373 => -33
  | 1381 => -73
  | 1399 => -2
  | 1409 => -17
  | 1423 => -4
  | 1427 => 11
  | 1429 => -3
  | 1433 => -25
  | 1439 => -3
  | 1447 => 43
  | 1451 => 91
  | 1453 => 111
  | 1459 => 120
  | 1471 => 109
  | 1481 => 174
  | 1483 => 182
  | 1487 => 148
  | 1489 => 157
  | 1493 => 205
  | 1499 => 196
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1331≤k) (hi : k≤1510) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1331.excluded1331
  · exact ((by decide +kernel : ¬IsPrimePow 1332) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1333) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1334) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1335) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1336) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1337) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1338) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1339) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1340) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1341) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1342) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1343) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1344) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1345) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1346) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1347) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1348) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1349) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1350) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1351) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1352) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1353) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1354) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1355) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1356) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1357) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1358) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1359) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1360) power).elim
  · exact term1361.excluded1361
  · exact ((by decide +kernel : ¬IsPrimePow 1362) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1363) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1364) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1365) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1366) power).elim
  · exact term1367.excluded1367
  · exact ((by decide +kernel : ¬IsPrimePow 1368) power).elim
  · exact term1369.excluded1369
  · exact ((by decide +kernel : ¬IsPrimePow 1370) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1371) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1372) power).elim
  · exact term1373.excluded1373
  · exact ((by decide +kernel : ¬IsPrimePow 1374) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1375) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1376) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1377) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1378) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1379) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1380) power).elim
  · exact term1381.excluded1381
  · exact ((by decide +kernel : ¬IsPrimePow 1382) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1383) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1384) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1385) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1386) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1387) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1388) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1389) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1390) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1391) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1392) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1393) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1394) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1395) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1396) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1397) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1398) power).elim
  · exact term1399.excluded1399
  · exact ((by decide +kernel : ¬IsPrimePow 1400) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1401) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1402) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1403) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1404) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1405) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1406) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1407) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1408) power).elim
  · exact term1409.excluded1409
  · exact ((by decide +kernel : ¬IsPrimePow 1410) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1411) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1412) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1413) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1414) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1415) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1416) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1417) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1418) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1419) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1420) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1421) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1422) power).elim
  · exact term1423.excluded1423
  · exact ((by decide +kernel : ¬IsPrimePow 1424) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1425) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1426) power).elim
  · exact term1427.excluded1427
  · exact ((by decide +kernel : ¬IsPrimePow 1428) power).elim
  · exact term1429.excluded1429
  · exact ((by decide +kernel : ¬IsPrimePow 1430) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1431) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1432) power).elim
  · exact term1433.excluded1433
  · exact ((by decide +kernel : ¬IsPrimePow 1434) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1435) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1436) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1437) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1438) power).elim
  · exact term1439.excluded1439
  · exact ((by decide +kernel : ¬IsPrimePow 1440) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1441) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1442) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1443) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1444) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1445) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1446) power).elim
  · exact term1447.excluded1447
  · exact ((by decide +kernel : ¬IsPrimePow 1448) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1449) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1450) power).elim
  · exact term1451.excluded1451
  · exact ((by decide +kernel : ¬IsPrimePow 1452) power).elim
  · exact term1453.excluded1453
  · exact ((by decide +kernel : ¬IsPrimePow 1454) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1455) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1456) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1457) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1458) power).elim
  · exact term1459.excluded1459
  · exact ((by decide +kernel : ¬IsPrimePow 1460) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1461) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1462) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1463) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1464) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1465) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1466) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1467) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1468) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1469) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1470) power).elim
  · exact term1471.excluded1471
  · exact ((by decide +kernel : ¬IsPrimePow 1472) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1473) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1474) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1475) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1476) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1477) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1478) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1479) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1480) power).elim
  · exact term1481.excluded1481
  · exact ((by decide +kernel : ¬IsPrimePow 1482) power).elim
  · exact term1483.excluded1483
  · exact ((by decide +kernel : ¬IsPrimePow 1484) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1485) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1486) power).elim
  · exact term1487.excluded1487
  · exact ((by decide +kernel : ¬IsPrimePow 1488) power).elim
  · exact term1489.excluded1489
  · exact ((by decide +kernel : ¬IsPrimePow 1490) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1491) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1492) power).elim
  · exact term1493.excluded1493
  · exact ((by decide +kernel : ¬IsPrimePow 1494) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1495) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1496) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1497) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1498) power).elim
  · exact term1499.excluded1499
  · exact ((by decide +kernel : ¬IsPrimePow 1500) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1501) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1502) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1503) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1504) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1505) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1506) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1507) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1508) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1509) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1510) power).elim

private def cachedStep := cutSmallCached point cap 1331 1510 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1331) (last:=1510)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1510 : PsiCarry := cutState% cachedStep, 180, small1330

private theorem checked : walk cachedStep 180 small1330 = small1510 := by
  decide +kernel

theorem smallCorrect1510 : SmallCorrect point cap small1510 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 180 smallCorrect1330
  rwa [checked] at exactState

#print axioms smallCorrect1510

end OppermannP2.MobiusChebyshev.Anchor29.Cut
