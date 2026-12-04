import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough2142

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term2143

private def stepPoint : ℕ := point/2143
private def beginState : IntegerCarry := ⟨cutAt point cap/2143+1,0⟩

private def state256 : IntegerCarry := ⟨258,-312⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1116⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨776,-1817⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1285,-2585⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3740,-7101⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1413 : IntegerCarry := ⟨501047,69⟩

private theorem step1413 : IntegerCarry.advance stepPoint Base18.values 133 state1280 = state1413 := by
  decide +kernel

private theorem through1413 : IntegerCarry.advance stepPoint Base18.values 1413 beginState = state1413 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 133 beginState).trans
    (by rw [through1280,step1413])

theorem excluded2143 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2143 = state1413.value :=
  excluded_of_chunks (rounds:=1413) (by decide) through1413 (by decide)

end term2143

namespace term2153

private def stepPoint : ℕ := point/2153
private def beginState : IntegerCarry := ⟨cutAt point cap/2153+1,0⟩

private def state256 : IntegerCarry := ⟨258,-358⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1165⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨776,-1876⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1289,-2649⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3808,-7348⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1410 : IntegerCarry := ⟨498719,13⟩

private theorem step1410 : IntegerCarry.advance stepPoint Base18.values 130 state1280 = state1410 := by
  decide +kernel

private theorem through1410 : IntegerCarry.advance stepPoint Base18.values 1410 beginState = state1410 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 130 beginState).trans
    (by rw [through1280,step1410])

theorem excluded2153 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2153 = state1410.value :=
  excluded_of_chunks (rounds:=1410) (by decide) through1410 (by decide)

end term2153

namespace term2161

private def stepPoint : ℕ := point/2161
private def beginState : IntegerCarry := ⟨cutAt point cap/2161+1,0⟩

private def state256 : IntegerCarry := ⟨258,-371⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1157⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨777,-1882⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1294,-2670⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3882,-7472⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1407 : IntegerCarry := ⟨496873,6⟩

private theorem step1407 : IntegerCarry.advance stepPoint Base18.values 127 state1280 = state1407 := by
  decide +kernel

private theorem through1407 : IntegerCarry.advance stepPoint Base18.values 1407 beginState = state1407 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 127 beginState).trans
    (by rw [through1280,step1407])

theorem excluded2161 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2161 = state1407.value :=
  excluded_of_chunks (rounds:=1407) (by decide) through1407 (by decide)

end term2161

namespace term2179

private def stepPoint : ℕ := point/2179
private def beginState : IntegerCarry := ⟨cutAt point cap/2179+1,0⟩

private def state256 : IntegerCarry := ⟨258,-390⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1160⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨778,-1896⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1304,-2714⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4040,-7686⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1401 : IntegerCarry := ⟨492769,-11⟩

private theorem step1401 : IntegerCarry.advance stepPoint Base18.values 121 state1280 = state1401 := by
  decide +kernel

private theorem through1401 : IntegerCarry.advance stepPoint Base18.values 1401 beginState = state1401 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 121 beginState).trans
    (by rw [through1280,step1401])

theorem excluded2179 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2179 = state1401.value :=
  excluded_of_chunks (rounds:=1401) (by decide) through1401 (by decide)

end term2179

namespace term2187

private def stepPoint : ℕ := point/2187
private def beginState : IntegerCarry := ⟨cutAt point cap/2187+1,0⟩

private def state256 : IntegerCarry := ⟨258,-388⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1145⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨777,-1889⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1306,-2720⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4092,-7857⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1399 : IntegerCarry := ⟨490966,-10⟩

private theorem step1399 : IntegerCarry.advance stepPoint Base18.values 119 state1280 = state1399 := by
  decide +kernel

private theorem through1399 : IntegerCarry.advance stepPoint Base18.values 1399 beginState = state1399 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 119 beginState).trans
    (by rw [through1280,step1399])

theorem excluded2187 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2187 = state1399.value :=
  excluded_of_chunks (rounds:=1399) (by decide) through1399 (by decide)

end term2187

namespace term2197

private def stepPoint : ℕ := point/2197
private def beginState : IntegerCarry := ⟨cutAt point cap/2197+1,0⟩

private def state256 : IntegerCarry := ⟨258,-409⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1135⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨777,-1887⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1311,-2737⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4178,-8242⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1396 : IntegerCarry := ⟨488731,-11⟩

private theorem step1396 : IntegerCarry.advance stepPoint Base18.values 116 state1280 = state1396 := by
  decide +kernel

private theorem through1396 : IntegerCarry.advance stepPoint Base18.values 1396 beginState = state1396 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 116 beginState).trans
    (by rw [through1280,step1396])

theorem excluded2197 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2197 = state1396.value :=
  excluded_of_chunks (rounds:=1396) (by decide) through1396 (by decide)

end term2197

namespace term2203

private def stepPoint : ℕ := point/2203
private def beginState : IntegerCarry := ⟨cutAt point cap/2203+1,0⟩

private def state256 : IntegerCarry := ⟨258,-382⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1118⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨778,-1881⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1314,-2727⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4239,-8576⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1394 : IntegerCarry := ⟨487400,-5⟩

private theorem step1394 : IntegerCarry.advance stepPoint Base18.values 114 state1280 = state1394 := by
  decide +kernel

private theorem through1394 : IntegerCarry.advance stepPoint Base18.values 1394 beginState = state1394 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 114 beginState).trans
    (by rw [through1280,step1394])

theorem excluded2203 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2203 = state1394.value :=
  excluded_of_chunks (rounds:=1394) (by decide) through1394 (by decide)

end term2203

namespace term2207

private def stepPoint : ℕ := point/2207
private def beginState : IntegerCarry := ⟨cutAt point cap/2207+1,0⟩

private def state256 : IntegerCarry := ⟨258,-432⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1155⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨778,-1921⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1315,-2765⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4268,-8819⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1393 : IntegerCarry := ⟨486517,-44⟩

private theorem step1393 : IntegerCarry.advance stepPoint Base18.values 113 state1280 = state1393 := by
  decide +kernel

private theorem through1393 : IntegerCarry.advance stepPoint Base18.values 1393 beginState = state1393 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 113 beginState).trans
    (by rw [through1280,step1393])

theorem excluded2207 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2207 = state1393.value :=
  excluded_of_chunks (rounds:=1393) (by decide) through1393 (by decide)

end term2207

namespace term2209

private def stepPoint : ℕ := point/2209
private def beginState : IntegerCarry := ⟨cutAt point cap/2209+1,0⟩

private def state256 : IntegerCarry := ⟨258,-456⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1185⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨778,-1957⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1318,-2799⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4302,-9026⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1392 : IntegerCarry := ⟨486076,-71⟩

private theorem step1392 : IntegerCarry.advance stepPoint Base18.values 112 state1280 = state1392 := by
  decide +kernel

private theorem through1392 : IntegerCarry.advance stepPoint Base18.values 1392 beginState = state1392 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 112 beginState).trans
    (by rw [through1280,step1392])

theorem excluded2209 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2209 = state1392.value :=
  excluded_of_chunks (rounds:=1392) (by decide) through1392 (by decide)

end term2209

namespace term2213

private def stepPoint : ℕ := point/2213
private def beginState : IntegerCarry := ⟨cutAt point cap/2213+1,0⟩

private def state256 : IntegerCarry := ⟨258,-457⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1157⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨778,-1928⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1319,-2769⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4333,-9142⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1391 : IntegerCarry := ⟨485198,-47⟩

private theorem step1391 : IntegerCarry.advance stepPoint Base18.values 111 state1280 = state1391 := by
  decide +kernel

private theorem through1391 : IntegerCarry.advance stepPoint Base18.values 1391 beginState = state1391 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 111 beginState).trans
    (by rw [through1280,step1391])

theorem excluded2213 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2213 = state1391.value :=
  excluded_of_chunks (rounds:=1391) (by decide) through1391 (by decide)

end term2213

namespace term2221

private def stepPoint : ℕ := point/2221
private def beginState : IntegerCarry := ⟨cutAt point cap/2221+1,0⟩

private def state256 : IntegerCarry := ⟨258,-399⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1092⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨779,-1890⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1325,-2709⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4436,-9569⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1388 : IntegerCarry := ⟨483450,3⟩

private theorem step1388 : IntegerCarry.advance stepPoint Base18.values 108 state1280 = state1388 := by
  decide +kernel

private theorem through1388 : IntegerCarry.advance stepPoint Base18.values 1388 beginState = state1388 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 108 beginState).trans
    (by rw [through1280,step1388])

theorem excluded2221 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2221 = state1388.value :=
  excluded_of_chunks (rounds:=1388) (by decide) through1388 (by decide)

end term2221

namespace term2237

private def stepPoint : ℕ := point/2237
private def beginState : IntegerCarry := ⟨cutAt point cap/2237+1,0⟩

private def state256 : IntegerCarry := ⟨258,-438⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1111⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨780,-1942⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1334,-2735⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4616,-10098⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1383 : IntegerCarry := ⟨479992,-43⟩

private theorem step1383 : IntegerCarry.advance stepPoint Base18.values 103 state1280 = state1383 := by
  decide +kernel

private theorem through1383 : IntegerCarry.advance stepPoint Base18.values 1383 beginState = state1383 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 103 beginState).trans
    (by rw [through1280,step1383])

theorem excluded2237 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2237 = state1383.value :=
  excluded_of_chunks (rounds:=1383) (by decide) through1383 (by decide)

end term2237

namespace term2239

private def stepPoint : ℕ := point/2239
private def beginState : IntegerCarry := ⟨cutAt point cap/2239+1,0⟩

private def state256 : IntegerCarry := ⟨258,-429⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1107⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨779,-1935⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1333,-2726⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4612,-10079⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1383 : IntegerCarry := ⟨479564,-31⟩

private theorem step1383 : IntegerCarry.advance stepPoint Base18.values 103 state1280 = state1383 := by
  decide +kernel

private theorem through1383 : IntegerCarry.advance stepPoint Base18.values 1383 beginState = state1383 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 103 beginState).trans
    (by rw [through1280,step1383])

theorem excluded2239 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2239 = state1383.value :=
  excluded_of_chunks (rounds:=1383) (by decide) through1383 (by decide)

end term2239

namespace term2243

private def stepPoint : ℕ := point/2243
private def beginState : IntegerCarry := ⟨cutAt point cap/2243+1,0⟩

private def state256 : IntegerCarry := ⟨258,-404⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1071⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨780,-1912⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1338,-2713⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4694,-10179⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1381 : IntegerCarry := ⟨478708,-17⟩

private theorem step1381 : IntegerCarry.advance stepPoint Base18.values 101 state1280 = state1381 := by
  decide +kernel

private theorem through1381 : IntegerCarry.advance stepPoint Base18.values 1381 beginState = state1381 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 101 beginState).trans
    (by rw [through1280,step1381])

theorem excluded2243 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2243 = state1381.value :=
  excluded_of_chunks (rounds:=1381) (by decide) through1381 (by decide)

end term2243

namespace term2251

private def stepPoint : ℕ := point/2251
private def beginState : IntegerCarry := ⟨cutAt point cap/2251+1,0⟩

private def state256 : IntegerCarry := ⟨258,-426⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1083⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨780,-1923⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1340,-2721⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4771,-10109⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1379 : IntegerCarry := ⟨477007,-34⟩

private theorem step1379 : IntegerCarry.advance stepPoint Base18.values 99 state1280 = state1379 := by
  decide +kernel

private theorem through1379 : IntegerCarry.advance stepPoint Base18.values 1379 beginState = state1379 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 99 beginState).trans
    (by rw [through1280,step1379])

theorem excluded2251 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2251 = state1379.value :=
  excluded_of_chunks (rounds:=1379) (by decide) through1379 (by decide)

end term2251

namespace term2267

private def stepPoint : ℕ := point/2267
private def beginState : IntegerCarry := ⟨cutAt point cap/2267+1,0⟩

private def state256 : IntegerCarry := ⟨258,-495⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1118⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨781,-1974⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1350,-2755⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4986,-9740⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1374 : IntegerCarry := ⟨473640,-83⟩

private theorem step1374 : IntegerCarry.advance stepPoint Base18.values 94 state1280 = state1374 := by
  decide +kernel

private theorem through1374 : IntegerCarry.advance stepPoint Base18.values 1374 beginState = state1374 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 94 beginState).trans
    (by rw [through1280,step1374])

theorem excluded2267 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2267 = state1374.value :=
  excluded_of_chunks (rounds:=1374) (by decide) through1374 (by decide)

end term2267

namespace term2269

private def stepPoint : ℕ := point/2269
private def beginState : IntegerCarry := ⟨cutAt point cap/2269+1,0⟩

private def state256 : IntegerCarry := ⟨258,-484⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1127⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨781,-1982⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1353,-2759⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5035,-9692⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1373 : IntegerCarry := ⟨473223,-97⟩

private theorem step1373 : IntegerCarry.advance stepPoint Base18.values 93 state1280 = state1373 := by
  decide +kernel

private theorem through1373 : IntegerCarry.advance stepPoint Base18.values 1373 beginState = state1373 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 93 beginState).trans
    (by rw [through1280,step1373])

theorem excluded2269 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2269 = state1373.value :=
  excluded_of_chunks (rounds:=1373) (by decide) through1373 (by decide)

end term2269

namespace term2273

private def stepPoint : ℕ := point/2273
private def beginState : IntegerCarry := ⟨cutAt point cap/2273+1,0⟩

private def state256 : IntegerCarry := ⟨258,-503⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1138⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨781,-1987⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1354,-2762⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5080,-9683⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1372 : IntegerCarry := ⟨472390,-108⟩

private theorem step1372 : IntegerCarry.advance stepPoint Base18.values 92 state1280 = state1372 := by
  decide +kernel

private theorem through1372 : IntegerCarry.advance stepPoint Base18.values 1372 beginState = state1372 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 92 beginState).trans
    (by rw [through1280,step1372])

theorem excluded2273 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2273 = state1372.value :=
  excluded_of_chunks (rounds:=1372) (by decide) through1372 (by decide)

end term2273

namespace term2281

private def stepPoint : ℕ := point/2281
private def beginState : IntegerCarry := ⟨cutAt point cap/2281+1,0⟩

private def state256 : IntegerCarry := ⟨258,-520⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1147⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨781,-1982⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1357,-2749⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5173,-9772⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1370 : IntegerCarry := ⟨470733,-115⟩

private theorem step1370 : IntegerCarry.advance stepPoint Base18.values 90 state1280 = state1370 := by
  decide +kernel

private theorem through1370 : IntegerCarry.advance stepPoint Base18.values 1370 beginState = state1370 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 90 beginState).trans
    (by rw [through1280,step1370])

theorem excluded2281 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2281 = state1370.value :=
  excluded_of_chunks (rounds:=1370) (by decide) through1370 (by decide)

end term2281

namespace term2287

private def stepPoint : ℕ := point/2287
private def beginState : IntegerCarry := ⟨cutAt point cap/2287+1,0⟩

private def state256 : IntegerCarry := ⟨258,-520⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1141⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨782,-1973⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1361,-2717⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5276,-9979⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1368 : IntegerCarry := ⟨469498,-118⟩

private theorem step1368 : IntegerCarry.advance stepPoint Base18.values 88 state1280 = state1368 := by
  decide +kernel

private theorem through1368 : IntegerCarry.advance stepPoint Base18.values 1368 beginState = state1368 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 88 beginState).trans
    (by rw [through1280,step1368])

theorem excluded2287 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2287 = state1368.value :=
  excluded_of_chunks (rounds:=1368) (by decide) through1368 (by decide)

end term2287

namespace term2293

private def stepPoint : ℕ := point/2293
private def beginState : IntegerCarry := ⟨cutAt point cap/2293+1,0⟩

private def state256 : IntegerCarry := ⟨258,-533⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1160⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨782,-1984⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1366,-2709⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5383,-10097⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1366 : IntegerCarry := ⟨468270,-141⟩

private theorem step1366 : IntegerCarry.advance stepPoint Base18.values 86 state1280 = state1366 := by
  decide +kernel

private theorem through1366 : IntegerCarry.advance stepPoint Base18.values 1366 beginState = state1366 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 86 beginState).trans
    (by rw [through1280,step1366])

theorem excluded2293 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2293 = state1366.value :=
  excluded_of_chunks (rounds:=1366) (by decide) through1366 (by decide)

end term2293

private def cacheWords : ℕ → ℤ
  | 2143 => 69
  | 2153 => 13
  | 2161 => 6
  | 2179 => -11
  | 2187 => -10
  | 2197 => -11
  | 2203 => -5
  | 2207 => -44
  | 2209 => -71
  | 2213 => -47
  | 2221 => 3
  | 2237 => -43
  | 2239 => -31
  | 2243 => -17
  | 2251 => -34
  | 2267 => -83
  | 2269 => -97
  | 2273 => -108
  | 2281 => -115
  | 2287 => -118
  | 2293 => -141
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 2143≤k) (hi : k≤2296) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term2143.excluded2143
  · exact ((by decide +kernel : ¬IsPrimePow 2144) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2145) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2146) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2147) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2148) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2149) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2150) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2151) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2152) power).elim
  · exact term2153.excluded2153
  · exact ((by decide +kernel : ¬IsPrimePow 2154) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2155) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2156) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2157) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2158) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2159) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2160) power).elim
  · exact term2161.excluded2161
  · exact ((by decide +kernel : ¬IsPrimePow 2162) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2163) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2164) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2165) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2166) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2167) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2168) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2169) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2170) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2171) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2172) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2173) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2174) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2175) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2176) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2177) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2178) power).elim
  · exact term2179.excluded2179
  · exact ((by decide +kernel : ¬IsPrimePow 2180) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2181) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2182) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2183) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2184) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2185) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2186) power).elim
  · exact term2187.excluded2187
  · exact ((by decide +kernel : ¬IsPrimePow 2188) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2189) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2190) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2191) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2192) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2193) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2194) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2195) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2196) power).elim
  · exact term2197.excluded2197
  · exact ((by decide +kernel : ¬IsPrimePow 2198) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2199) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2200) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2201) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2202) power).elim
  · exact term2203.excluded2203
  · exact ((by decide +kernel : ¬IsPrimePow 2204) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2205) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2206) power).elim
  · exact term2207.excluded2207
  · exact ((by decide +kernel : ¬IsPrimePow 2208) power).elim
  · exact term2209.excluded2209
  · exact ((by decide +kernel : ¬IsPrimePow 2210) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2211) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2212) power).elim
  · exact term2213.excluded2213
  · exact ((by decide +kernel : ¬IsPrimePow 2214) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2215) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2216) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2217) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2218) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2219) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2220) power).elim
  · exact term2221.excluded2221
  · exact ((by decide +kernel : ¬IsPrimePow 2222) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2223) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2224) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2225) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2226) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2227) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2228) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2229) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2230) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2231) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2232) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2233) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2234) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2235) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2236) power).elim
  · exact term2237.excluded2237
  · exact ((by decide +kernel : ¬IsPrimePow 2238) power).elim
  · exact term2239.excluded2239
  · exact ((by decide +kernel : ¬IsPrimePow 2240) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2241) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2242) power).elim
  · exact term2243.excluded2243
  · exact ((by decide +kernel : ¬IsPrimePow 2244) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2245) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2246) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2247) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2248) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2249) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2250) power).elim
  · exact term2251.excluded2251
  · exact ((by decide +kernel : ¬IsPrimePow 2252) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2253) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2254) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2255) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2256) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2257) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2258) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2259) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2260) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2261) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2262) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2263) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2264) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2265) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2266) power).elim
  · exact term2267.excluded2267
  · exact ((by decide +kernel : ¬IsPrimePow 2268) power).elim
  · exact term2269.excluded2269
  · exact ((by decide +kernel : ¬IsPrimePow 2270) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2271) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2272) power).elim
  · exact term2273.excluded2273
  · exact ((by decide +kernel : ¬IsPrimePow 2274) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2275) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2276) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2277) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2278) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2279) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2280) power).elim
  · exact term2281.excluded2281
  · exact ((by decide +kernel : ¬IsPrimePow 2282) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2283) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2284) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2285) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2286) power).elim
  · exact term2287.excluded2287
  · exact ((by decide +kernel : ¬IsPrimePow 2288) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2289) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2290) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2291) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2292) power).elim
  · exact term2293.excluded2293
  · exact ((by decide +kernel : ¬IsPrimePow 2294) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2295) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2296) power).elim

private def cachedStep := cutSmallCached point cap 2143 2296 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=2143) (last:=2296)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small2296 : PsiCarry := cutState% cachedStep, 154, small2142

private theorem checked : walk cachedStep 154 small2142 = small2296 := by
  decide +kernel

theorem smallCorrect2296 : SmallCorrect point cap small2296 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 154 smallCorrect2142
  rwa [checked] at exactState

#print axioms smallCorrect2296

end OppermannP2.MobiusChebyshev.Anchor30.Cut
