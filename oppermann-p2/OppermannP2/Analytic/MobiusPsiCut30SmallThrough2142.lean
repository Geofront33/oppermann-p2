import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough2010

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term2011

private def stepPoint : ℕ := point/2011
private def beginState : IntegerCarry := ⟨cutAt point cap/2011+1,0⟩

private def state256 : IntegerCarry := ⟨259,-383⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1169⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1397⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1228,-2695⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2983,-6287⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1458 : IntegerCarry := ⟨533935,82⟩

private theorem step1458 : IntegerCarry.advance stepPoint Base18.values 178 state1280 = state1458 := by
  decide +kernel

private theorem through1458 : IntegerCarry.advance stepPoint Base18.values 1458 beginState = state1458 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 178 beginState).trans
    (by rw [through1280,step1458])

theorem excluded2011 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2011 = state1458.value :=
  excluded_of_chunks (rounds:=1458) (by decide) through1458 (by decide)

end term2011

namespace term2017

private def stepPoint : ℕ := point/2017
private def beginState : IntegerCarry := ⟨cutAt point cap/2017+1,0⟩

private def state256 : IntegerCarry := ⟨259,-378⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1176⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1419⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1230,-2714⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3008,-6353⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1456 : IntegerCarry := ⟨532346,84⟩

private theorem step1456 : IntegerCarry.advance stepPoint Base18.values 176 state1280 = state1456 := by
  decide +kernel

private theorem through1456 : IntegerCarry.advance stepPoint Base18.values 1456 beginState = state1456 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 176 beginState).trans
    (by rw [through1280,step1456])

theorem excluded2017 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2017 = state1456.value :=
  excluded_of_chunks (rounds:=1456) (by decide) through1456 (by decide)

end term2017

namespace term2027

private def stepPoint : ℕ := point/2027
private def beginState : IntegerCarry := ⟨cutAt point cap/2027+1,0⟩

private def state256 : IntegerCarry := ⟨259,-321⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1131⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1410⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1235,-2676⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3062,-6530⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1452 : IntegerCarry := ⟨529720,132⟩

private theorem step1452 : IntegerCarry.advance stepPoint Base18.values 172 state1280 = state1452 := by
  decide +kernel

private theorem through1452 : IntegerCarry.advance stepPoint Base18.values 1452 beginState = state1452 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 172 beginState).trans
    (by rw [through1280,step1452])

theorem excluded2027 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2027 = state1452.value :=
  excluded_of_chunks (rounds:=1452) (by decide) through1452 (by decide)

end term2027

namespace term2029

private def stepPoint : ℕ := point/2029
private def beginState : IntegerCarry := ⟨cutAt point cap/2029+1,0⟩

private def state256 : IntegerCarry := ⟨259,-331⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1128⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1413⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1237,-2667⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3077,-6554⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1451 : IntegerCarry := ⟨529198,138⟩

private theorem step1451 : IntegerCarry.advance stepPoint Base18.values 171 state1280 = state1451 := by
  decide +kernel

private theorem through1451 : IntegerCarry.advance stepPoint Base18.values 1451 beginState = state1451 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 171 beginState).trans
    (by rw [through1280,step1451])

theorem excluded2029 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2029 = state1451.value :=
  excluded_of_chunks (rounds:=1451) (by decide) through1451 (by decide)

end term2029

namespace term2039

private def stepPoint : ℕ := point/2039
private def beginState : IntegerCarry := ⟨cutAt point cap/2039+1,0⟩

private def state256 : IntegerCarry := ⟨259,-298⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1125⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1444⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1240,-2652⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3116,-6605⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1448 : IntegerCarry := ⟨526603,144⟩

private theorem step1448 : IntegerCarry.advance stepPoint Base18.values 168 state1280 = state1448 := by
  decide +kernel

private theorem through1448 : IntegerCarry.advance stepPoint Base18.values 1448 beginState = state1448 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 168 beginState).trans
    (by rw [through1280,step1448])

theorem excluded2039 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2039 = state1448.value :=
  excluded_of_chunks (rounds:=1448) (by decide) through1448 (by decide)

end term2039

namespace term2048

private def stepPoint : ℕ := point/2048
private def beginState : IntegerCarry := ⟨cutAt point cap/2048+1,0⟩

private def state256 : IntegerCarry := ⟨258,-323⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1146⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1482⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1240,-2666⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3140,-6633⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1446 : IntegerCarry := ⟨524289,126⟩

private theorem step1446 : IntegerCarry.advance stepPoint Base18.values 166 state1280 = state1446 := by
  decide +kernel

private theorem through1446 : IntegerCarry.advance stepPoint Base18.values 1446 beginState = state1446 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 166 beginState).trans
    (by rw [through1280,step1446])

theorem excluded2048 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2048 = state1446.value :=
  excluded_of_chunks (rounds:=1446) (by decide) through1446 (by decide)

end term2048

namespace term2053

private def stepPoint : ℕ := point/2053
private def beginState : IntegerCarry := ⟨cutAt point cap/2053+1,0⟩

private def state256 : IntegerCarry := ⟨258,-293⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1113⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1471⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1243,-2627⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3170,-6604⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1444 : IntegerCarry := ⟨523012,156⟩

private theorem step1444 : IntegerCarry.advance stepPoint Base18.values 164 state1280 = state1444 := by
  decide +kernel

private theorem through1444 : IntegerCarry.advance stepPoint Base18.values 1444 beginState = state1444 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 164 beginState).trans
    (by rw [through1280,step1444])

theorem excluded2053 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2053 = state1444.value :=
  excluded_of_chunks (rounds:=1444) (by decide) through1444 (by decide)

end term2053

namespace term2063

private def stepPoint : ℕ := point/2063
private def beginState : IntegerCarry := ⟨cutAt point cap/2063+1,0⟩

private def state256 : IntegerCarry := ⟨258,-298⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1120⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1526⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1249,-2623⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3233,-6543⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1440 : IntegerCarry := ⟨520476,141⟩

private theorem step1440 : IntegerCarry.advance stepPoint Base18.values 160 state1280 = state1440 := by
  decide +kernel

private theorem through1440 : IntegerCarry.advance stepPoint Base18.values 1440 beginState = state1440 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 160 beginState).trans
    (by rw [through1280,step1440])

theorem excluded2063 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2063 = state1440.value :=
  excluded_of_chunks (rounds:=1440) (by decide) through1440 (by decide)

end term2063

namespace term2069

private def stepPoint : ℕ := point/2069
private def beginState : IntegerCarry := ⟨cutAt point cap/2069+1,0⟩

private def state256 : IntegerCarry := ⟨258,-306⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1132⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1555⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1251,-2620⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3264,-6544⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1438 : IntegerCarry := ⟨518967,121⟩

private theorem step1438 : IntegerCarry.advance stepPoint Base18.values 158 state1280 = state1438 := by
  decide +kernel

private theorem through1438 : IntegerCarry.advance stepPoint Base18.values 1438 beginState = state1438 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 158 beginState).trans
    (by rw [through1280,step1438])

theorem excluded2069 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2069 = state1438.value :=
  excluded_of_chunks (rounds:=1438) (by decide) through1438 (by decide)

end term2069

namespace term2081

private def stepPoint : ℕ := point/2081
private def beginState : IntegerCarry := ⟨cutAt point cap/2081+1,0⟩

private def state256 : IntegerCarry := ⟨258,-412⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1231⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1704⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1256,-2713⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3329,-6708⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1434 : IntegerCarry := ⟨515974,22⟩

private theorem step1434 : IntegerCarry.advance stepPoint Base18.values 154 state1280 = state1434 := by
  decide +kernel

private theorem through1434 : IntegerCarry.advance stepPoint Base18.values 1434 beginState = state1434 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 154 beginState).trans
    (by rw [through1280,step1434])

theorem excluded2081 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2081 = state1434.value :=
  excluded_of_chunks (rounds:=1434) (by decide) through1434 (by decide)

end term2081

namespace term2083

private def stepPoint : ℕ := point/2083
private def beginState : IntegerCarry := ⟨cutAt point cap/2083+1,0⟩

private def state256 : IntegerCarry := ⟨258,-407⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1246⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1727⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1258,-2738⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3348,-6765⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1433 : IntegerCarry := ⟨515479,4⟩

private theorem step1433 : IntegerCarry.advance stepPoint Base18.values 153 state1280 = state1433 := by
  decide +kernel

private theorem through1433 : IntegerCarry.advance stepPoint Base18.values 1433 beginState = state1433 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 153 beginState).trans
    (by rw [through1280,step1433])

theorem excluded2083 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2083 = state1433.value :=
  excluded_of_chunks (rounds:=1433) (by decide) through1433 (by decide)

end term2083

namespace term2087

private def stepPoint : ℕ := point/2087
private def beginState : IntegerCarry := ⟨cutAt point cap/2087+1,0⟩

private def state256 : IntegerCarry := ⟨258,-378⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1205⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1704⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1258,-2701⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3363,-6742⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1432 : IntegerCarry := ⟨514491,35⟩

private theorem step1432 : IntegerCarry.advance stepPoint Base18.values 152 state1280 = state1432 := by
  decide +kernel

private theorem through1432 : IntegerCarry.advance stepPoint Base18.values 1432 beginState = state1432 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 152 beginState).trans
    (by rw [through1280,step1432])

theorem excluded2087 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2087 = state1432.value :=
  excluded_of_chunks (rounds:=1432) (by decide) through1432 (by decide)

end term2087

namespace term2089

private def stepPoint : ℕ := point/2089
private def beginState : IntegerCarry := ⟨cutAt point cap/2089+1,0⟩

private def state256 : IntegerCarry := ⟨258,-373⟩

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

private def state768 : IntegerCarry := ⟨775,-1720⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1260,-2691⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3382,-6757⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1431 : IntegerCarry := ⟨513999,38⟩

private theorem step1431 : IntegerCarry.advance stepPoint Base18.values 151 state1280 = state1431 := by
  decide +kernel

private theorem through1431 : IntegerCarry.advance stepPoint Base18.values 1431 beginState = state1431 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 151 beginState).trans
    (by rw [through1280,step1431])

theorem excluded2089 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2089 = state1431.value :=
  excluded_of_chunks (rounds:=1431) (by decide) through1431 (by decide)

end term2089

namespace term2099

private def stepPoint : ℕ := point/2099
private def beginState : IntegerCarry := ⟨cutAt point cap/2099+1,0⟩

private def state256 : IntegerCarry := ⟨258,-412⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1231⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1785⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1264,-2724⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3434,-6782⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1428 : IntegerCarry := ⟨511550,3⟩

private theorem step1428 : IntegerCarry.advance stepPoint Base18.values 148 state1280 = state1428 := by
  decide +kernel

private theorem through1428 : IntegerCarry.advance stepPoint Base18.values 1428 beginState = state1428 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 148 beginState).trans
    (by rw [through1280,step1428])

theorem excluded2099 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2099 = state1428.value :=
  excluded_of_chunks (rounds:=1428) (by decide) through1428 (by decide)

end term2099

namespace term2111

private def stepPoint : ℕ := point/2111
private def beginState : IntegerCarry := ⟨cutAt point cap/2111+1,0⟩

private def state256 : IntegerCarry := ⟨258,-342⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1161⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨775,-1758⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1269,-2650⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3508,-6610⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1424 : IntegerCarry := ⟨508642,64⟩

private theorem step1424 : IntegerCarry.advance stepPoint Base18.values 144 state1280 = state1424 := by
  decide +kernel

private theorem through1424 : IntegerCarry.advance stepPoint Base18.values 1424 beginState = state1424 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 144 beginState).trans
    (by rw [through1280,step1424])

theorem excluded2111 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2111 = state1424.value :=
  excluded_of_chunks (rounds:=1424) (by decide) through1424 (by decide)

end term2111

namespace term2113

private def stepPoint : ℕ := point/2113
private def beginState : IntegerCarry := ⟨cutAt point cap/2113+1,0⟩

private def state256 : IntegerCarry := ⟨258,-338⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1152⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨775,-1757⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1271,-2644⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3529,-6632⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1423 : IntegerCarry := ⟨508160,61⟩

private theorem step1423 : IntegerCarry.advance stepPoint Base18.values 143 state1280 = state1423 := by
  decide +kernel

private theorem through1423 : IntegerCarry.advance stepPoint Base18.values 1423 beginState = state1423 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 143 beginState).trans
    (by rw [through1280,step1423])

theorem excluded2113 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2113 = state1423.value :=
  excluded_of_chunks (rounds:=1423) (by decide) through1423 (by decide)

end term2113

namespace term2129

private def stepPoint : ℕ := point/2129
private def beginState : IntegerCarry := ⟨cutAt point cap/2129+1,0⟩

private def state256 : IntegerCarry := ⟨258,-365⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1169⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨775,-1822⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1277,-2623⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3629,-6958⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1418 : IntegerCarry := ⟨504341,42⟩

private theorem step1418 : IntegerCarry.advance stepPoint Base18.values 138 state1280 = state1418 := by
  decide +kernel

private theorem through1418 : IntegerCarry.advance stepPoint Base18.values 1418 beginState = state1418 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 138 beginState).trans
    (by rw [through1280,step1418])

theorem excluded2129 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2129 = state1418.value :=
  excluded_of_chunks (rounds:=1418) (by decide) through1418 (by decide)

end term2129

namespace term2131

private def stepPoint : ℕ := point/2131
private def beginState : IntegerCarry := ⟨cutAt point cap/2131+1,0⟩

private def state256 : IntegerCarry := ⟨258,-361⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1174⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨776,-1843⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1279,-2630⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3652,-7045⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1417 : IntegerCarry := ⟨503868,25⟩

private theorem step1417 : IntegerCarry.advance stepPoint Base18.values 137 state1280 = state1417 := by
  decide +kernel

private theorem through1417 : IntegerCarry.advance stepPoint Base18.values 1417 beginState = state1417 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 137 beginState).trans
    (by rw [through1280,step1417])

theorem excluded2131 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2131 = state1417.value :=
  excluded_of_chunks (rounds:=1417) (by decide) through1417 (by decide)

end term2131

namespace term2137

private def stepPoint : ℕ := point/2137
private def beginState : IntegerCarry := ⟨cutAt point cap/2137+1,0⟩

private def state256 : IntegerCarry := ⟨258,-341⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1148⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨776,-1842⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1282,-2619⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3695,-7097⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1415 : IntegerCarry := ⟨502453,35⟩

private theorem step1415 : IntegerCarry.advance stepPoint Base18.values 135 state1280 = state1415 := by
  decide +kernel

private theorem through1415 : IntegerCarry.advance stepPoint Base18.values 1415 beginState = state1415 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 135 beginState).trans
    (by rw [through1280,step1415])

theorem excluded2137 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2137 = state1415.value :=
  excluded_of_chunks (rounds:=1415) (by decide) through1415 (by decide)

end term2137

namespace term2141

private def stepPoint : ℕ := point/2141
private def beginState : IntegerCarry := ⟨cutAt point cap/2141+1,0⟩

private def state256 : IntegerCarry := ⟨258,-317⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1121⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨776,-1815⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1283,-2583⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3715,-7074⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1414 : IntegerCarry := ⟨501515,70⟩

private theorem step1414 : IntegerCarry.advance stepPoint Base18.values 134 state1280 = state1414 := by
  decide +kernel

private theorem through1414 : IntegerCarry.advance stepPoint Base18.values 1414 beginState = state1414 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 134 beginState).trans
    (by rw [through1280,step1414])

theorem excluded2141 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2141 = state1414.value :=
  excluded_of_chunks (rounds:=1414) (by decide) through1414 (by decide)

end term2141

private def cacheWords : ℕ → ℤ
  | 2011 => 82
  | 2017 => 84
  | 2027 => 132
  | 2029 => 138
  | 2039 => 144
  | 2048 => 126
  | 2053 => 156
  | 2063 => 141
  | 2069 => 121
  | 2081 => 22
  | 2083 => 4
  | 2087 => 35
  | 2089 => 38
  | 2099 => 3
  | 2111 => 64
  | 2113 => 61
  | 2129 => 42
  | 2131 => 25
  | 2137 => 35
  | 2141 => 70
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 2011≤k) (hi : k≤2142) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term2011.excluded2011
  · exact ((by decide +kernel : ¬IsPrimePow 2012) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2013) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2014) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2015) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2016) power).elim
  · exact term2017.excluded2017
  · exact ((by decide +kernel : ¬IsPrimePow 2018) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2019) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2020) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2021) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2022) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2023) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2024) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2025) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2026) power).elim
  · exact term2027.excluded2027
  · exact ((by decide +kernel : ¬IsPrimePow 2028) power).elim
  · exact term2029.excluded2029
  · exact ((by decide +kernel : ¬IsPrimePow 2030) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2031) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2032) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2033) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2034) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2035) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2036) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2037) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2038) power).elim
  · exact term2039.excluded2039
  · exact ((by decide +kernel : ¬IsPrimePow 2040) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2041) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2042) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2043) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2044) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2045) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2046) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2047) power).elim
  · exact term2048.excluded2048
  · exact ((by decide +kernel : ¬IsPrimePow 2049) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2050) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2051) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2052) power).elim
  · exact term2053.excluded2053
  · exact ((by decide +kernel : ¬IsPrimePow 2054) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2055) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2056) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2057) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2058) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2059) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2060) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2061) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2062) power).elim
  · exact term2063.excluded2063
  · exact ((by decide +kernel : ¬IsPrimePow 2064) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2065) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2066) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2067) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2068) power).elim
  · exact term2069.excluded2069
  · exact ((by decide +kernel : ¬IsPrimePow 2070) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2071) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2072) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2073) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2074) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2075) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2076) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2077) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2078) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2079) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2080) power).elim
  · exact term2081.excluded2081
  · exact ((by decide +kernel : ¬IsPrimePow 2082) power).elim
  · exact term2083.excluded2083
  · exact ((by decide +kernel : ¬IsPrimePow 2084) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2085) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2086) power).elim
  · exact term2087.excluded2087
  · exact ((by decide +kernel : ¬IsPrimePow 2088) power).elim
  · exact term2089.excluded2089
  · exact ((by decide +kernel : ¬IsPrimePow 2090) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2091) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2092) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2093) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2094) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2095) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2096) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2097) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2098) power).elim
  · exact term2099.excluded2099
  · exact ((by decide +kernel : ¬IsPrimePow 2100) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2101) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2102) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2103) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2104) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2105) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2106) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2107) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2108) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2109) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2110) power).elim
  · exact term2111.excluded2111
  · exact ((by decide +kernel : ¬IsPrimePow 2112) power).elim
  · exact term2113.excluded2113
  · exact ((by decide +kernel : ¬IsPrimePow 2114) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2115) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2116) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2117) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2118) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2119) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2120) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2121) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2122) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2123) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2124) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2125) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2126) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2127) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2128) power).elim
  · exact term2129.excluded2129
  · exact ((by decide +kernel : ¬IsPrimePow 2130) power).elim
  · exact term2131.excluded2131
  · exact ((by decide +kernel : ¬IsPrimePow 2132) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2133) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2134) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2135) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2136) power).elim
  · exact term2137.excluded2137
  · exact ((by decide +kernel : ¬IsPrimePow 2138) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2139) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2140) power).elim
  · exact term2141.excluded2141
  · exact ((by decide +kernel : ¬IsPrimePow 2142) power).elim

private def cachedStep := cutSmallCached point cap 2011 2142 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=2011) (last:=2142)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small2142 : PsiCarry := cutState% cachedStep, 132, small2010

private theorem checked : walk cachedStep 132 small2010 = small2142 := by
  decide +kernel

theorem smallCorrect2142 : SmallCorrect point cap small2142 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 132 smallCorrect2010
  rwa [checked] at exactState

#print axioms smallCorrect2142

end OppermannP2.MobiusChebyshev.Anchor30.Cut
