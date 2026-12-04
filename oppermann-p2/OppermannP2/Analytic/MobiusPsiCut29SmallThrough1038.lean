import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough918

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term919

private def stepPoint : ℕ := point/919
private def beginState : IntegerCarry := ⟨cutAt point cap/919+1,0⟩

private def state256 : IntegerCarry := ⟨259,-600⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-932⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1356⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1164,-2003⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2375,-5075⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1525 : IntegerCarry := ⟨584191,8⟩

private theorem step1525 : IntegerCarry.advance stepPoint Base18.values 245 state1280 = state1525 := by
  decide +kernel

private theorem through1525 : IntegerCarry.advance stepPoint Base18.values 1525 beginState = state1525 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 245 beginState).trans
    (by rw [through1280,step1525])

theorem excluded919 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 919 = state1525.value :=
  excluded_of_chunks (rounds:=1525) (by decide) through1525 (by decide)

end term919

namespace term929

private def stepPoint : ℕ := point/929
private def beginState : IntegerCarry := ⟨cutAt point cap/929+1,0⟩

private def state256 : IntegerCarry := ⟨259,-625⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1044⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1414⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1170,-2121⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2429,-5187⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1517 : IntegerCarry := ⟨577902,-43⟩

private theorem step1517 : IntegerCarry.advance stepPoint Base18.values 237 state1280 = state1517 := by
  decide +kernel

private theorem through1517 : IntegerCarry.advance stepPoint Base18.values 1517 beginState = state1517 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 237 beginState).trans
    (by rw [through1280,step1517])

theorem excluded929 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 929 = state1517.value :=
  excluded_of_chunks (rounds:=1517) (by decide) through1517 (by decide)

end term929

namespace term937

private def stepPoint : ℕ := point/937
private def beginState : IntegerCarry := ⟨cutAt point cap/937+1,0⟩

private def state256 : IntegerCarry := ⟨259,-592⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1068⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1407⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1177,-2167⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2481,-5141⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1510 : IntegerCarry := ⟨572968,-30⟩

private theorem step1510 : IntegerCarry.advance stepPoint Base18.values 230 state1280 = state1510 := by
  decide +kernel

private theorem through1510 : IntegerCarry.advance stepPoint Base18.values 1510 beginState = state1510 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 230 beginState).trans
    (by rw [through1280,step1510])

theorem excluded937 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 937 = state1510.value :=
  excluded_of_chunks (rounds:=1510) (by decide) through1510 (by decide)

end term937

namespace term941

private def stepPoint : ℕ := point/941
private def beginState : IntegerCarry := ⟨cutAt point cap/941+1,0⟩

private def state256 : IntegerCarry := ⟨259,-631⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1158⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1478⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1179,-2254⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2503,-5109⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1507 : IntegerCarry := ⟨570533,-87⟩

private theorem step1507 : IntegerCarry.advance stepPoint Base18.values 227 state1280 = state1507 := by
  decide +kernel

private theorem through1507 : IntegerCarry.advance stepPoint Base18.values 1507 beginState = state1507 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 227 beginState).trans
    (by rw [through1280,step1507])

theorem excluded941 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 941 = state1507.value :=
  excluded_of_chunks (rounds:=1507) (by decide) through1507 (by decide)

end term941

namespace term947

private def stepPoint : ℕ := point/947
private def beginState : IntegerCarry := ⟨cutAt point cap/947+1,0⟩

private def state256 : IntegerCarry := ⟨259,-638⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1215⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1502⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1184,-2330⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2543,-4929⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1502 : IntegerCarry := ⟨566918,-116⟩

private theorem step1502 : IntegerCarry.advance stepPoint Base18.values 222 state1280 = state1502 := by
  decide +kernel

private theorem through1502 : IntegerCarry.advance stepPoint Base18.values 1502 beginState = state1502 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 222 beginState).trans
    (by rw [through1280,step1502])

theorem excluded947 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 947 = state1502.value :=
  excluded_of_chunks (rounds:=1502) (by decide) through1502 (by decide)

end term947

namespace term953

private def stepPoint : ℕ := point/953
private def beginState : IntegerCarry := ⟨cutAt point cap/953+1,0⟩

private def state256 : IntegerCarry := ⟨259,-598⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1199⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1453⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1186,-2320⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2573,-4659⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1498 : IntegerCarry := ⟨563349,-70⟩

private theorem step1498 : IntegerCarry.advance stepPoint Base18.values 218 state1280 = state1498 := by
  decide +kernel

private theorem through1498 : IntegerCarry.advance stepPoint Base18.values 1498 beginState = state1498 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 218 beginState).trans
    (by rw [through1280,step1498])

theorem excluded953 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 953 = state1498.value :=
  excluded_of_chunks (rounds:=1498) (by decide) through1498 (by decide)

end term953

namespace term961

private def stepPoint : ℕ := point/961
private def beginState : IntegerCarry := ⟨cutAt point cap/961+1,0⟩

private def state256 : IntegerCarry := ⟨259,-572⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1217⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1439⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1194,-2392⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2636,-4560⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1491 : IntegerCarry := ⟨558659,-55⟩

private theorem step1491 : IntegerCarry.advance stepPoint Base18.values 211 state1280 = state1491 := by
  decide +kernel

private theorem through1491 : IntegerCarry.advance stepPoint Base18.values 1491 beginState = state1491 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 211 beginState).trans
    (by rw [through1280,step1491])

theorem excluded961 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 961 = state1491.value :=
  excluded_of_chunks (rounds:=1491) (by decide) through1491 (by decide)

end term961

namespace term967

private def stepPoint : ℕ := point/967
private def beginState : IntegerCarry := ⟨cutAt point cap/967+1,0⟩

private def state256 : IntegerCarry := ⟨259,-525⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1177⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1389⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1197,-2399⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2670,-4578⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1487 : IntegerCarry := ⟨555193,-6⟩

private theorem step1487 : IntegerCarry.advance stepPoint Base18.values 207 state1280 = state1487 := by
  decide +kernel

private theorem through1487 : IntegerCarry.advance stepPoint Base18.values 1487 beginState = state1487 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 207 beginState).trans
    (by rw [through1280,step1487])

theorem excluded967 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 967 = state1487.value :=
  excluded_of_chunks (rounds:=1487) (by decide) through1487 (by decide)

end term967

namespace term971

private def stepPoint : ℕ := point/971
private def beginState : IntegerCarry := ⟨cutAt point cap/971+1,0⟩

private def state256 : IntegerCarry := ⟨259,-507⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1187⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1391⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1200,-2435⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2698,-4697⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1484 : IntegerCarry := ⟨552906,-4⟩

private theorem step1484 : IntegerCarry.advance stepPoint Base18.values 204 state1280 = state1484 := by
  decide +kernel

private theorem through1484 : IntegerCarry.advance stepPoint Base18.values 1484 beginState = state1484 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 204 beginState).trans
    (by rw [through1280,step1484])

theorem excluded971 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 971 = state1484.value :=
  excluded_of_chunks (rounds:=1484) (by decide) through1484 (by decide)

end term971

namespace term977

private def stepPoint : ℕ := point/977
private def beginState : IntegerCarry := ⟨cutAt point cap/977+1,0⟩

private def state256 : IntegerCarry := ⟨259,-509⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1199⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1395⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1206,-2481⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2748,-5070⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1479 : IntegerCarry := ⟨549510,1⟩

private theorem step1479 : IntegerCarry.advance stepPoint Base18.values 199 state1280 = state1479 := by
  decide +kernel

private theorem through1479 : IntegerCarry.advance stepPoint Base18.values 1479 beginState = state1479 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 199 beginState).trans
    (by rw [through1280,step1479])

theorem excluded977 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 977 = state1479.value :=
  excluded_of_chunks (rounds:=1479) (by decide) through1479 (by decide)

end term977

namespace term983

private def stepPoint : ℕ := point/983
private def beginState : IntegerCarry := ⟨cutAt point cap/983+1,0⟩

private def state256 : IntegerCarry := ⟨259,-471⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1178⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1370⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1209,-2484⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2787,-5396⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1475 : IntegerCarry := ⟨546156,39⟩

private theorem step1475 : IntegerCarry.advance stepPoint Base18.values 195 state1280 = state1475 := by
  decide +kernel

private theorem through1475 : IntegerCarry.advance stepPoint Base18.values 1475 beginState = state1475 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 195 beginState).trans
    (by rw [through1280,step1475])

theorem excluded983 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 983 = state1475.value :=
  excluded_of_chunks (rounds:=1475) (by decide) through1475 (by decide)

end term983

namespace term991

private def stepPoint : ℕ := point/991
private def beginState : IntegerCarry := ⟨cutAt point cap/991+1,0⟩

private def state256 : IntegerCarry := ⟨259,-387⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1116⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1313⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1215,-2493⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2852,-5728⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1469 : IntegerCarry := ⟨541747,111⟩

private theorem step1469 : IntegerCarry.advance stepPoint Base18.values 189 state1280 = state1469 := by
  decide +kernel

private theorem through1469 : IntegerCarry.advance stepPoint Base18.values 1469 beginState = state1469 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 189 beginState).trans
    (by rw [through1280,step1469])

theorem excluded991 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 991 = state1469.value :=
  excluded_of_chunks (rounds:=1469) (by decide) through1469 (by decide)

end term991

namespace term997

private def stepPoint : ℕ := point/997
private def beginState : IntegerCarry := ⟨cutAt point cap/997+1,0⟩

private def state256 : IntegerCarry := ⟨259,-362⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1118⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1327⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1222,-2593⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2911,-5932⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1464 : IntegerCarry := ⟨538487,117⟩

private theorem step1464 : IntegerCarry.advance stepPoint Base18.values 184 state1280 = state1464 := by
  decide +kernel

private theorem through1464 : IntegerCarry.advance stepPoint Base18.values 1464 beginState = state1464 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 184 beginState).trans
    (by rw [through1280,step1464])

theorem excluded997 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 997 = state1464.value :=
  excluded_of_chunks (rounds:=1464) (by decide) through1464 (by decide)

end term997

namespace term1009

private def stepPoint : ℕ := point/1009
private def beginState : IntegerCarry := ⟨cutAt point cap/1009+1,0⟩

private def state256 : IntegerCarry := ⟨259,-382⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1179⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1435⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1232,-2731⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3024,-6423⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1455 : IntegerCarry := ⟨532083,77⟩

private theorem step1455 : IntegerCarry.advance stepPoint Base18.values 175 state1280 = state1455 := by
  decide +kernel

private theorem through1455 : IntegerCarry.advance stepPoint Base18.values 1455 beginState = state1455 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 175 beginState).trans
    (by rw [through1280,step1455])

theorem excluded1009 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1009 = state1455.value :=
  excluded_of_chunks (rounds:=1455) (by decide) through1455 (by decide)

end term1009

namespace term1013

private def stepPoint : ℕ := point/1013
private def beginState : IntegerCarry := ⟨cutAt point cap/1013+1,0⟩

private def state256 : IntegerCarry := ⟨259,-329⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1147⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1417⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1236,-2686⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3064,-6538⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1452 : IntegerCarry := ⟨529982,126⟩

private theorem step1452 : IntegerCarry.advance stepPoint Base18.values 172 state1280 = state1452 := by
  decide +kernel

private theorem through1452 : IntegerCarry.advance stepPoint Base18.values 1452 beginState = state1452 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 172 beginState).trans
    (by rw [through1280,step1452])

theorem excluded1013 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1013 = state1452.value :=
  excluded_of_chunks (rounds:=1452) (by decide) through1452 (by decide)

end term1013

namespace term1019

private def stepPoint : ℕ := point/1019
private def beginState : IntegerCarry := ⟨cutAt point cap/1019+1,0⟩

private def state256 : IntegerCarry := ⟨259,-271⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1107⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1420⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1240,-2630⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3118,-6585⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1448 : IntegerCarry := ⟨526861,168⟩

private theorem step1448 : IntegerCarry.advance stepPoint Base18.values 168 state1280 = state1448 := by
  decide +kernel

private theorem through1448 : IntegerCarry.advance stepPoint Base18.values 1448 beginState = state1448 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 168 beginState).trans
    (by rw [through1280,step1448])

theorem excluded1019 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1019 = state1448.value :=
  excluded_of_chunks (rounds:=1448) (by decide) through1448 (by decide)

end term1019

namespace term1021

private def stepPoint : ℕ := point/1021
private def beginState : IntegerCarry := ⟨cutAt point cap/1021+1,0⟩

private def state256 : IntegerCarry := ⟨259,-310⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1133⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1461⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1241,-2652⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3130,-6614⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1447 : IntegerCarry := ⟨525829,144⟩

private theorem step1447 : IntegerCarry.advance stepPoint Base18.values 167 state1280 = state1447 := by
  decide +kernel

private theorem through1447 : IntegerCarry.advance stepPoint Base18.values 1447 beginState = state1447 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 167 beginState).trans
    (by rw [through1280,step1447])

theorem excluded1021 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1021 = state1447.value :=
  excluded_of_chunks (rounds:=1447) (by decide) through1447 (by decide)

end term1021

namespace term1024

private def stepPoint : ℕ := point/1024
private def beginState : IntegerCarry := ⟨cutAt point cap/1024+1,0⟩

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

theorem excluded1024 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1024 = state1446.value :=
  excluded_of_chunks (rounds:=1446) (by decide) through1446 (by decide)

end term1024

namespace term1031

private def stepPoint : ℕ := point/1031
private def beginState : IntegerCarry := ⟨cutAt point cap/1031+1,0⟩

private def state256 : IntegerCarry := ⟨258,-290⟩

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

private def state768 : IntegerCarry := ⟨773,-1514⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1246,-2631⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3215,-6571⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1441 : IntegerCarry := ⟨520729,140⟩

private theorem step1441 : IntegerCarry.advance stepPoint Base18.values 161 state1280 = state1441 := by
  decide +kernel

private theorem through1441 : IntegerCarry.advance stepPoint Base18.values 1441 beginState = state1441 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 161 beginState).trans
    (by rw [through1280,step1441])

theorem excluded1031 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1031 = state1441.value :=
  excluded_of_chunks (rounds:=1441) (by decide) through1441 (by decide)

end term1031

namespace term1033

private def stepPoint : ℕ := point/1033
private def beginState : IntegerCarry := ⟨cutAt point cap/1033+1,0⟩

private def state256 : IntegerCarry := ⟨258,-288⟩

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

private def state768 : IntegerCarry := ⟨774,-1530⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1250,-2606⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3249,-6531⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1439 : IntegerCarry := ⟨519721,146⟩

private theorem step1439 : IntegerCarry.advance stepPoint Base18.values 159 state1280 = state1439 := by
  decide +kernel

private theorem through1439 : IntegerCarry.advance stepPoint Base18.values 1439 beginState = state1439 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 159 beginState).trans
    (by rw [through1280,step1439])

theorem excluded1033 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1033 = state1439.value :=
  excluded_of_chunks (rounds:=1439) (by decide) through1439 (by decide)

end term1033

private def cacheWords : ℕ → ℤ
  | 919 => 8
  | 929 => -43
  | 937 => -30
  | 941 => -87
  | 947 => -116
  | 953 => -70
  | 961 => -55
  | 967 => -6
  | 971 => -4
  | 977 => 1
  | 983 => 39
  | 991 => 111
  | 997 => 117
  | 1009 => 77
  | 1013 => 126
  | 1019 => 168
  | 1021 => 144
  | 1024 => 126
  | 1031 => 140
  | 1033 => 146
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 919≤k) (hi : k≤1038) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term919.excluded919
  · exact ((by decide +kernel : ¬IsPrimePow 920) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 921) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 922) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 923) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 924) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 925) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 926) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 927) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 928) power).elim
  · exact term929.excluded929
  · exact ((by decide +kernel : ¬IsPrimePow 930) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 931) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 932) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 933) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 934) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 935) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 936) power).elim
  · exact term937.excluded937
  · exact ((by decide +kernel : ¬IsPrimePow 938) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 939) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 940) power).elim
  · exact term941.excluded941
  · exact ((by decide +kernel : ¬IsPrimePow 942) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 943) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 944) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 945) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 946) power).elim
  · exact term947.excluded947
  · exact ((by decide +kernel : ¬IsPrimePow 948) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 949) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 950) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 951) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 952) power).elim
  · exact term953.excluded953
  · exact ((by decide +kernel : ¬IsPrimePow 954) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 955) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 956) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 957) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 958) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 959) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 960) power).elim
  · exact term961.excluded961
  · exact ((by decide +kernel : ¬IsPrimePow 962) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 963) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 964) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 965) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 966) power).elim
  · exact term967.excluded967
  · exact ((by decide +kernel : ¬IsPrimePow 968) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 969) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 970) power).elim
  · exact term971.excluded971
  · exact ((by decide +kernel : ¬IsPrimePow 972) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 973) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 974) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 975) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 976) power).elim
  · exact term977.excluded977
  · exact ((by decide +kernel : ¬IsPrimePow 978) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 979) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 980) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 981) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 982) power).elim
  · exact term983.excluded983
  · exact ((by decide +kernel : ¬IsPrimePow 984) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 985) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 986) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 987) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 988) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 989) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 990) power).elim
  · exact term991.excluded991
  · exact ((by decide +kernel : ¬IsPrimePow 992) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 993) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 994) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 995) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 996) power).elim
  · exact term997.excluded997
  · exact ((by decide +kernel : ¬IsPrimePow 998) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 999) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1000) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1001) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1002) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1003) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1004) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1005) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1006) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1007) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1008) power).elim
  · exact term1009.excluded1009
  · exact ((by decide +kernel : ¬IsPrimePow 1010) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1011) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1012) power).elim
  · exact term1013.excluded1013
  · exact ((by decide +kernel : ¬IsPrimePow 1014) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1015) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1016) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1017) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1018) power).elim
  · exact term1019.excluded1019
  · exact ((by decide +kernel : ¬IsPrimePow 1020) power).elim
  · exact term1021.excluded1021
  · exact ((by decide +kernel : ¬IsPrimePow 1022) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1023) power).elim
  · exact term1024.excluded1024
  · exact ((by decide +kernel : ¬IsPrimePow 1025) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1026) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1027) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1028) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1029) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1030) power).elim
  · exact term1031.excluded1031
  · exact ((by decide +kernel : ¬IsPrimePow 1032) power).elim
  · exact term1033.excluded1033
  · exact ((by decide +kernel : ¬IsPrimePow 1034) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1035) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1036) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1037) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1038) power).elim

private def cachedStep := cutSmallCached point cap 919 1038 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=919) (last:=1038)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1038 : PsiCarry := cutState% cachedStep, 120, small918

private theorem checked : walk cachedStep 120 small918 = small1038 := by
  decide +kernel

theorem smallCorrect1038 : SmallCorrect point cap small1038 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 120 smallCorrect918
  rwa [checked] at exactState

#print axioms smallCorrect1038

end OppermannP2.MobiusChebyshev.Anchor29.Cut
