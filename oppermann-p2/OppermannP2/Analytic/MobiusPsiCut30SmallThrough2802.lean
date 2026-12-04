import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough2662

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term2663

private def stepPoint : ℕ := point/2663
private def beginState : IntegerCarry := ⟨cutAt point cap/2663+1,0⟩

private def state256 : IntegerCarry := ⟨258,-701⟩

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

private def state768 : IntegerCarry := ⟨807,-1442⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1653,-3569⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1267 : IntegerCarry := ⟨403208,-35⟩

private theorem step1267 : IntegerCarry.advance stepPoint Base18.values 243 state1024 = state1267 := by
  decide +kernel

private theorem through1267 : IntegerCarry.advance stepPoint Base18.values 1267 beginState = state1267 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 243 beginState).trans
    (by rw [through1024,step1267])

theorem excluded2663 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2663 = state1267.value :=
  excluded_of_chunks (rounds:=1267) (by decide) through1267 (by decide)

end term2663

namespace term2671

private def stepPoint : ℕ := point/2671
private def beginState : IntegerCarry := ⟨cutAt point cap/2671+1,0⟩

private def state256 : IntegerCarry := ⟨258,-689⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-912⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨806,-1424⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1655,-3554⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1266 : IntegerCarry := ⟨402000,-17⟩

private theorem step1266 : IntegerCarry.advance stepPoint Base18.values 242 state1024 = state1266 := by
  decide +kernel

private theorem through1266 : IntegerCarry.advance stepPoint Base18.values 1266 beginState = state1266 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 242 beginState).trans
    (by rw [through1024,step1266])

theorem excluded2671 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2671 = state1266.value :=
  excluded_of_chunks (rounds:=1266) (by decide) through1266 (by decide)

end term2671

namespace term2677

private def stepPoint : ℕ := point/2677
private def beginState : IntegerCarry := ⟨cutAt point cap/2677+1,0⟩

private def state256 : IntegerCarry := ⟨258,-710⟩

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

private def state768 : IntegerCarry := ⟨808,-1449⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1665,-3585⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1264 : IntegerCarry := ⟨401099,-30⟩

private theorem step1264 : IntegerCarry.advance stepPoint Base18.values 240 state1024 = state1264 := by
  decide +kernel

private theorem through1264 : IntegerCarry.advance stepPoint Base18.values 1264 beginState = state1264 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 240 beginState).trans
    (by rw [through1024,step1264])

theorem excluded2677 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2677 = state1264.value :=
  excluded_of_chunks (rounds:=1264) (by decide) through1264 (by decide)

end term2677

namespace term2683

private def stepPoint : ℕ := point/2683
private def beginState : IntegerCarry := ⟨cutAt point cap/2683+1,0⟩

private def state256 : IntegerCarry := ⟨258,-682⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-914⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨807,-1436⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1668,-3567⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1263 : IntegerCarry := ⟨400202,-13⟩

private theorem step1263 : IntegerCarry.advance stepPoint Base18.values 239 state1024 = state1263 := by
  decide +kernel

private theorem through1263 : IntegerCarry.advance stepPoint Base18.values 1263 beginState = state1263 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 239 beginState).trans
    (by rw [through1024,step1263])

theorem excluded2683 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2683 = state1263.value :=
  excluded_of_chunks (rounds:=1263) (by decide) through1263 (by decide)

end term2683

namespace term2687

private def stepPoint : ℕ := point/2687
private def beginState : IntegerCarry := ⟨cutAt point cap/2687+1,0⟩

private def state256 : IntegerCarry := ⟨258,-696⟩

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

private def state768 : IntegerCarry := ⟨808,-1452⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1672,-3586⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1262 : IntegerCarry := ⟨399607,-24⟩

private theorem step1262 : IntegerCarry.advance stepPoint Base18.values 238 state1024 = state1262 := by
  decide +kernel

private theorem through1262 : IntegerCarry.advance stepPoint Base18.values 1262 beginState = state1262 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 238 beginState).trans
    (by rw [through1024,step1262])

theorem excluded2687 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2687 = state1262.value :=
  excluded_of_chunks (rounds:=1262) (by decide) through1262 (by decide)

end term2687

namespace term2689

private def stepPoint : ℕ := point/2689
private def beginState : IntegerCarry := ⟨cutAt point cap/2689+1,0⟩

private def state256 : IntegerCarry := ⟨258,-689⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-914⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨809,-1459⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1678,-3572⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1261 : IntegerCarry := ⟨399309,-14⟩

private theorem step1261 : IntegerCarry.advance stepPoint Base18.values 237 state1024 = state1261 := by
  decide +kernel

private theorem through1261 : IntegerCarry.advance stepPoint Base18.values 1261 beginState = state1261 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 237 beginState).trans
    (by rw [through1024,step1261])

theorem excluded2689 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2689 = state1261.value :=
  excluded_of_chunks (rounds:=1261) (by decide) through1261 (by decide)

end term2689

namespace term2693

private def stepPoint : ℕ := point/2693
private def beginState : IntegerCarry := ⟨cutAt point cap/2693+1,0⟩

private def state256 : IntegerCarry := ⟨258,-688⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-905⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨809,-1450⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1683,-3553⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1260 : IntegerCarry := ⟨398716,-11⟩

private theorem step1260 : IntegerCarry.advance stepPoint Base18.values 236 state1024 = state1260 := by
  decide +kernel

private theorem through1260 : IntegerCarry.advance stepPoint Base18.values 1260 beginState = state1260 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 236 beginState).trans
    (by rw [through1024,step1260])

theorem excluded2693 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2693 = state1260.value :=
  excluded_of_chunks (rounds:=1260) (by decide) through1260 (by decide)

end term2693

namespace term2699

private def stepPoint : ℕ := point/2699
private def beginState : IntegerCarry := ⟨cutAt point cap/2699+1,0⟩

private def state256 : IntegerCarry := ⟨258,-675⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-904⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨809,-1457⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1686,-3541⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1259 : IntegerCarry := ⟨397830,-6⟩

private theorem step1259 : IntegerCarry.advance stepPoint Base18.values 235 state1024 = state1259 := by
  decide +kernel

private theorem through1259 : IntegerCarry.advance stepPoint Base18.values 1259 beginState = state1259 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 235 beginState).trans
    (by rw [through1024,step1259])

theorem excluded2699 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2699 = state1259.value :=
  excluded_of_chunks (rounds:=1259) (by decide) through1259 (by decide)

end term2699

namespace term2707

private def stepPoint : ℕ := point/2707
private def beginState : IntegerCarry := ⟨cutAt point cap/2707+1,0⟩

private def state256 : IntegerCarry := ⟨258,-652⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-878⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨810,-1435⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1696,-3507⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1257 : IntegerCarry := ⟨396654,23⟩

private theorem step1257 : IntegerCarry.advance stepPoint Base18.values 233 state1024 = state1257 := by
  decide +kernel

private theorem through1257 : IntegerCarry.advance stepPoint Base18.values 1257 beginState = state1257 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 233 beginState).trans
    (by rw [through1024,step1257])

theorem excluded2707 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2707 = state1257.value :=
  excluded_of_chunks (rounds:=1257) (by decide) through1257 (by decide)

end term2707

namespace term2711

private def stepPoint : ℕ := point/2711
private def beginState : IntegerCarry := ⟨cutAt point cap/2711+1,0⟩

private def state256 : IntegerCarry := ⟨258,-637⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-869⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨810,-1436⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1700,-3511⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1256 : IntegerCarry := ⟨396069,22⟩

private theorem step1256 : IntegerCarry.advance stepPoint Base18.values 232 state1024 = state1256 := by
  decide +kernel

private theorem through1256 : IntegerCarry.advance stepPoint Base18.values 1256 beginState = state1256 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 232 beginState).trans
    (by rw [through1024,step1256])

theorem excluded2711 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2711 = state1256.value :=
  excluded_of_chunks (rounds:=1256) (by decide) through1256 (by decide)

end term2711

namespace term2713

private def stepPoint : ℕ := point/2713
private def beginState : IntegerCarry := ⟨cutAt point cap/2713+1,0⟩

private def state256 : IntegerCarry := ⟨258,-637⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-863⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨810,-1430⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1699,-3497⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1256 : IntegerCarry := ⟨395777,35⟩

private theorem step1256 : IntegerCarry.advance stepPoint Base18.values 232 state1024 = state1256 := by
  decide +kernel

private theorem through1256 : IntegerCarry.advance stepPoint Base18.values 1256 beginState = state1256 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 232 beginState).trans
    (by rw [through1024,step1256])

theorem excluded2713 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2713 = state1256.value :=
  excluded_of_chunks (rounds:=1256) (by decide) through1256 (by decide)

end term2713

namespace term2719

private def stepPoint : ℕ := point/2719
private def beginState : IntegerCarry := ⟨cutAt point cap/2719+1,0⟩

private def state256 : IntegerCarry := ⟨258,-628⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-856⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨811,-1435⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1710,-3485⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1254 : IntegerCarry := ⟨394904,35⟩

private theorem step1254 : IntegerCarry.advance stepPoint Base18.values 230 state1024 = state1254 := by
  decide +kernel

private theorem through1254 : IntegerCarry.advance stepPoint Base18.values 1254 beginState = state1254 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 230 beginState).trans
    (by rw [through1024,step1254])

theorem excluded2719 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2719 = state1254.value :=
  excluded_of_chunks (rounds:=1254) (by decide) through1254 (by decide)

end term2719

namespace term2729

private def stepPoint : ℕ := point/2729
private def beginState : IntegerCarry := ⟨cutAt point cap/2729+1,0⟩

private def state256 : IntegerCarry := ⟨258,-658⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-893⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨812,-1479⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1719,-3484⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1252 : IntegerCarry := ⟨393457,2⟩

private theorem step1252 : IntegerCarry.advance stepPoint Base18.values 228 state1024 = state1252 := by
  decide +kernel

private theorem through1252 : IntegerCarry.advance stepPoint Base18.values 1252 beginState = state1252 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 228 beginState).trans
    (by rw [through1024,step1252])

theorem excluded2729 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2729 = state1252.value :=
  excluded_of_chunks (rounds:=1252) (by decide) through1252 (by decide)

end term2729

namespace term2731

private def stepPoint : ℕ := point/2731
private def beginState : IntegerCarry := ⟨cutAt point cap/2731+1,0⟩

private def state256 : IntegerCarry := ⟨258,-655⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-891⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨811,-1470⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1717,-3478⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1252 : IntegerCarry := ⟨393169,6⟩

private theorem step1252 : IntegerCarry.advance stepPoint Base18.values 228 state1024 = state1252 := by
  decide +kernel

private theorem through1252 : IntegerCarry.advance stepPoint Base18.values 1252 beginState = state1252 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 228 beginState).trans
    (by rw [through1024,step1252])

theorem excluded2731 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2731 = state1252.value :=
  excluded_of_chunks (rounds:=1252) (by decide) through1252 (by decide)

end term2731

namespace term2741

private def stepPoint : ℕ := point/2741
private def beginState : IntegerCarry := ⟨cutAt point cap/2741+1,0⟩

private def state256 : IntegerCarry := ⟨258,-705⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-951⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨813,-1547⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1734,-3442⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1249 : IntegerCarry := ⟨391734,-49⟩

private theorem step1249 : IntegerCarry.advance stepPoint Base18.values 225 state1024 = state1249 := by
  decide +kernel

private theorem through1249 : IntegerCarry.advance stepPoint Base18.values 1249 beginState = state1249 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 225 beginState).trans
    (by rw [through1024,step1249])

theorem excluded2741 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2741 = state1249.value :=
  excluded_of_chunks (rounds:=1249) (by decide) through1249 (by decide)

end term2741

namespace term2749

private def stepPoint : ℕ := point/2749
private def beginState : IntegerCarry := ⟨cutAt point cap/2749+1,0⟩

private def state256 : IntegerCarry := ⟨258,-702⟩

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

private def state768 : IntegerCarry := ⟨814,-1551⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1744,-3382⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1247 : IntegerCarry := ⟨390594,-41⟩

private theorem step1247 : IntegerCarry.advance stepPoint Base18.values 223 state1024 = state1247 := by
  decide +kernel

private theorem through1247 : IntegerCarry.advance stepPoint Base18.values 1247 beginState = state1247 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 223 beginState).trans
    (by rw [through1024,step1247])

theorem excluded2749 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2749 = state1247.value :=
  excluded_of_chunks (rounds:=1247) (by decide) through1247 (by decide)

end term2749

namespace term2753

private def stepPoint : ℕ := point/2753
private def beginState : IntegerCarry := ⟨cutAt point cap/2753+1,0⟩

private def state256 : IntegerCarry := ⟨258,-713⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-959⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨813,-1567⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1742,-3393⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1247 : IntegerCarry := ⟨390027,-56⟩

private theorem step1247 : IntegerCarry.advance stepPoint Base18.values 223 state1024 = state1247 := by
  decide +kernel

private theorem through1247 : IntegerCarry.advance stepPoint Base18.values 1247 beginState = state1247 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 223 beginState).trans
    (by rw [through1024,step1247])

theorem excluded2753 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2753 = state1247.value :=
  excluded_of_chunks (rounds:=1247) (by decide) through1247 (by decide)

end term2753

namespace term2767

private def stepPoint : ℕ := point/2767
private def beginState : IntegerCarry := ⟨cutAt point cap/2767+1,0⟩

private def state256 : IntegerCarry := ⟨258,-704⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-961⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨816,-1596⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1764,-3243⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1243 : IntegerCarry := ⟨388053,-52⟩

private theorem step1243 : IntegerCarry.advance stepPoint Base18.values 219 state1024 = state1243 := by
  decide +kernel

private theorem through1243 : IntegerCarry.advance stepPoint Base18.values 1243 beginState = state1243 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 219 beginState).trans
    (by rw [through1024,step1243])

theorem excluded2767 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2767 = state1243.value :=
  excluded_of_chunks (rounds:=1243) (by decide) through1243 (by decide)

end term2767

namespace term2777

private def stepPoint : ℕ := point/2777
private def beginState : IntegerCarry := ⟨cutAt point cap/2777+1,0⟩

private def state256 : IntegerCarry := ⟨258,-669⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-917⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨816,-1566⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1774,-3131⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1241 : IntegerCarry := ⟨386656,-4⟩

private theorem step1241 : IntegerCarry.advance stepPoint Base18.values 217 state1024 = state1241 := by
  decide +kernel

private theorem through1241 : IntegerCarry.advance stepPoint Base18.values 1241 beginState = state1241 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 217 beginState).trans
    (by rw [through1024,step1241])

theorem excluded2777 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2777 = state1241.value :=
  excluded_of_chunks (rounds:=1241) (by decide) through1241 (by decide)

end term2777

namespace term2789

private def stepPoint : ℕ := point/2789
private def beginState : IntegerCarry := ⟨cutAt point cap/2789+1,0⟩

private def state256 : IntegerCarry := ⟨258,-650⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-905⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨818,-1580⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1791,-3081⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1238 : IntegerCarry := ⟨384992,-2⟩

private theorem step1238 : IntegerCarry.advance stepPoint Base18.values 214 state1024 = state1238 := by
  decide +kernel

private theorem through1238 : IntegerCarry.advance stepPoint Base18.values 1238 beginState = state1238 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 214 beginState).trans
    (by rw [through1024,step1238])

theorem excluded2789 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2789 = state1238.value :=
  excluded_of_chunks (rounds:=1238) (by decide) through1238 (by decide)

end term2789

namespace term2791

private def stepPoint : ℕ := point/2791
private def beginState : IntegerCarry := ⟨cutAt point cap/2791+1,0⟩

private def state256 : IntegerCarry := ⟨258,-642⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-904⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨817,-1573⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1790,-3073⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1238 : IntegerCarry := ⟨384716,4⟩

private theorem step1238 : IntegerCarry.advance stepPoint Base18.values 214 state1024 = state1238 := by
  decide +kernel

private theorem through1238 : IntegerCarry.advance stepPoint Base18.values 1238 beginState = state1238 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 214 beginState).trans
    (by rw [through1024,step1238])

theorem excluded2791 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2791 = state1238.value :=
  excluded_of_chunks (rounds:=1238) (by decide) through1238 (by decide)

end term2791

namespace term2797

private def stepPoint : ℕ := point/2797
private def beginState : IntegerCarry := ⟨cutAt point cap/2797+1,0⟩

private def state256 : IntegerCarry := ⟨258,-654⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-908⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨817,-1578⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1794,-3064⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1237 : IntegerCarry := ⟨383891,0⟩

private theorem step1237 : IntegerCarry.advance stepPoint Base18.values 213 state1024 = state1237 := by
  decide +kernel

private theorem through1237 : IntegerCarry.advance stepPoint Base18.values 1237 beginState = state1237 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 213 beginState).trans
    (by rw [through1024,step1237])

theorem excluded2797 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2797 = state1237.value :=
  excluded_of_chunks (rounds:=1237) (by decide) through1237 (by decide)

end term2797

namespace term2801

private def stepPoint : ℕ := point/2801
private def beginState : IntegerCarry := ⟨cutAt point cap/2801+1,0⟩

private def state256 : IntegerCarry := ⟨258,-662⟩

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

private def state768 : IntegerCarry := ⟨818,-1605⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1800,-3079⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1236 : IntegerCarry := ⟨383343,-6⟩

private theorem step1236 : IntegerCarry.advance stepPoint Base18.values 212 state1024 = state1236 := by
  decide +kernel

private theorem through1236 : IntegerCarry.advance stepPoint Base18.values 1236 beginState = state1236 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 212 beginState).trans
    (by rw [through1024,step1236])

theorem excluded2801 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2801 = state1236.value :=
  excluded_of_chunks (rounds:=1236) (by decide) through1236 (by decide)

end term2801

private def cacheWords : ℕ → ℤ
  | 2663 => -35
  | 2671 => -17
  | 2677 => -30
  | 2683 => -13
  | 2687 => -24
  | 2689 => -14
  | 2693 => -11
  | 2699 => -6
  | 2707 => 23
  | 2711 => 22
  | 2713 => 35
  | 2719 => 35
  | 2729 => 2
  | 2731 => 6
  | 2741 => -49
  | 2749 => -41
  | 2753 => -56
  | 2767 => -52
  | 2777 => -4
  | 2789 => -2
  | 2791 => 4
  | 2797 => 0
  | 2801 => -6
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 2663≤k) (hi : k≤2802) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term2663.excluded2663
  · exact ((by decide +kernel : ¬IsPrimePow 2664) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2665) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2666) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2667) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2668) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2669) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2670) power).elim
  · exact term2671.excluded2671
  · exact ((by decide +kernel : ¬IsPrimePow 2672) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2673) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2674) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2675) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2676) power).elim
  · exact term2677.excluded2677
  · exact ((by decide +kernel : ¬IsPrimePow 2678) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2679) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2680) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2681) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2682) power).elim
  · exact term2683.excluded2683
  · exact ((by decide +kernel : ¬IsPrimePow 2684) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2685) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2686) power).elim
  · exact term2687.excluded2687
  · exact ((by decide +kernel : ¬IsPrimePow 2688) power).elim
  · exact term2689.excluded2689
  · exact ((by decide +kernel : ¬IsPrimePow 2690) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2691) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2692) power).elim
  · exact term2693.excluded2693
  · exact ((by decide +kernel : ¬IsPrimePow 2694) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2695) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2696) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2697) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2698) power).elim
  · exact term2699.excluded2699
  · exact ((by decide +kernel : ¬IsPrimePow 2700) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2701) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2702) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2703) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2704) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2705) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2706) power).elim
  · exact term2707.excluded2707
  · exact ((by decide +kernel : ¬IsPrimePow 2708) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2709) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2710) power).elim
  · exact term2711.excluded2711
  · exact ((by decide +kernel : ¬IsPrimePow 2712) power).elim
  · exact term2713.excluded2713
  · exact ((by decide +kernel : ¬IsPrimePow 2714) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2715) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2716) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2717) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2718) power).elim
  · exact term2719.excluded2719
  · exact ((by decide +kernel : ¬IsPrimePow 2720) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2721) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2722) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2723) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2724) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2725) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2726) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2727) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2728) power).elim
  · exact term2729.excluded2729
  · exact ((by decide +kernel : ¬IsPrimePow 2730) power).elim
  · exact term2731.excluded2731
  · exact ((by decide +kernel : ¬IsPrimePow 2732) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2733) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2734) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2735) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2736) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2737) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2738) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2739) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2740) power).elim
  · exact term2741.excluded2741
  · exact ((by decide +kernel : ¬IsPrimePow 2742) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2743) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2744) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2745) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2746) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2747) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2748) power).elim
  · exact term2749.excluded2749
  · exact ((by decide +kernel : ¬IsPrimePow 2750) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2751) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2752) power).elim
  · exact term2753.excluded2753
  · exact ((by decide +kernel : ¬IsPrimePow 2754) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2755) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2756) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2757) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2758) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2759) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2760) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2761) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2762) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2763) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2764) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2765) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2766) power).elim
  · exact term2767.excluded2767
  · exact ((by decide +kernel : ¬IsPrimePow 2768) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2769) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2770) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2771) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2772) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2773) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2774) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2775) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2776) power).elim
  · exact term2777.excluded2777
  · exact ((by decide +kernel : ¬IsPrimePow 2778) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2779) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2780) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2781) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2782) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2783) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2784) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2785) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2786) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2787) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2788) power).elim
  · exact term2789.excluded2789
  · exact ((by decide +kernel : ¬IsPrimePow 2790) power).elim
  · exact term2791.excluded2791
  · exact ((by decide +kernel : ¬IsPrimePow 2792) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2793) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2794) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2795) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2796) power).elim
  · exact term2797.excluded2797
  · exact ((by decide +kernel : ¬IsPrimePow 2798) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2799) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2800) power).elim
  · exact term2801.excluded2801
  · exact ((by decide +kernel : ¬IsPrimePow 2802) power).elim

private def cachedStep := cutSmallCached point cap 2663 2802 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=2663) (last:=2802)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small2802 : PsiCarry := cutState% cachedStep, 140, small2662

private theorem checked : walk cachedStep 140 small2662 = small2802 := by
  decide +kernel

theorem smallCorrect2802 : SmallCorrect point cap small2802 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 140 smallCorrect2662
  rwa [checked] at exactState

#print axioms smallCorrect2802

end OppermannP2.MobiusChebyshev.Anchor30.Cut
