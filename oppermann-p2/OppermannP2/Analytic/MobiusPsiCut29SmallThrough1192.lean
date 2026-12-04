import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough1038

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1039

private def stepPoint : ℕ := point/1039
private def beginState : IntegerCarry := ⟨cutAt point cap/1039+1,0⟩

private def state256 : IntegerCarry := ⟨258,-369⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1200⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1663⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1255,-2686⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3313,-6669⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1435 : IntegerCarry := ⟨516719,56⟩

private theorem step1435 : IntegerCarry.advance stepPoint Base18.values 155 state1280 = state1435 := by
  decide +kernel

private theorem through1435 : IntegerCarry.advance stepPoint Base18.values 1435 beginState = state1435 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 155 beginState).trans
    (by rw [through1280,step1435])

theorem excluded1039 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1039 = state1435.value :=
  excluded_of_chunks (rounds:=1435) (by decide) through1435 (by decide)

end term1039

namespace term1049

private def stepPoint : ℕ := point/1049
private def beginState : IntegerCarry := ⟨cutAt point cap/1049+1,0⟩

private def state256 : IntegerCarry := ⟨258,-413⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1228⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨775,-1784⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1264,-2725⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3435,-6791⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1428 : IntegerCarry := ⟨511794,-2⟩

private theorem step1428 : IntegerCarry.advance stepPoint Base18.values 148 state1280 = state1428 := by
  decide +kernel

private theorem through1428 : IntegerCarry.advance stepPoint Base18.values 1428 beginState = state1428 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 148 beginState).trans
    (by rw [through1280,step1428])

theorem excluded1049 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1049 = state1428.value :=
  excluded_of_chunks (rounds:=1428) (by decide) through1428 (by decide)

end term1049

namespace term1051

private def stepPoint : ℕ := point/1051
private def beginState : IntegerCarry := ⟨cutAt point cap/1051+1,0⟩

private def state256 : IntegerCarry := ⟨258,-385⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1212⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1776⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1265,-2706⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3452,-6730⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1427 : IntegerCarry := ⟨510820,18⟩

private theorem step1427 : IntegerCarry.advance stepPoint Base18.values 147 state1280 = state1427 := by
  decide +kernel

private theorem through1427 : IntegerCarry.advance stepPoint Base18.values 1427 beginState = state1427 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 147 beginState).trans
    (by rw [through1280,step1427])

theorem excluded1051 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1051 = state1427.value :=
  excluded_of_chunks (rounds:=1427) (by decide) through1427 (by decide)

end term1051

namespace term1061

private def stepPoint : ℕ := point/1061
private def beginState : IntegerCarry := ⟨cutAt point cap/1061+1,0⟩

private def state256 : IntegerCarry := ⟨258,-320⟩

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

private def state768 : IntegerCarry := ⟨775,-1773⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1275,-2611⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3589,-6741⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1420 : IntegerCarry := ⟨506005,74⟩

private theorem step1420 : IntegerCarry.advance stepPoint Base18.values 140 state1280 = state1420 := by
  decide +kernel

private theorem through1420 : IntegerCarry.advance stepPoint Base18.values 1420 beginState = state1420 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 140 beginState).trans
    (by rw [through1280,step1420])

theorem excluded1061 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1061 = state1420.value :=
  excluded_of_chunks (rounds:=1420) (by decide) through1420 (by decide)

end term1061

namespace term1063

private def stepPoint : ℕ := point/1063
private def beginState : IntegerCarry := ⟨cutAt point cap/1063+1,0⟩

private def state256 : IntegerCarry := ⟨258,-320⟩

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

private def state768 : IntegerCarry := ⟨775,-1790⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1276,-2615⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3608,-6847⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1419 : IntegerCarry := ⟨505053,58⟩

private theorem step1419 : IntegerCarry.advance stepPoint Base18.values 139 state1280 = state1419 := by
  decide +kernel

private theorem through1419 : IntegerCarry.advance stepPoint Base18.values 1419 beginState = state1419 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 139 beginState).trans
    (by rw [through1280,step1419])

theorem excluded1063 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1063 = state1419.value :=
  excluded_of_chunks (rounds:=1419) (by decide) through1419 (by decide)

end term1063

namespace term1069

private def stepPoint : ℕ := point/1069
private def beginState : IntegerCarry := ⟨cutAt point cap/1069+1,0⟩

private def state256 : IntegerCarry := ⟨258,-306⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1117⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨776,-1800⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1282,-2570⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3693,-7057⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1415 : IntegerCarry := ⟨502218,72⟩

private theorem step1415 : IntegerCarry.advance stepPoint Base18.values 135 state1280 = state1415 := by
  decide +kernel

private theorem through1415 : IntegerCarry.advance stepPoint Base18.values 1415 beginState = state1415 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 135 beginState).trans
    (by rw [through1280,step1415])

theorem excluded1069 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1069 = state1415.value :=
  excluded_of_chunks (rounds:=1415) (by decide) through1415 (by decide)

end term1069

namespace term1087

private def stepPoint : ℕ := point/1087
private def beginState : IntegerCarry := ⟨cutAt point cap/1087+1,0⟩

private def state256 : IntegerCarry := ⟨258,-396⟩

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

private def state768 : IntegerCarry := ⟨777,-1901⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1300,-2701⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3984,-7605⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1403 : IntegerCarry := ⟨493902,-13⟩

private theorem step1403 : IntegerCarry.advance stepPoint Base18.values 123 state1280 = state1403 := by
  decide +kernel

private theorem through1403 : IntegerCarry.advance stepPoint Base18.values 1403 beginState = state1403 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 123 beginState).trans
    (by rw [through1280,step1403])

theorem excluded1087 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1087 = state1403.value :=
  excluded_of_chunks (rounds:=1403) (by decide) through1403 (by decide)

end term1087

namespace term1091

private def stepPoint : ℕ := point/1091
private def beginState : IntegerCarry := ⟨cutAt point cap/1091+1,0⟩

private def state256 : IntegerCarry := ⟨258,-384⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1128⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨778,-1870⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1306,-2695⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4067,-7746⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1400 : IntegerCarry := ⟨492091,16⟩

private theorem step1400 : IntegerCarry.advance stepPoint Base18.values 120 state1280 = state1400 := by
  decide +kernel

private theorem through1400 : IntegerCarry.advance stepPoint Base18.values 1400 beginState = state1400 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 120 beginState).trans
    (by rw [through1280,step1400])

theorem excluded1091 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1091 = state1400.value :=
  excluded_of_chunks (rounds:=1400) (by decide) through1400 (by decide)

end term1091

namespace term1093

private def stepPoint : ℕ := point/1093
private def beginState : IntegerCarry := ⟨cutAt point cap/1093+1,0⟩

private def state256 : IntegerCarry := ⟨258,-382⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1139⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨778,-1891⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1307,-2719⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4094,-7859⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1399 : IntegerCarry := ⟨491191,-11⟩

private theorem step1399 : IntegerCarry.advance stepPoint Base18.values 119 state1280 = state1399 := by
  decide +kernel

private theorem through1399 : IntegerCarry.advance stepPoint Base18.values 1399 beginState = state1399 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 119 beginState).trans
    (by rw [through1280,step1399])

theorem excluded1093 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1093 = state1399.value :=
  excluded_of_chunks (rounds:=1399) (by decide) through1399 (by decide)

end term1093

namespace term1097

private def stepPoint : ℕ := point/1097
private def beginState : IntegerCarry := ⟨cutAt point cap/1097+1,0⟩

private def state256 : IntegerCarry := ⟨258,-380⟩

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

private def state768 : IntegerCarry := ⟨777,-1880⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1309,-2722⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4148,-8068⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1397 : IntegerCarry := ⟨489400,-4⟩

private theorem step1397 : IntegerCarry.advance stepPoint Base18.values 117 state1280 = state1397 := by
  decide +kernel

private theorem through1397 : IntegerCarry.advance stepPoint Base18.values 1397 beginState = state1397 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 117 beginState).trans
    (by rw [through1280,step1397])

theorem excluded1097 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1097 = state1397.value :=
  excluded_of_chunks (rounds:=1397) (by decide) through1397 (by decide)

end term1097

namespace term1103

private def stepPoint : ℕ := point/1103
private def beginState : IntegerCarry := ⟨cutAt point cap/1103+1,0⟩

private def state256 : IntegerCarry := ⟨258,-405⟩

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

private def state768 : IntegerCarry := ⟨778,-1886⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1316,-2732⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4270,-8790⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1393 : IntegerCarry := ⟨486738,-11⟩

private theorem step1393 : IntegerCarry.advance stepPoint Base18.values 113 state1280 = state1393 := by
  decide +kernel

private theorem through1393 : IntegerCarry.advance stepPoint Base18.values 1393 beginState = state1393 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 113 beginState).trans
    (by rw [through1280,step1393])

theorem excluded1103 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1103 = state1393.value :=
  excluded_of_chunks (rounds:=1393) (by decide) through1393 (by decide)

end term1103

namespace term1109

private def stepPoint : ℕ := point/1109
private def beginState : IntegerCarry := ⟨cutAt point cap/1109+1,0⟩

private def state256 : IntegerCarry := ⟨258,-412⟩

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

private def state768 : IntegerCarry := ⟨779,-1907⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1323,-2743⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4401,-9441⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1389 : IntegerCarry := ⟨484104,-19⟩

private theorem step1389 : IntegerCarry.advance stepPoint Base18.values 109 state1280 = state1389 := by
  decide +kernel

private theorem through1389 : IntegerCarry.advance stepPoint Base18.values 1389 beginState = state1389 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 109 beginState).trans
    (by rw [through1280,step1389])

theorem excluded1109 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1109 = state1389.value :=
  excluded_of_chunks (rounds:=1389) (by decide) through1389 (by decide)

end term1109

namespace term1117

private def stepPoint : ℕ := point/1117
private def beginState : IntegerCarry := ⟨cutAt point cap/1117+1,0⟩

private def state256 : IntegerCarry := ⟨258,-419⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1098⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨779,-1914⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1332,-2712⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4578,-9995⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1384 : IntegerCarry := ⟨480637,-15⟩

private theorem step1384 : IntegerCarry.advance stepPoint Base18.values 104 state1280 = state1384 := by
  decide +kernel

private theorem through1384 : IntegerCarry.advance stepPoint Base18.values 1384 beginState = state1384 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 104 beginState).trans
    (by rw [through1280,step1384])

theorem excluded1117 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1117 = state1384.value :=
  excluded_of_chunks (rounds:=1384) (by decide) through1384 (by decide)

end term1117

namespace term1123

private def stepPoint : ℕ := point/1123
private def beginState : IntegerCarry := ⟨cutAt point cap/1123+1,0⟩

private def state256 : IntegerCarry := ⟨258,-417⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1078⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨780,-1914⟩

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

private def state1280 : IntegerCarry := ⟨4734,-10175⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1380 : IntegerCarry := ⟨478069,-25⟩

private theorem step1380 : IntegerCarry.advance stepPoint Base18.values 100 state1280 = state1380 := by
  decide +kernel

private theorem through1380 : IntegerCarry.advance stepPoint Base18.values 1380 beginState = state1380 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 100 beginState).trans
    (by rw [through1280,step1380])

theorem excluded1123 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1123 = state1380.value :=
  excluded_of_chunks (rounds:=1380) (by decide) through1380 (by decide)

end term1123

namespace term1129

private def stepPoint : ℕ := point/1129
private def beginState : IntegerCarry := ⟨cutAt point cap/1129+1,0⟩

private def state256 : IntegerCarry := ⟨258,-437⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1082⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨780,-1937⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1344,-2731⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨4853,-9992⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1377 : IntegerCarry := ⟨475528,-44⟩

private theorem step1377 : IntegerCarry.advance stepPoint Base18.values 97 state1280 = state1377 := by
  decide +kernel

private theorem through1377 : IntegerCarry.advance stepPoint Base18.values 1377 beginState = state1377 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 97 beginState).trans
    (by rw [through1280,step1377])

theorem excluded1129 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1129 = state1377.value :=
  excluded_of_chunks (rounds:=1377) (by decide) through1377 (by decide)

end term1129

namespace term1151

private def stepPoint : ℕ := point/1151
private def beginState : IntegerCarry := ⟨cutAt point cap/1151+1,0⟩

private def state256 : IntegerCarry := ⟨258,-575⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1189⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨783,-1984⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1372,-2703⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5553,-10660⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1363 : IntegerCarry := ⟨466439,-167⟩

private theorem step1363 : IntegerCarry.advance stepPoint Base18.values 83 state1280 = state1363 := by
  decide +kernel

private theorem through1363 : IntegerCarry.advance stepPoint Base18.values 1363 beginState = state1363 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 83 beginState).trans
    (by rw [through1280,step1363])

theorem excluded1151 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1151 = state1363.value :=
  excluded_of_chunks (rounds:=1363) (by decide) through1363 (by decide)

end term1151

namespace term1153

private def stepPoint : ℕ := point/1153
private def beginState : IntegerCarry := ⟨cutAt point cap/1153+1,0⟩

private def state256 : IntegerCarry := ⟨258,-564⟩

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

private def state768 : IntegerCarry := ⟨783,-1967⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1374,-2684⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5610,-10911⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1362 : IntegerCarry := ⟨465630,-168⟩

private theorem step1362 : IntegerCarry.advance stepPoint Base18.values 82 state1280 = state1362 := by
  decide +kernel

private theorem through1362 : IntegerCarry.advance stepPoint Base18.values 1362 beginState = state1362 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 82 beginState).trans
    (by rw [through1280,step1362])

theorem excluded1153 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1153 = state1362.value :=
  excluded_of_chunks (rounds:=1362) (by decide) through1362 (by decide)

end term1153

namespace term1163

private def stepPoint : ℕ := point/1163
private def beginState : IntegerCarry := ⟨cutAt point cap/1163+1,0⟩

private def state256 : IntegerCarry := ⟨258,-618⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1197⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨784,-1930⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1387,-2663⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨5996,-12291⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1356 : IntegerCarry := ⟨461626,-199⟩

private theorem step1356 : IntegerCarry.advance stepPoint Base18.values 76 state1280 = state1356 := by
  decide +kernel

private theorem through1356 : IntegerCarry.advance stepPoint Base18.values 1356 beginState = state1356 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 76 beginState).trans
    (by rw [through1280,step1356])

theorem excluded1163 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1163 = state1356.value :=
  excluded_of_chunks (rounds:=1356) (by decide) through1356 (by decide)

end term1163

namespace term1171

private def stepPoint : ℕ := point/1171
private def beginState : IntegerCarry := ⟨cutAt point cap/1171+1,0⟩

private def state256 : IntegerCarry := ⟨258,-568⟩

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

private def state768 : IntegerCarry := ⟨784,-1836⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1394,-2592⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨6281,-13209⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1352 : IntegerCarry := ⟨458473,-139⟩

private theorem step1352 : IntegerCarry.advance stepPoint Base18.values 72 state1280 = state1352 := by
  decide +kernel

private theorem through1352 : IntegerCarry.advance stepPoint Base18.values 1352 beginState = state1352 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 72 beginState).trans
    (by rw [through1280,step1352])

theorem excluded1171 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1171 = state1352.value :=
  excluded_of_chunks (rounds:=1352) (by decide) through1352 (by decide)

end term1171

namespace term1181

private def stepPoint : ℕ := point/1181
private def beginState : IntegerCarry := ⟨cutAt point cap/1181+1,0⟩

private def state256 : IntegerCarry := ⟨258,-485⟩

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

private def state768 : IntegerCarry := ⟨786,-1679⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1408,-2531⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨6785,-14202⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1346 : IntegerCarry := ⟨454591,-44⟩

private theorem step1346 : IntegerCarry.advance stepPoint Base18.values 66 state1280 = state1346 := by
  decide +kernel

private theorem through1346 : IntegerCarry.advance stepPoint Base18.values 1346 beginState = state1346 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 66 beginState).trans
    (by rw [through1280,step1346])

theorem excluded1181 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1181 = state1346.value :=
  excluded_of_chunks (rounds:=1346) (by decide) through1346 (by decide)

end term1181

namespace term1187

private def stepPoint : ℕ := point/1187
private def beginState : IntegerCarry := ⟨cutAt point cap/1187+1,0⟩

private def state256 : IntegerCarry := ⟨258,-450⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-985⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨786,-1609⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1414,-2521⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7068,-14302⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1343 : IntegerCarry := ⟨452293,-6⟩

private theorem step1343 : IntegerCarry.advance stepPoint Base18.values 63 state1280 = state1343 := by
  decide +kernel

private theorem through1343 : IntegerCarry.advance stepPoint Base18.values 1343 beginState = state1343 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 63 beginState).trans
    (by rw [through1280,step1343])

theorem excluded1187 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1187 = state1343.value :=
  excluded_of_chunks (rounds:=1343) (by decide) through1343 (by decide)

end term1187

private def cacheWords : ℕ → ℤ
  | 1039 => 56
  | 1049 => -2
  | 1051 => 18
  | 1061 => 74
  | 1063 => 58
  | 1069 => 72
  | 1087 => -13
  | 1091 => 16
  | 1093 => -11
  | 1097 => -4
  | 1103 => -11
  | 1109 => -19
  | 1117 => -15
  | 1123 => -25
  | 1129 => -44
  | 1151 => -167
  | 1153 => -168
  | 1163 => -199
  | 1171 => -139
  | 1181 => -44
  | 1187 => -6
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1039≤k) (hi : k≤1192) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1039.excluded1039
  · exact ((by decide +kernel : ¬IsPrimePow 1040) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1041) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1042) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1043) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1044) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1045) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1046) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1047) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1048) power).elim
  · exact term1049.excluded1049
  · exact ((by decide +kernel : ¬IsPrimePow 1050) power).elim
  · exact term1051.excluded1051
  · exact ((by decide +kernel : ¬IsPrimePow 1052) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1053) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1054) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1055) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1056) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1057) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1058) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1059) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1060) power).elim
  · exact term1061.excluded1061
  · exact ((by decide +kernel : ¬IsPrimePow 1062) power).elim
  · exact term1063.excluded1063
  · exact ((by decide +kernel : ¬IsPrimePow 1064) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1065) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1066) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1067) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1068) power).elim
  · exact term1069.excluded1069
  · exact ((by decide +kernel : ¬IsPrimePow 1070) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1071) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1072) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1073) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1074) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1075) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1076) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1077) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1078) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1079) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1080) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1081) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1082) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1083) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1084) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1085) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1086) power).elim
  · exact term1087.excluded1087
  · exact ((by decide +kernel : ¬IsPrimePow 1088) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1089) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1090) power).elim
  · exact term1091.excluded1091
  · exact ((by decide +kernel : ¬IsPrimePow 1092) power).elim
  · exact term1093.excluded1093
  · exact ((by decide +kernel : ¬IsPrimePow 1094) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1095) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1096) power).elim
  · exact term1097.excluded1097
  · exact ((by decide +kernel : ¬IsPrimePow 1098) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1099) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1100) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1101) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1102) power).elim
  · exact term1103.excluded1103
  · exact ((by decide +kernel : ¬IsPrimePow 1104) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1105) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1106) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1107) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1108) power).elim
  · exact term1109.excluded1109
  · exact ((by decide +kernel : ¬IsPrimePow 1110) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1111) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1112) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1113) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1114) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1115) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1116) power).elim
  · exact term1117.excluded1117
  · exact ((by decide +kernel : ¬IsPrimePow 1118) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1119) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1120) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1121) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1122) power).elim
  · exact term1123.excluded1123
  · exact ((by decide +kernel : ¬IsPrimePow 1124) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1125) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1126) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1127) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1128) power).elim
  · exact term1129.excluded1129
  · exact ((by decide +kernel : ¬IsPrimePow 1130) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1131) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1132) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1133) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1134) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1135) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1136) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1137) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1138) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1139) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1140) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1141) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1142) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1143) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1144) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1145) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1146) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1147) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1148) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1149) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1150) power).elim
  · exact term1151.excluded1151
  · exact ((by decide +kernel : ¬IsPrimePow 1152) power).elim
  · exact term1153.excluded1153
  · exact ((by decide +kernel : ¬IsPrimePow 1154) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1155) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1156) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1157) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1158) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1159) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1160) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1161) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1162) power).elim
  · exact term1163.excluded1163
  · exact ((by decide +kernel : ¬IsPrimePow 1164) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1165) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1166) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1167) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1168) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1169) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1170) power).elim
  · exact term1171.excluded1171
  · exact ((by decide +kernel : ¬IsPrimePow 1172) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1173) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1174) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1175) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1176) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1177) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1178) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1179) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1180) power).elim
  · exact term1181.excluded1181
  · exact ((by decide +kernel : ¬IsPrimePow 1182) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1183) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1184) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1185) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1186) power).elim
  · exact term1187.excluded1187
  · exact ((by decide +kernel : ¬IsPrimePow 1188) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1189) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1190) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1191) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1192) power).elim

private def cachedStep := cutSmallCached point cap 1039 1192 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1039) (last:=1192)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1192 : PsiCarry := cutState% cachedStep, 154, small1038

private theorem checked : walk cachedStep 154 small1038 = small1192 := by
  decide +kernel

theorem smallCorrect1192 : SmallCorrect point cap small1192 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 154 smallCorrect1038
  rwa [checked] at exactState

#print axioms smallCorrect1192

end OppermannP2.MobiusChebyshev.Anchor29.Cut
