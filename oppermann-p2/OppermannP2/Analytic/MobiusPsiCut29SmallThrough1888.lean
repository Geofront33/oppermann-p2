import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough1692

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1693

private def stepPoint : ℕ := point/1693
private def beginState : IntegerCarry := ⟨cutAt point cap/1693+1,0⟩

private def state256 : IntegerCarry := ⟨258,-517⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1366⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨889,-1901⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3140,-6843⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1124 : IntegerCarry := ⟨317113,-114⟩

private theorem step1124 : IntegerCarry.advance stepPoint Base18.values 100 state1024 = state1124 := by
  decide +kernel

private theorem through1124 : IntegerCarry.advance stepPoint Base18.values 1124 beginState = state1124 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 100 beginState).trans
    (by rw [through1024,step1124])

theorem excluded1693 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1693 = state1124.value :=
  excluded_of_chunks (rounds:=1124) (by decide) through1124 (by decide)

end term1693

namespace term1697

private def stepPoint : ℕ := point/1697
private def beginState : IntegerCarry := ⟨cutAt point cap/1697+1,0⟩

private def state256 : IntegerCarry := ⟨258,-513⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1362⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨892,-1901⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3196,-6768⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1122 : IntegerCarry := ⟨316365,-115⟩

private theorem step1122 : IntegerCarry.advance stepPoint Base18.values 98 state1024 = state1122 := by
  decide +kernel

private theorem through1122 : IntegerCarry.advance stepPoint Base18.values 1122 beginState = state1122 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 98 beginState).trans
    (by rw [through1024,step1122])

theorem excluded1697 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1697 = state1122.value :=
  excluded_of_chunks (rounds:=1122) (by decide) through1122 (by decide)

end term1697

namespace term1699

private def stepPoint : ℕ := point/1699
private def beginState : IntegerCarry := ⟨cutAt point cap/1699+1,0⟩

private def state256 : IntegerCarry := ⟨258,-544⟩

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

private def state768 : IntegerCarry := ⟨891,-1927⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3192,-6785⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1122 : IntegerCarry := ⟨315993,-140⟩

private theorem step1122 : IntegerCarry.advance stepPoint Base18.values 98 state1024 = state1122 := by
  decide +kernel

private theorem through1122 : IntegerCarry.advance stepPoint Base18.values 1122 beginState = state1122 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 98 beginState).trans
    (by rw [through1024,step1122])

theorem excluded1699 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1699 = state1122.value :=
  excluded_of_chunks (rounds:=1122) (by decide) through1122 (by decide)

end term1699

namespace term1709

private def stepPoint : ℕ := point/1709
private def beginState : IntegerCarry := ⟨cutAt point cap/1709+1,0⟩

private def state256 : IntegerCarry := ⟨258,-511⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1356⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨895,-1875⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3307,-6512⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1118 : IntegerCarry := ⟨314144,-107⟩

private theorem step1118 : IntegerCarry.advance stepPoint Base18.values 94 state1024 = state1118 := by
  decide +kernel

private theorem through1118 : IntegerCarry.advance stepPoint Base18.values 1118 beginState = state1118 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 94 beginState).trans
    (by rw [through1024,step1118])

theorem excluded1709 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1709 = state1118.value :=
  excluded_of_chunks (rounds:=1118) (by decide) through1118 (by decide)

end term1709

namespace term1721

private def stepPoint : ℕ := point/1721
private def beginState : IntegerCarry := ⟨cutAt point cap/1721+1,0⟩

private def state256 : IntegerCarry := ⟨258,-553⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1388⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨897,-1893⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3391,-6509⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1115 : IntegerCarry := ⟨311953,-147⟩

private theorem step1115 : IntegerCarry.advance stepPoint Base18.values 91 state1024 = state1115 := by
  decide +kernel

private theorem through1115 : IntegerCarry.advance stepPoint Base18.values 1115 beginState = state1115 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 91 beginState).trans
    (by rw [through1024,step1115])

theorem excluded1721 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1721 = state1115.value :=
  excluded_of_chunks (rounds:=1115) (by decide) through1115 (by decide)

end term1721

namespace term1723

private def stepPoint : ℕ := point/1723
private def beginState : IntegerCarry := ⟨cutAt point cap/1723+1,0⟩

private def state256 : IntegerCarry := ⟨258,-542⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1378⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨898,-1879⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3425,-6526⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1114 : IntegerCarry := ⟨311591,-137⟩

private theorem step1114 : IntegerCarry.advance stepPoint Base18.values 90 state1024 = state1114 := by
  decide +kernel

private theorem through1114 : IntegerCarry.advance stepPoint Base18.values 1114 beginState = state1114 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 90 beginState).trans
    (by rw [through1024,step1114])

theorem excluded1723 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1723 = state1114.value :=
  excluded_of_chunks (rounds:=1114) (by decide) through1114 (by decide)

end term1723

namespace term1733

private def stepPoint : ℕ := point/1733
private def beginState : IntegerCarry := ⟨cutAt point cap/1733+1,0⟩

private def state256 : IntegerCarry := ⟨258,-552⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1377⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨901,-1859⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3521,-6696⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1111 : IntegerCarry := ⟨309793,-148⟩

private theorem step1111 : IntegerCarry.advance stepPoint Base18.values 87 state1024 = state1111 := by
  decide +kernel

private theorem through1111 : IntegerCarry.advance stepPoint Base18.values 1111 beginState = state1111 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 87 beginState).trans
    (by rw [through1024,step1111])

theorem excluded1733 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1733 = state1111.value :=
  excluded_of_chunks (rounds:=1111) (by decide) through1111 (by decide)

end term1733

namespace term1741

private def stepPoint : ℕ := point/1741
private def beginState : IntegerCarry := ⟨cutAt point cap/1741+1,0⟩

private def state256 : IntegerCarry := ⟨258,-572⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1386⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨905,-1850⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3628,-6931⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1108 : IntegerCarry := ⟨308370,-170⟩

private theorem step1108 : IntegerCarry.advance stepPoint Base18.values 84 state1024 = state1108 := by
  decide +kernel

private theorem through1108 : IntegerCarry.advance stepPoint Base18.values 1108 beginState = state1108 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 84 beginState).trans
    (by rw [through1024,step1108])

theorem excluded1741 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1741 = state1108.value :=
  excluded_of_chunks (rounds:=1108) (by decide) through1108 (by decide)

end term1741

namespace term1747

private def stepPoint : ℕ := point/1747
private def beginState : IntegerCarry := ⟨cutAt point cap/1747+1,0⟩

private def state256 : IntegerCarry := ⟨258,-576⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1365⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨907,-1826⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3703,-7251⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1106 : IntegerCarry := ⟨307311,-161⟩

private theorem step1106 : IntegerCarry.advance stepPoint Base18.values 82 state1024 = state1106 := by
  decide +kernel

private theorem through1106 : IntegerCarry.advance stepPoint Base18.values 1106 beginState = state1106 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 82 beginState).trans
    (by rw [through1024,step1106])

theorem excluded1747 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1747 = state1106.value :=
  excluded_of_chunks (rounds:=1106) (by decide) through1106 (by decide)

end term1747

namespace term1753

private def stepPoint : ℕ := point/1753
private def beginState : IntegerCarry := ⟨cutAt point cap/1753+1,0⟩

private def state256 : IntegerCarry := ⟨258,-579⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1370⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨909,-1821⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3781,-7552⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1104 : IntegerCarry := ⟨306259,-169⟩

private theorem step1104 : IntegerCarry.advance stepPoint Base18.values 80 state1024 = state1104 := by
  decide +kernel

private theorem through1104 : IntegerCarry.advance stepPoint Base18.values 1104 beginState = state1104 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 80 beginState).trans
    (by rw [through1024,step1104])

theorem excluded1753 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1753 = state1104.value :=
  excluded_of_chunks (rounds:=1104) (by decide) through1104 (by decide)

end term1753

namespace term1759

private def stepPoint : ℕ := point/1759
private def beginState : IntegerCarry := ⟨cutAt point cap/1759+1,0⟩

private def state256 : IntegerCarry := ⟨258,-596⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1353⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨912,-1801⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3864,-7917⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1102 : IntegerCarry := ⟨305214,-174⟩

private theorem step1102 : IntegerCarry.advance stepPoint Base18.values 78 state1024 = state1102 := by
  decide +kernel

private theorem through1102 : IntegerCarry.advance stepPoint Base18.values 1102 beginState = state1102 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 78 beginState).trans
    (by rw [through1024,step1102])

theorem excluded1759 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1759 = state1102.value :=
  excluded_of_chunks (rounds:=1102) (by decide) through1102 (by decide)

end term1759

namespace term1777

private def stepPoint : ℕ := point/1777
private def beginState : IntegerCarry := ⟨cutAt point cap/1777+1,0⟩

private def state256 : IntegerCarry := ⟨258,-602⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1315⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨916,-1796⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4083,-8572⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1097 : IntegerCarry := ⟨302123,-184⟩

private theorem step1097 : IntegerCarry.advance stepPoint Base18.values 73 state1024 = state1097 := by
  decide +kernel

private theorem through1097 : IntegerCarry.advance stepPoint Base18.values 1097 beginState = state1097 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 73 beginState).trans
    (by rw [through1024,step1097])

theorem excluded1777 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1777 = state1097.value :=
  excluded_of_chunks (rounds:=1097) (by decide) through1097 (by decide)

end term1777

namespace term1783

private def stepPoint : ℕ := point/1783
private def beginState : IntegerCarry := ⟨cutAt point cap/1783+1,0⟩

private def state256 : IntegerCarry := ⟨258,-625⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1314⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨919,-1803⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4183,-8950⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1095 : IntegerCarry := ⟨301106,-194⟩

private theorem step1095 : IntegerCarry.advance stepPoint Base18.values 71 state1024 = state1095 := by
  decide +kernel

private theorem through1095 : IntegerCarry.advance stepPoint Base18.values 1095 beginState = state1095 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 71 beginState).trans
    (by rw [through1024,step1095])

theorem excluded1783 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1783 = state1095.value :=
  excluded_of_chunks (rounds:=1095) (by decide) through1095 (by decide)

end term1783

namespace term1787

private def stepPoint : ℕ := point/1787
private def beginState : IntegerCarry := ⟨cutAt point cap/1787+1,0⟩

private def state256 : IntegerCarry := ⟨258,-664⟩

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

private def state768 : IntegerCarry := ⟨919,-1833⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4232,-9141⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1094 : IntegerCarry := ⟨300432,-228⟩

private theorem step1094 : IntegerCarry.advance stepPoint Base18.values 70 state1024 = state1094 := by
  decide +kernel

private theorem through1094 : IntegerCarry.advance stepPoint Base18.values 1094 beginState = state1094 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 70 beginState).trans
    (by rw [through1024,step1094])

theorem excluded1787 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1787 = state1094.value :=
  excluded_of_chunks (rounds:=1094) (by decide) through1094 (by decide)

end term1787

namespace term1789

private def stepPoint : ℕ := point/1789
private def beginState : IntegerCarry := ⟨cutAt point cap/1789+1,0⟩

private def state256 : IntegerCarry := ⟨258,-661⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1326⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨921,-1835⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4288,-9247⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1093 : IntegerCarry := ⟨300096,-223⟩

private theorem step1093 : IntegerCarry.advance stepPoint Base18.values 69 state1024 = state1093 := by
  decide +kernel

private theorem through1093 : IntegerCarry.advance stepPoint Base18.values 1093 beginState = state1093 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 69 beginState).trans
    (by rw [through1024,step1093])

theorem excluded1789 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1789 = state1093.value :=
  excluded_of_chunks (rounds:=1093) (by decide) through1093 (by decide)

end term1789

namespace term1801

private def stepPoint : ℕ := point/1801
private def beginState : IntegerCarry := ⟨cutAt point cap/1801+1,0⟩

private def state256 : IntegerCarry := ⟨258,-626⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1256⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨926,-1827⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4517,-9536⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1089 : IntegerCarry := ⟨298097,-185⟩

private theorem step1089 : IntegerCarry.advance stepPoint Base18.values 65 state1024 = state1089 := by
  decide +kernel

private theorem through1089 : IntegerCarry.advance stepPoint Base18.values 1089 beginState = state1089 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 65 beginState).trans
    (by rw [through1024,step1089])

theorem excluded1801 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1801 = state1089.value :=
  excluded_of_chunks (rounds:=1089) (by decide) through1089 (by decide)

end term1801

namespace term1811

private def stepPoint : ℕ := point/1811
private def beginState : IntegerCarry := ⟨cutAt point cap/1811+1,0⟩

private def state256 : IntegerCarry := ⟨258,-602⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1222⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨930,-1820⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4706,-9604⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1086 : IntegerCarry := ⟨296450,-161⟩

private theorem step1086 : IntegerCarry.advance stepPoint Base18.values 62 state1024 = state1086 := by
  decide +kernel

private theorem through1086 : IntegerCarry.advance stepPoint Base18.values 1086 beginState = state1086 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 62 beginState).trans
    (by rw [through1024,step1086])

theorem excluded1811 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1811 = state1086.value :=
  excluded_of_chunks (rounds:=1086) (by decide) through1086 (by decide)

end term1811

namespace term1823

private def stepPoint : ℕ := point/1823
private def beginState : IntegerCarry := ⟨cutAt point cap/1823+1,0⟩

private def state256 : IntegerCarry := ⟨258,-564⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1144⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨932,-1797⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4909,-9805⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1083 : IntegerCarry := ⟨294499,-110⟩

private theorem step1083 : IntegerCarry.advance stepPoint Base18.values 59 state1024 = state1083 := by
  decide +kernel

private theorem through1083 : IntegerCarry.advance stepPoint Base18.values 1083 beginState = state1083 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 59 beginState).trans
    (by rw [through1024,step1083])

theorem excluded1823 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1823 = state1083.value :=
  excluded_of_chunks (rounds:=1083) (by decide) through1083 (by decide)

end term1823

namespace term1831

private def stepPoint : ℕ := point/1831
private def beginState : IntegerCarry := ⟨cutAt point cap/1831+1,0⟩

private def state256 : IntegerCarry := ⟨258,-557⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1115⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨937,-1806⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5145,-9920⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1080 : IntegerCarry := ⟨293212,-95⟩

private theorem step1080 : IntegerCarry.advance stepPoint Base18.values 56 state1024 = state1080 := by
  decide +kernel

private theorem through1080 : IntegerCarry.advance stepPoint Base18.values 1080 beginState = state1080 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 56 beginState).trans
    (by rw [through1024,step1080])

theorem excluded1831 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1831 = state1080.value :=
  excluded_of_chunks (rounds:=1080) (by decide) through1080 (by decide)

end term1831

namespace term1847

private def stepPoint : ℕ := point/1847
private def beginState : IntegerCarry := ⟨cutAt point cap/1847+1,0⟩

private def state256 : IntegerCarry := ⟨258,-583⟩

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

private def state768 : IntegerCarry := ⟨941,-1812⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5485,-10799⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1076 : IntegerCarry := ⟨290672,-90⟩

private theorem step1076 : IntegerCarry.advance stepPoint Base18.values 52 state1024 = state1076 := by
  decide +kernel

private theorem through1076 : IntegerCarry.advance stepPoint Base18.values 1076 beginState = state1076 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 52 beginState).trans
    (by rw [through1024,step1076])

theorem excluded1847 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1847 = state1076.value :=
  excluded_of_chunks (rounds:=1076) (by decide) through1076 (by decide)

end term1847

namespace term1849

private def stepPoint : ℕ := point/1849
private def beginState : IntegerCarry := ⟨cutAt point cap/1849+1,0⟩

private def state256 : IntegerCarry := ⟨258,-579⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1072⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨943,-1820⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5584,-11001⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1075 : IntegerCarry := ⟨290358,-96⟩

private theorem step1075 : IntegerCarry.advance stepPoint Base18.values 51 state1024 = state1075 := by
  decide +kernel

private theorem through1075 : IntegerCarry.advance stepPoint Base18.values 1075 beginState = state1075 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 51 beginState).trans
    (by rw [through1024,step1075])

theorem excluded1849 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1849 = state1075.value :=
  excluded_of_chunks (rounds:=1075) (by decide) through1075 (by decide)

end term1849

namespace term1861

private def stepPoint : ℕ := point/1861
private def beginState : IntegerCarry := ⟨cutAt point cap/1861+1,0⟩

private def state256 : IntegerCarry := ⟨258,-586⟩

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

private def state768 : IntegerCarry := ⟨946,-1813⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5888,-11835⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1072 : IntegerCarry := ⟨288486,-88⟩

private theorem step1072 : IntegerCarry.advance stepPoint Base18.values 48 state1024 = state1072 := by
  decide +kernel

private theorem through1072 : IntegerCarry.advance stepPoint Base18.values 1072 beginState = state1072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 48 beginState).trans
    (by rw [through1024,step1072])

theorem excluded1861 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1861 = state1072.value :=
  excluded_of_chunks (rounds:=1072) (by decide) through1072 (by decide)

end term1861

namespace term1867

private def stepPoint : ℕ := point/1867
private def beginState : IntegerCarry := ⟨cutAt point cap/1867+1,0⟩

private def state256 : IntegerCarry := ⟨258,-595⟩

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

private def state768 : IntegerCarry := ⟨950,-1822⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6119,-12543⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1070 : IntegerCarry := ⟨287559,-86⟩

private theorem step1070 : IntegerCarry.advance stepPoint Base18.values 46 state1024 = state1070 := by
  decide +kernel

private theorem through1070 : IntegerCarry.advance stepPoint Base18.values 1070 beginState = state1070 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 46 beginState).trans
    (by rw [through1024,step1070])

theorem excluded1867 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1867 = state1070.value :=
  excluded_of_chunks (rounds:=1070) (by decide) through1070 (by decide)

end term1867

namespace term1871

private def stepPoint : ℕ := point/1871
private def beginState : IntegerCarry := ⟨cutAt point cap/1871+1,0⟩

private def state256 : IntegerCarry := ⟨258,-589⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1019⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨951,-1815⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6238,-12771⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1069 : IntegerCarry := ⟨286944,-76⟩

private theorem step1069 : IntegerCarry.advance stepPoint Base18.values 45 state1024 = state1069 := by
  decide +kernel

private theorem through1069 : IntegerCarry.advance stepPoint Base18.values 1069 beginState = state1069 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 45 beginState).trans
    (by rw [through1024,step1069])

theorem excluded1871 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1871 = state1069.value :=
  excluded_of_chunks (rounds:=1069) (by decide) through1069 (by decide)

end term1871

namespace term1873

private def stepPoint : ℕ := point/1873
private def beginState : IntegerCarry := ⟨cutAt point cap/1873+1,0⟩

private def state256 : IntegerCarry := ⟨258,-622⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1028⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨953,-1844⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6370,-13189⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1068 : IntegerCarry := ⟨286637,-92⟩

private theorem step1068 : IntegerCarry.advance stepPoint Base18.values 44 state1024 = state1068 := by
  decide +kernel

private theorem through1068 : IntegerCarry.advance stepPoint Base18.values 1068 beginState = state1068 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 44 beginState).trans
    (by rw [through1024,step1068])

theorem excluded1873 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1873 = state1068.value :=
  excluded_of_chunks (rounds:=1068) (by decide) through1068 (by decide)

end term1873

namespace term1877

private def stepPoint : ℕ := point/1877
private def beginState : IntegerCarry := ⟨cutAt point cap/1877+1,0⟩

private def state256 : IntegerCarry := ⟨258,-615⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1010⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨954,-1848⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6501,-13588⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1067 : IntegerCarry := ⟨286027,-84⟩

private theorem step1067 : IntegerCarry.advance stepPoint Base18.values 43 state1024 = state1067 := by
  decide +kernel

private theorem through1067 : IntegerCarry.advance stepPoint Base18.values 1067 beginState = state1067 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 43 beginState).trans
    (by rw [through1024,step1067])

theorem excluded1877 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1877 = state1067.value :=
  excluded_of_chunks (rounds:=1067) (by decide) through1067 (by decide)

end term1877

namespace term1879

private def stepPoint : ℕ := point/1879
private def beginState : IntegerCarry := ⟨cutAt point cap/1879+1,0⟩

private def state256 : IntegerCarry := ⟨258,-609⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1006⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨953,-1834⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6494,-13565⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1067 : IntegerCarry := ⟨285722,-75⟩

private theorem step1067 : IntegerCarry.advance stepPoint Base18.values 43 state1024 = state1067 := by
  decide +kernel

private theorem through1067 : IntegerCarry.advance stepPoint Base18.values 1067 beginState = state1067 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 43 beginState).trans
    (by rw [through1024,step1067])

theorem excluded1879 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1879 = state1067.value :=
  excluded_of_chunks (rounds:=1067) (by decide) through1067 (by decide)

end term1879

private def cacheWords : ℕ → ℤ
  | 1693 => -114
  | 1697 => -115
  | 1699 => -140
  | 1709 => -107
  | 1721 => -147
  | 1723 => -137
  | 1733 => -148
  | 1741 => -170
  | 1747 => -161
  | 1753 => -169
  | 1759 => -174
  | 1777 => -184
  | 1783 => -194
  | 1787 => -228
  | 1789 => -223
  | 1801 => -185
  | 1811 => -161
  | 1823 => -110
  | 1831 => -95
  | 1847 => -90
  | 1849 => -96
  | 1861 => -88
  | 1867 => -86
  | 1871 => -76
  | 1873 => -92
  | 1877 => -84
  | 1879 => -75
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1693≤k) (hi : k≤1888) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1693.excluded1693
  · exact ((by decide +kernel : ¬IsPrimePow 1694) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1695) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1696) power).elim
  · exact term1697.excluded1697
  · exact ((by decide +kernel : ¬IsPrimePow 1698) power).elim
  · exact term1699.excluded1699
  · exact ((by decide +kernel : ¬IsPrimePow 1700) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1701) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1702) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1703) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1704) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1705) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1706) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1707) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1708) power).elim
  · exact term1709.excluded1709
  · exact ((by decide +kernel : ¬IsPrimePow 1710) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1711) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1712) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1713) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1714) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1715) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1716) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1717) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1718) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1719) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1720) power).elim
  · exact term1721.excluded1721
  · exact ((by decide +kernel : ¬IsPrimePow 1722) power).elim
  · exact term1723.excluded1723
  · exact ((by decide +kernel : ¬IsPrimePow 1724) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1725) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1726) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1727) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1728) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1729) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1730) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1731) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1732) power).elim
  · exact term1733.excluded1733
  · exact ((by decide +kernel : ¬IsPrimePow 1734) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1735) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1736) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1737) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1738) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1739) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1740) power).elim
  · exact term1741.excluded1741
  · exact ((by decide +kernel : ¬IsPrimePow 1742) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1743) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1744) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1745) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1746) power).elim
  · exact term1747.excluded1747
  · exact ((by decide +kernel : ¬IsPrimePow 1748) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1749) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1750) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1751) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1752) power).elim
  · exact term1753.excluded1753
  · exact ((by decide +kernel : ¬IsPrimePow 1754) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1755) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1756) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1757) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1758) power).elim
  · exact term1759.excluded1759
  · exact ((by decide +kernel : ¬IsPrimePow 1760) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1761) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1762) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1763) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1764) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1765) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1766) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1767) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1768) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1769) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1770) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1771) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1772) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1773) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1774) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1775) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1776) power).elim
  · exact term1777.excluded1777
  · exact ((by decide +kernel : ¬IsPrimePow 1778) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1779) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1780) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1781) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1782) power).elim
  · exact term1783.excluded1783
  · exact ((by decide +kernel : ¬IsPrimePow 1784) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1785) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1786) power).elim
  · exact term1787.excluded1787
  · exact ((by decide +kernel : ¬IsPrimePow 1788) power).elim
  · exact term1789.excluded1789
  · exact ((by decide +kernel : ¬IsPrimePow 1790) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1791) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1792) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1793) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1794) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1795) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1796) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1797) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1798) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1799) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1800) power).elim
  · exact term1801.excluded1801
  · exact ((by decide +kernel : ¬IsPrimePow 1802) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1803) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1804) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1805) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1806) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1807) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1808) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1809) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1810) power).elim
  · exact term1811.excluded1811
  · exact ((by decide +kernel : ¬IsPrimePow 1812) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1813) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1814) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1815) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1816) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1817) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1818) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1819) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1820) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1821) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1822) power).elim
  · exact term1823.excluded1823
  · exact ((by decide +kernel : ¬IsPrimePow 1824) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1825) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1826) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1827) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1828) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1829) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1830) power).elim
  · exact term1831.excluded1831
  · exact ((by decide +kernel : ¬IsPrimePow 1832) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1833) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1834) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1835) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1836) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1837) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1838) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1839) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1840) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1841) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1842) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1843) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1844) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1845) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1846) power).elim
  · exact term1847.excluded1847
  · exact ((by decide +kernel : ¬IsPrimePow 1848) power).elim
  · exact term1849.excluded1849
  · exact ((by decide +kernel : ¬IsPrimePow 1850) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1851) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1852) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1853) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1854) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1855) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1856) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1857) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1858) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1859) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1860) power).elim
  · exact term1861.excluded1861
  · exact ((by decide +kernel : ¬IsPrimePow 1862) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1863) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1864) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1865) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1866) power).elim
  · exact term1867.excluded1867
  · exact ((by decide +kernel : ¬IsPrimePow 1868) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1869) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1870) power).elim
  · exact term1871.excluded1871
  · exact ((by decide +kernel : ¬IsPrimePow 1872) power).elim
  · exact term1873.excluded1873
  · exact ((by decide +kernel : ¬IsPrimePow 1874) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1875) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1876) power).elim
  · exact term1877.excluded1877
  · exact ((by decide +kernel : ¬IsPrimePow 1878) power).elim
  · exact term1879.excluded1879
  · exact ((by decide +kernel : ¬IsPrimePow 1880) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1881) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1882) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1883) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1884) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1885) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1886) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1887) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1888) power).elim

private def cachedStep := cutSmallCached point cap 1693 1888 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1693) (last:=1888)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1888 : PsiCarry := cutState% cachedStep, 196, small1692

private theorem checked : walk cachedStep 196 small1692 = small1888 := by
  decide +kernel

theorem smallCorrect1888 : SmallCorrect point cap small1888 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 196 smallCorrect1692
  rwa [checked] at exactState

#print axioms smallCorrect1888

end OppermannP2.MobiusChebyshev.Anchor29.Cut
