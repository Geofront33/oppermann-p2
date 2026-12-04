import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough1510

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1511

private def stepPoint : ℕ := point/1511
private def beginState : IntegerCarry := ⟨cutAt point cap/1511+1,0⟩

private def state256 : IntegerCarry := ⟨258,-223⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-732⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨840,-1639⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2128,-4333⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1190 : IntegerCarry := ⟨355309,246⟩

private theorem step1190 : IntegerCarry.advance stepPoint Base18.values 166 state1024 = state1190 := by
  decide +kernel

private theorem through1190 : IntegerCarry.advance stepPoint Base18.values 1190 beginState = state1190 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 166 beginState).trans
    (by rw [through1024,step1190])

theorem excluded1511 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1511 = state1190.value :=
  excluded_of_chunks (rounds:=1190) (by decide) through1190 (by decide)

end term1511

namespace term1523

private def stepPoint : ℕ := point/1523
private def beginState : IntegerCarry := ⟨cutAt point cap/1523+1,0⟩

private def state256 : IntegerCarry := ⟨258,-257⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-803⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨844,-1658⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2176,-4324⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1185 : IntegerCarry := ⟨352509,217⟩

private theorem step1185 : IntegerCarry.advance stepPoint Base18.values 161 state1024 = state1185 := by
  decide +kernel

private theorem through1185 : IntegerCarry.advance stepPoint Base18.values 1185 beginState = state1185 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 161 beginState).trans
    (by rw [through1024,step1185])

theorem excluded1523 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1523 = state1185.value :=
  excluded_of_chunks (rounds:=1185) (by decide) through1185 (by decide)

end term1523

namespace term1531

private def stepPoint : ℕ := point/1531
private def beginState : IntegerCarry := ⟨cutAt point cap/1531+1,0⟩

private def state256 : IntegerCarry := ⟨258,-202⟩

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

private def state768 : IntegerCarry := ⟨845,-1610⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2206,-4262⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1182 : IntegerCarry := ⟨350667,243⟩

private theorem step1182 : IntegerCarry.advance stepPoint Base18.values 158 state1024 = state1182 := by
  decide +kernel

private theorem through1182 : IntegerCarry.advance stepPoint Base18.values 1182 beginState = state1182 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 158 beginState).trans
    (by rw [through1024,step1182])

theorem excluded1531 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1531 = state1182.value :=
  excluded_of_chunks (rounds:=1182) (by decide) through1182 (by decide)

end term1531

namespace term1543

private def stepPoint : ℕ := point/1543
private def beginState : IntegerCarry := ⟨cutAt point cap/1543+1,0⟩

private def state256 : IntegerCarry := ⟨258,-231⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-872⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨849,-1647⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2260,-4365⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1177 : IntegerCarry := ⟨347940,202⟩

private theorem step1177 : IntegerCarry.advance stepPoint Base18.values 153 state1024 = state1177 := by
  decide +kernel

private theorem through1177 : IntegerCarry.advance stepPoint Base18.values 1177 beginState = state1177 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 153 beginState).trans
    (by rw [through1024,step1177])

theorem excluded1543 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1543 = state1177.value :=
  excluded_of_chunks (rounds:=1177) (by decide) through1177 (by decide)

end term1543

namespace term1549

private def stepPoint : ℕ := point/1549
private def beginState : IntegerCarry := ⟨cutAt point cap/1549+1,0⟩

private def state256 : IntegerCarry := ⟨258,-220⟩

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

private def state768 : IntegerCarry := ⟨850,-1622⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2281,-4360⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1175 : IntegerCarry := ⟨346592,217⟩

private theorem step1175 : IntegerCarry.advance stepPoint Base18.values 151 state1024 = state1175 := by
  decide +kernel

private theorem through1175 : IntegerCarry.advance stepPoint Base18.values 1175 beginState = state1175 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 151 beginState).trans
    (by rw [through1024,step1175])

theorem excluded1549 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1549 = state1175.value :=
  excluded_of_chunks (rounds:=1175) (by decide) through1175 (by decide)

end term1549

namespace term1553

private def stepPoint : ℕ := point/1553
private def beginState : IntegerCarry := ⟨cutAt point cap/1553+1,0⟩

private def state256 : IntegerCarry := ⟨258,-234⟩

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

private def state768 : IntegerCarry := ⟨852,-1641⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2305,-4386⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1173 : IntegerCarry := ⟨345700,195⟩

private theorem step1173 : IntegerCarry.advance stepPoint Base18.values 149 state1024 = state1173 := by
  decide +kernel

private theorem through1173 : IntegerCarry.advance stepPoint Base18.values 1173 beginState = state1173 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 149 beginState).trans
    (by rw [through1024,step1173])

theorem excluded1553 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1553 = state1173.value :=
  excluded_of_chunks (rounds:=1173) (by decide) through1173 (by decide)

end term1553

namespace term1559

private def stepPoint : ℕ := point/1559
private def beginState : IntegerCarry := ⟨cutAt point cap/1559+1,0⟩

private def state256 : IntegerCarry := ⟨258,-223⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-916⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨853,-1626⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2327,-4345⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1171 : IntegerCarry := ⟨344369,206⟩

private theorem step1171 : IntegerCarry.advance stepPoint Base18.values 147 state1024 = state1171 := by
  decide +kernel

private theorem through1171 : IntegerCarry.advance stepPoint Base18.values 1171 beginState = state1171 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 147 beginState).trans
    (by rw [through1024,step1171])

theorem excluded1559 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1559 = state1171.value :=
  excluded_of_chunks (rounds:=1171) (by decide) through1171 (by decide)

end term1559

namespace term1567

private def stepPoint : ℕ := point/1567
private def beginState : IntegerCarry := ⟨cutAt point cap/1567+1,0⟩

private def state256 : IntegerCarry := ⟨258,-220⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-938⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨855,-1625⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2363,-4294⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1168 : IntegerCarry := ⟨342611,201⟩

private theorem step1168 : IntegerCarry.advance stepPoint Base18.values 144 state1024 = state1168 := by
  decide +kernel

private theorem through1168 : IntegerCarry.advance stepPoint Base18.values 1168 beginState = state1168 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 144 beginState).trans
    (by rw [through1024,step1168])

theorem excluded1567 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1567 = state1168.value :=
  excluded_of_chunks (rounds:=1168) (by decide) through1168 (by decide)

end term1567

namespace term1571

private def stepPoint : ℕ := point/1571
private def beginState : IntegerCarry := ⟨cutAt point cap/1571+1,0⟩

private def state256 : IntegerCarry := ⟨258,-222⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-958⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨855,-1623⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2374,-4307⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1167 : IntegerCarry := ⟨341739,194⟩

private theorem step1167 : IntegerCarry.advance stepPoint Base18.values 143 state1024 = state1167 := by
  decide +kernel

private theorem through1167 : IntegerCarry.advance stepPoint Base18.values 1167 beginState = state1167 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 143 beginState).trans
    (by rw [through1024,step1167])

theorem excluded1571 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1571 = state1167.value :=
  excluded_of_chunks (rounds:=1167) (by decide) through1167 (by decide)

end term1571

namespace term1579

private def stepPoint : ℕ := point/1579
private def beginState : IntegerCarry := ⟨cutAt point cap/1579+1,0⟩

private def state256 : IntegerCarry := ⟨258,-258⟩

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

private def state768 : IntegerCarry := ⟨857,-1643⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2412,-4425⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1164 : IntegerCarry := ⟨340007,155⟩

private theorem step1164 : IntegerCarry.advance stepPoint Base18.values 140 state1024 = state1164 := by
  decide +kernel

private theorem through1164 : IntegerCarry.advance stepPoint Base18.values 1164 beginState = state1164 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 140 beginState).trans
    (by rw [through1024,step1164])

theorem excluded1579 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1579 = state1164.value :=
  excluded_of_chunks (rounds:=1164) (by decide) through1164 (by decide)

end term1579

namespace term1583

private def stepPoint : ℕ := point/1583
private def beginState : IntegerCarry := ⟨cutAt point cap/1583+1,0⟩

private def state256 : IntegerCarry := ⟨258,-223⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-987⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨859,-1587⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2440,-4498⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1162 : IntegerCarry := ⟨339148,206⟩

private theorem step1162 : IntegerCarry.advance stepPoint Base18.values 138 state1024 = state1162 := by
  decide +kernel

private theorem through1162 : IntegerCarry.advance stepPoint Base18.values 1162 beginState = state1162 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 138 beginState).trans
    (by rw [through1024,step1162])

theorem excluded1583 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1583 = state1162.value :=
  excluded_of_chunks (rounds:=1162) (by decide) through1162 (by decide)

end term1583

namespace term1597

private def stepPoint : ℕ := point/1597
private def beginState : IntegerCarry := ⟨cutAt point cap/1597+1,0⟩

private def state256 : IntegerCarry := ⟨258,-263⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1056⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨862,-1616⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2509,-4649⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1157 : IntegerCarry := ⟨336175,159⟩

private theorem step1157 : IntegerCarry.advance stepPoint Base18.values 133 state1024 = state1157 := by
  decide +kernel

private theorem through1157 : IntegerCarry.advance stepPoint Base18.values 1157 beginState = state1157 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 133 beginState).trans
    (by rw [through1024,step1157])

theorem excluded1597 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1597 = state1157.value :=
  excluded_of_chunks (rounds:=1157) (by decide) through1157 (by decide)

end term1597

namespace term1601

private def stepPoint : ℕ := point/1601
private def beginState : IntegerCarry := ⟨cutAt point cap/1601+1,0⟩

private def state256 : IntegerCarry := ⟨258,-286⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1091⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨863,-1649⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2522,-4702⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1156 : IntegerCarry := ⟨335335,130⟩

private theorem step1156 : IntegerCarry.advance stepPoint Base18.values 132 state1024 = state1156 := by
  decide +kernel

private theorem through1156 : IntegerCarry.advance stepPoint Base18.values 1156 beginState = state1156 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 132 beginState).trans
    (by rw [through1024,step1156])

theorem excluded1601 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1601 = state1156.value :=
  excluded_of_chunks (rounds:=1156) (by decide) through1156 (by decide)

end term1601

namespace term1607

private def stepPoint : ℕ := point/1607
private def beginState : IntegerCarry := ⟨cutAt point cap/1607+1,0⟩

private def state256 : IntegerCarry := ⟨258,-304⟩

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

private def state768 : IntegerCarry := ⟨866,-1677⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2570,-4855⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1153 : IntegerCarry := ⟨334083,115⟩

private theorem step1153 : IntegerCarry.advance stepPoint Base18.values 129 state1024 = state1153 := by
  decide +kernel

private theorem through1153 : IntegerCarry.advance stepPoint Base18.values 1153 beginState = state1153 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 129 beginState).trans
    (by rw [through1024,step1153])

theorem excluded1607 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1607 = state1153.value :=
  excluded_of_chunks (rounds:=1153) (by decide) through1153 (by decide)

end term1607

namespace term1609

private def stepPoint : ℕ := point/1609
private def beginState : IntegerCarry := ⟨cutAt point cap/1609+1,0⟩

private def state256 : IntegerCarry := ⟨258,-294⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1112⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨865,-1659⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2567,-4841⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1153 : IntegerCarry := ⟨333668,120⟩

private theorem step1153 : IntegerCarry.advance stepPoint Base18.values 129 state1024 = state1153 := by
  decide +kernel

private theorem through1153 : IntegerCarry.advance stepPoint Base18.values 1153 beginState = state1153 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 129 beginState).trans
    (by rw [through1024,step1153])

theorem excluded1609 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1609 = state1153.value :=
  excluded_of_chunks (rounds:=1153) (by decide) through1153 (by decide)

end term1609

namespace term1613

private def stepPoint : ℕ := point/1613
private def beginState : IntegerCarry := ⟨cutAt point cap/1613+1,0⟩

private def state256 : IntegerCarry := ⟨258,-312⟩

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

private def state768 : IntegerCarry := ⟨867,-1690⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2601,-4914⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1151 : IntegerCarry := ⟨332840,98⟩

private theorem step1151 : IntegerCarry.advance stepPoint Base18.values 127 state1024 = state1151 := by
  decide +kernel

private theorem through1151 : IntegerCarry.advance stepPoint Base18.values 1151 beginState = state1151 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 127 beginState).trans
    (by rw [through1024,step1151])

theorem excluded1613 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1613 = state1151.value :=
  excluded_of_chunks (rounds:=1151) (by decide) through1151 (by decide)

end term1613

namespace term1619

private def stepPoint : ℕ := point/1619
private def beginState : IntegerCarry := ⟨cutAt point cap/1619+1,0⟩

private def state256 : IntegerCarry := ⟨258,-271⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1106⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨869,-1652⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2632,-4910⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1149 : IntegerCarry := ⟨331607,143⟩

private theorem step1149 : IntegerCarry.advance stepPoint Base18.values 125 state1024 = state1149 := by
  decide +kernel

private theorem through1149 : IntegerCarry.advance stepPoint Base18.values 1149 beginState = state1149 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 125 beginState).trans
    (by rw [through1024,step1149])

theorem excluded1619 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1619 = state1149.value :=
  excluded_of_chunks (rounds:=1149) (by decide) through1149 (by decide)

end term1619

namespace term1621

private def stepPoint : ℕ := point/1621
private def beginState : IntegerCarry := ⟨cutAt point cap/1621+1,0⟩

private def state256 : IntegerCarry := ⟨258,-298⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1134⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨870,-1676⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2650,-4949⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1148 : IntegerCarry := ⟨331198,118⟩

private theorem step1148 : IntegerCarry.advance stepPoint Base18.values 124 state1024 = state1148 := by
  decide +kernel

private theorem through1148 : IntegerCarry.advance stepPoint Base18.values 1148 beginState = state1148 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 124 beginState).trans
    (by rw [through1024,step1148])

theorem excluded1621 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1621 = state1148.value :=
  excluded_of_chunks (rounds:=1148) (by decide) through1148 (by decide)

end term1621

namespace term1627

private def stepPoint : ℕ := point/1627
private def beginState : IntegerCarry := ⟨cutAt point cap/1627+1,0⟩

private def state256 : IntegerCarry := ⟨258,-336⟩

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

private def state768 : IntegerCarry := ⟨871,-1725⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2683,-5017⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1146 : IntegerCarry := ⟨329976,78⟩

private theorem step1146 : IntegerCarry.advance stepPoint Base18.values 122 state1024 = state1146 := by
  decide +kernel

private theorem through1146 : IntegerCarry.advance stepPoint Base18.values 1146 beginState = state1146 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 122 beginState).trans
    (by rw [through1024,step1146])

theorem excluded1627 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1627 = state1146.value :=
  excluded_of_chunks (rounds:=1146) (by decide) through1146 (by decide)

end term1627

namespace term1637

private def stepPoint : ℕ := point/1637
private def beginState : IntegerCarry := ⟨cutAt point cap/1637+1,0⟩

private def state256 : IntegerCarry := ⟨258,-290⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1136⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨873,-1695⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2734,-5131⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1143 : IntegerCarry := ⟨327961,108⟩

private theorem step1143 : IntegerCarry.advance stepPoint Base18.values 119 state1024 = state1143 := by
  decide +kernel

private theorem through1143 : IntegerCarry.advance stepPoint Base18.values 1143 beginState = state1143 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 119 beginState).trans
    (by rw [through1024,step1143])

theorem excluded1637 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1637 = state1143.value :=
  excluded_of_chunks (rounds:=1143) (by decide) through1143 (by decide)

end term1637

namespace term1657

private def stepPoint : ℕ := point/1657
private def beginState : IntegerCarry := ⟨cutAt point cap/1657+1,0⟩

private def state256 : IntegerCarry := ⟨258,-386⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1234⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨879,-1808⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2868,-5960⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1136 : IntegerCarry := ⟨324002,10⟩

private theorem step1136 : IntegerCarry.advance stepPoint Base18.values 112 state1024 = state1136 := by
  decide +kernel

private theorem through1136 : IntegerCarry.advance stepPoint Base18.values 1136 beginState = state1136 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 112 beginState).trans
    (by rw [through1024,step1136])

theorem excluded1657 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1657 = state1136.value :=
  excluded_of_chunks (rounds:=1136) (by decide) through1136 (by decide)

end term1657

namespace term1663

private def stepPoint : ℕ := point/1663
private def beginState : IntegerCarry := ⟨cutAt point cap/1663+1,0⟩

private def state256 : IntegerCarry := ⟨258,-390⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1225⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨880,-1797⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2909,-6135⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1134 : IntegerCarry := ⟨322833,18⟩

private theorem step1134 : IntegerCarry.advance stepPoint Base18.values 110 state1024 = state1134 := by
  decide +kernel

private theorem through1134 : IntegerCarry.advance stepPoint Base18.values 1134 beginState = state1134 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 110 beginState).trans
    (by rw [through1024,step1134])

theorem excluded1663 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1663 = state1134.value :=
  excluded_of_chunks (rounds:=1134) (by decide) through1134 (by decide)

end term1663

namespace term1667

private def stepPoint : ℕ := point/1667
private def beginState : IntegerCarry := ⟨cutAt point cap/1667+1,0⟩

private def state256 : IntegerCarry := ⟨258,-420⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1266⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨880,-1829⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2928,-6290⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1133 : IntegerCarry := ⟨322059,-19⟩

private theorem step1133 : IntegerCarry.advance stepPoint Base18.values 109 state1024 = state1133 := by
  decide +kernel

private theorem through1133 : IntegerCarry.advance stepPoint Base18.values 1133 beginState = state1133 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 109 beginState).trans
    (by rw [through1024,step1133])

theorem excluded1667 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1667 = state1133.value :=
  excluded_of_chunks (rounds:=1133) (by decide) through1133 (by decide)

end term1667

namespace term1669

private def stepPoint : ℕ := point/1669
private def beginState : IntegerCarry := ⟨cutAt point cap/1669+1,0⟩

private def state256 : IntegerCarry := ⟨258,-436⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1282⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨882,-1842⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2952,-6405⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1132 : IntegerCarry := ⟨321673,-35⟩

private theorem step1132 : IntegerCarry.advance stepPoint Base18.values 108 state1024 = state1132 := by
  decide +kernel

private theorem through1132 : IntegerCarry.advance stepPoint Base18.values 1132 beginState = state1132 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 108 beginState).trans
    (by rw [through1024,step1132])

theorem excluded1669 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1669 = state1132.value :=
  excluded_of_chunks (rounds:=1132) (by decide) through1132 (by decide)

end term1669

namespace term1681

private def stepPoint : ℕ := point/1681
private def beginState : IntegerCarry := ⟨cutAt point cap/1681+1,0⟩

private def state256 : IntegerCarry := ⟨258,-506⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1357⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨885,-1904⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3042,-6735⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1128 : IntegerCarry := ⟨319376,-104⟩

private theorem step1128 : IntegerCarry.advance stepPoint Base18.values 104 state1024 = state1128 := by
  decide +kernel

private theorem through1128 : IntegerCarry.advance stepPoint Base18.values 1128 beginState = state1128 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 104 beginState).trans
    (by rw [through1024,step1128])

theorem excluded1681 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1681 = state1128.value :=
  excluded_of_chunks (rounds:=1128) (by decide) through1128 (by decide)

end term1681

private def cacheWords : ℕ → ℤ
  | 1511 => 246
  | 1523 => 217
  | 1531 => 243
  | 1543 => 202
  | 1549 => 217
  | 1553 => 195
  | 1559 => 206
  | 1567 => 201
  | 1571 => 194
  | 1579 => 155
  | 1583 => 206
  | 1597 => 159
  | 1601 => 130
  | 1607 => 115
  | 1609 => 120
  | 1613 => 98
  | 1619 => 143
  | 1621 => 118
  | 1627 => 78
  | 1637 => 108
  | 1657 => 10
  | 1663 => 18
  | 1667 => -19
  | 1669 => -35
  | 1681 => -104
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1511≤k) (hi : k≤1692) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1511.excluded1511
  · exact ((by decide +kernel : ¬IsPrimePow 1512) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1513) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1514) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1515) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1516) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1517) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1518) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1519) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1520) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1521) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1522) power).elim
  · exact term1523.excluded1523
  · exact ((by decide +kernel : ¬IsPrimePow 1524) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1525) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1526) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1527) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1528) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1529) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1530) power).elim
  · exact term1531.excluded1531
  · exact ((by decide +kernel : ¬IsPrimePow 1532) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1533) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1534) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1535) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1536) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1537) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1538) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1539) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1540) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1541) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1542) power).elim
  · exact term1543.excluded1543
  · exact ((by decide +kernel : ¬IsPrimePow 1544) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1545) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1546) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1547) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1548) power).elim
  · exact term1549.excluded1549
  · exact ((by decide +kernel : ¬IsPrimePow 1550) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1551) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1552) power).elim
  · exact term1553.excluded1553
  · exact ((by decide +kernel : ¬IsPrimePow 1554) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1555) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1556) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1557) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1558) power).elim
  · exact term1559.excluded1559
  · exact ((by decide +kernel : ¬IsPrimePow 1560) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1561) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1562) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1563) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1564) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1565) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1566) power).elim
  · exact term1567.excluded1567
  · exact ((by decide +kernel : ¬IsPrimePow 1568) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1569) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1570) power).elim
  · exact term1571.excluded1571
  · exact ((by decide +kernel : ¬IsPrimePow 1572) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1573) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1574) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1575) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1576) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1577) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1578) power).elim
  · exact term1579.excluded1579
  · exact ((by decide +kernel : ¬IsPrimePow 1580) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1581) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1582) power).elim
  · exact term1583.excluded1583
  · exact ((by decide +kernel : ¬IsPrimePow 1584) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1585) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1586) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1587) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1588) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1589) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1590) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1591) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1592) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1593) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1594) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1595) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1596) power).elim
  · exact term1597.excluded1597
  · exact ((by decide +kernel : ¬IsPrimePow 1598) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1599) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1600) power).elim
  · exact term1601.excluded1601
  · exact ((by decide +kernel : ¬IsPrimePow 1602) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1603) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1604) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1605) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1606) power).elim
  · exact term1607.excluded1607
  · exact ((by decide +kernel : ¬IsPrimePow 1608) power).elim
  · exact term1609.excluded1609
  · exact ((by decide +kernel : ¬IsPrimePow 1610) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1611) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1612) power).elim
  · exact term1613.excluded1613
  · exact ((by decide +kernel : ¬IsPrimePow 1614) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1615) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1616) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1617) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1618) power).elim
  · exact term1619.excluded1619
  · exact ((by decide +kernel : ¬IsPrimePow 1620) power).elim
  · exact term1621.excluded1621
  · exact ((by decide +kernel : ¬IsPrimePow 1622) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1623) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1624) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1625) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1626) power).elim
  · exact term1627.excluded1627
  · exact ((by decide +kernel : ¬IsPrimePow 1628) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1629) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1630) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1631) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1632) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1633) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1634) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1635) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1636) power).elim
  · exact term1637.excluded1637
  · exact ((by decide +kernel : ¬IsPrimePow 1638) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1639) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1640) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1641) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1642) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1643) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1644) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1645) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1646) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1647) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1648) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1649) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1650) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1651) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1652) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1653) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1654) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1655) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1656) power).elim
  · exact term1657.excluded1657
  · exact ((by decide +kernel : ¬IsPrimePow 1658) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1659) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1660) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1661) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1662) power).elim
  · exact term1663.excluded1663
  · exact ((by decide +kernel : ¬IsPrimePow 1664) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1665) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1666) power).elim
  · exact term1667.excluded1667
  · exact ((by decide +kernel : ¬IsPrimePow 1668) power).elim
  · exact term1669.excluded1669
  · exact ((by decide +kernel : ¬IsPrimePow 1670) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1671) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1672) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1673) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1674) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1675) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1676) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1677) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1678) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1679) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1680) power).elim
  · exact term1681.excluded1681
  · exact ((by decide +kernel : ¬IsPrimePow 1682) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1683) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1684) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1685) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1686) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1687) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1688) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1689) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1690) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1691) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1692) power).elim

private def cachedStep := cutSmallCached point cap 1511 1692 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1511) (last:=1692)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1692 : PsiCarry := cutState% cachedStep, 182, small1510

private theorem checked : walk cachedStep 182 small1510 = small1692 := by
  decide +kernel

theorem smallCorrect1692 : SmallCorrect point cap small1692 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 182 smallCorrect1510
  rwa [checked] at exactState

#print axioms smallCorrect1692

end OppermannP2.MobiusChebyshev.Anchor29.Cut
