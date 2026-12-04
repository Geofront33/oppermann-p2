import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough1708

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1709

private def stepPoint : ℕ := point/1709
private def beginState : IntegerCarry := ⟨cutAt point cap/1709+1,0⟩

private def state256 : IntegerCarry := ⟨259,-680⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-882⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1484⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1124,-2132⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2074,-3857⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨13368,-27283⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1582 : IntegerCarry := ⟨628287,-68⟩

private theorem step1582 : IntegerCarry.advance stepPoint Base18.values 46 state1536 = state1582 := by
  decide +kernel

private theorem through1582 : IntegerCarry.advance stepPoint Base18.values 1582 beginState = state1582 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 46 beginState).trans
    (by rw [through1536,step1582])

theorem excluded1709 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1709 = state1582.value :=
  excluded_of_chunks (rounds:=1582) (by decide) through1582 (by decide)

end term1709

namespace term1721

private def stepPoint : ℕ := point/1721
private def beginState : IntegerCarry := ⟨cutAt point cap/1721+1,0⟩

private def state256 : IntegerCarry := ⟨259,-622⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-810⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1397⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1129,-1987⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2101,-3967⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨15218,-31497⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1576 : IntegerCarry := ⟨623906,0⟩

private theorem step1576 : IntegerCarry.advance stepPoint Base18.values 40 state1536 = state1576 := by
  decide +kernel

private theorem through1576 : IntegerCarry.advance stepPoint Base18.values 1576 beginState = state1576 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 40 beginState).trans
    (by rw [through1536,step1576])

theorem excluded1721 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1721 = state1576.value :=
  excluded_of_chunks (rounds:=1576) (by decide) through1576 (by decide)

end term1721

namespace term1723

private def stepPoint : ℕ := point/1723
private def beginState : IntegerCarry := ⟨cutAt point cap/1723+1,0⟩

private def state256 : IntegerCarry := ⟨259,-618⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-796⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1391⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1129,-1976⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2106,-4007⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨15580,-31451⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1575 : IntegerCarry := ⟨623182,10⟩

private theorem step1575 : IntegerCarry.advance stepPoint Base18.values 39 state1536 = state1575 := by
  decide +kernel

private theorem through1575 : IntegerCarry.advance stepPoint Base18.values 1575 beginState = state1575 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 39 beginState).trans
    (by rw [through1536,step1575])

theorem excluded1723 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1723 = state1575.value :=
  excluded_of_chunks (rounds:=1575) (by decide) through1575 (by decide)

end term1723

namespace term1733

private def stepPoint : ℕ := point/1733
private def beginState : IntegerCarry := ⟨cutAt point cap/1733+1,0⟩

private def state256 : IntegerCarry := ⟨259,-584⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-752⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1320⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1131,-1885⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2122,-4146⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨17211,-32988⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1571 : IntegerCarry := ⟨619586,56⟩

private theorem step1571 : IntegerCarry.advance stepPoint Base18.values 35 state1536 = state1571 := by
  decide +kernel

private theorem through1571 : IntegerCarry.advance stepPoint Base18.values 1571 beginState = state1571 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 35 beginState).trans
    (by rw [through1536,step1571])

theorem excluded1733 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1733 = state1571.value :=
  excluded_of_chunks (rounds:=1571) (by decide) through1571 (by decide)

end term1733

namespace term1741

private def stepPoint : ℕ := point/1741
private def beginState : IntegerCarry := ⟨cutAt point cap/1741+1,0⟩

private def state256 : IntegerCarry := ⟨259,-625⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-773⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1328⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1134,-1871⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2142,-4365⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨19274,-38369⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1567 : IntegerCarry := ⟨616739,35⟩

private theorem step1567 : IntegerCarry.advance stepPoint Base18.values 31 state1536 = state1567 := by
  decide +kernel

private theorem through1567 : IntegerCarry.advance stepPoint Base18.values 1567 beginState = state1567 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 31 beginState).trans
    (by rw [through1536,step1567])

theorem excluded1741 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1741 = state1567.value :=
  excluded_of_chunks (rounds:=1567) (by decide) through1567 (by decide)

end term1741

namespace term1747

private def stepPoint : ℕ := point/1747
private def beginState : IntegerCarry := ⟨cutAt point cap/1747+1,0⟩

private def state256 : IntegerCarry := ⟨259,-599⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-772⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1312⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1137,-1847⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2157,-4502⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨21194,-44096⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1564 : IntegerCarry := ⟨614621,48⟩

private theorem step1564 : IntegerCarry.advance stepPoint Base18.values 28 state1536 = state1564 := by
  decide +kernel

private theorem through1564 : IntegerCarry.advance stepPoint Base18.values 1564 beginState = state1564 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 28 beginState).trans
    (by rw [through1536,step1564])

theorem excluded1747 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1747 = state1564.value :=
  excluded_of_chunks (rounds:=1564) (by decide) through1564 (by decide)

end term1747

namespace term1753

private def stepPoint : ℕ := point/1753
private def beginState : IntegerCarry := ⟨cutAt point cap/1753+1,0⟩

private def state256 : IntegerCarry := ⟨259,-600⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-769⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1311⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1137,-1836⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2165,-4579⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨22686,-45510⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1562 : IntegerCarry := ⟨612517,47⟩

private theorem step1562 : IntegerCarry.advance stepPoint Base18.values 26 state1536 = state1562 := by
  decide +kernel

private theorem through1562 : IntegerCarry.advance stepPoint Base18.values 1562 beginState = state1562 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 26 beginState).trans
    (by rw [through1536,step1562])

theorem excluded1753 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1753 = state1562.value :=
  excluded_of_chunks (rounds:=1562) (by decide) through1562 (by decide)

end term1753

namespace term1759

private def stepPoint : ℕ := point/1759
private def beginState : IntegerCarry := ⟨cutAt point cap/1759+1,0⟩

private def state256 : IntegerCarry := ⟨259,-618⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-816⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1335⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1139,-1855⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2181,-4678⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨25435,-50161⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1559 : IntegerCarry := ⟨610428,24⟩

private theorem step1559 : IntegerCarry.advance stepPoint Base18.values 23 state1536 = state1559 := by
  decide +kernel

private theorem through1559 : IntegerCarry.advance stepPoint Base18.values 1559 beginState = state1559 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 23 beginState).trans
    (by rw [through1536,step1559])

theorem excluded1759 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1759 = state1559.value :=
  excluded_of_chunks (rounds:=1559) (by decide) through1559 (by decide)

end term1759

namespace term1777

private def stepPoint : ℕ := point/1777
private def beginState : IntegerCarry := ⟨cutAt point cap/1777+1,0⟩

private def state256 : IntegerCarry := ⟨259,-595⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-781⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1271⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1145,-1811⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2222,-4793⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨37766,-74399⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1551 : IntegerCarry := ⟨604245,68⟩

private theorem step1551 : IntegerCarry.advance stepPoint Base18.values 15 state1536 = state1551 := by
  decide +kernel

private theorem through1551 : IntegerCarry.advance stepPoint Base18.values 1551 beginState = state1551 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 15 beginState).trans
    (by rw [through1536,step1551])

theorem excluded1777 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1777 = state1551.value :=
  excluded_of_chunks (rounds:=1551) (by decide) through1551 (by decide)

end term1777

namespace term1783

private def stepPoint : ℕ := point/1783
private def beginState : IntegerCarry := ⟨cutAt point cap/1783+1,0⟩

private def state256 : IntegerCarry := ⟨259,-608⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-836⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1317⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1145,-1861⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2231,-4857⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨43016,-82432⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1549 : IntegerCarry := ⟨602211,30⟩

private theorem step1549 : IntegerCarry.advance stepPoint Base18.values 13 state1536 = state1549 := by
  decide +kernel

private theorem through1549 : IntegerCarry.advance stepPoint Base18.values 1549 beginState = state1549 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 13 beginState).trans
    (by rw [through1536,step1549])

theorem excluded1783 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1783 = state1549.value :=
  excluded_of_chunks (rounds:=1549) (by decide) through1549 (by decide)

end term1783

namespace term1787

private def stepPoint : ℕ := point/1787
private def beginState : IntegerCarry := ⟨cutAt point cap/1787+1,0⟩

private def state256 : IntegerCarry := ⟨259,-634⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-860⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1333⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1147,-1882⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2243,-4892⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨50072,-99881⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1547 : IntegerCarry := ⟨600863,2⟩

private theorem step1547 : IntegerCarry.advance stepPoint Base18.values 11 state1536 = state1547 := by
  decide +kernel

private theorem through1547 : IntegerCarry.advance stepPoint Base18.values 1547 beginState = state1547 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 11 beginState).trans
    (by rw [through1536,step1547])

theorem excluded1787 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1787 = state1547.value :=
  excluded_of_chunks (rounds:=1547) (by decide) through1547 (by decide)

end term1787

namespace term1789

private def stepPoint : ℕ := point/1789
private def beginState : IntegerCarry := ⟨cutAt point cap/1789+1,0⟩

private def state256 : IntegerCarry := ⟨259,-622⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-858⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1332⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1148,-1884⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2248,-4887⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨54563,-108858⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1546 : IntegerCarry := ⟨600192,8⟩

private theorem step1546 : IntegerCarry.advance stepPoint Base18.values 10 state1536 = state1546 := by
  decide +kernel

private theorem through1546 : IntegerCarry.advance stepPoint Base18.values 1546 beginState = state1546 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 10 beginState).trans
    (by rw [through1536,step1546])

theorem excluded1789 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1789 = state1546.value :=
  excluded_of_chunks (rounds:=1546) (by decide) through1546 (by decide)

end term1789

namespace term1801

private def stepPoint : ℕ := point/1801
private def beginState : IntegerCarry := ⟨cutAt point cap/1801+1,0⟩

private def state256 : IntegerCarry := ⟨259,-621⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-862⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1320⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1151,-1874⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2276,-4913⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨99366,-178836⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1541 : IntegerCarry := ⟨596193,22⟩

private theorem step1541 : IntegerCarry.advance stepPoint Base18.values 5 state1536 = state1541 := by
  decide +kernel

private theorem through1541 : IntegerCarry.advance stepPoint Base18.values 1541 beginState = state1541 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 5 beginState).trans
    (by rw [through1536,step1541])

theorem excluded1801 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1801 = state1541.value :=
  excluded_of_chunks (rounds:=1541) (by decide) through1541 (by decide)

end term1801

namespace term1811

private def stepPoint : ℕ := point/1811
private def beginState : IntegerCarry := ⟨cutAt point cap/1811+1,0⟩

private def state256 : IntegerCarry := ⟨259,-634⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-883⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1344⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1156,-1909⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2308,-5001⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨592900,2⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

theorem excluded1811 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1811 = state1536.value :=
  excluded_of_chunks (rounds:=1536) (by decide) through1536 (by decide)

end term1811

namespace term1823

private def stepPoint : ℕ := point/1823
private def beginState : IntegerCarry := ⟨cutAt point cap/1823+1,0⟩

private def state256 : IntegerCarry := ⟨259,-575⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-843⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1289⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1160,-1906⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2338,-4964⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1531 : IntegerCarry := ⟨588998,56⟩

private theorem step1531 : IntegerCarry.advance stepPoint Base18.values 251 state1280 = state1531 := by
  decide +kernel

private theorem through1531 : IntegerCarry.advance stepPoint Base18.values 1531 beginState = state1531 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 251 beginState).trans
    (by rw [through1280,step1531])

theorem excluded1823 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1823 = state1531.value :=
  excluded_of_chunks (rounds:=1531) (by decide) through1531 (by decide)

end term1823

namespace term1831

private def stepPoint : ℕ := point/1831
private def beginState : IntegerCarry := ⟨cutAt point cap/1831+1,0⟩

private def state256 : IntegerCarry := ⟨259,-615⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-907⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1347⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1162,-1974⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2356,-5026⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1528 : IntegerCarry := ⟨586424,5⟩

private theorem step1528 : IntegerCarry.advance stepPoint Base18.values 248 state1280 = state1528 := by
  decide +kernel

private theorem through1528 : IntegerCarry.advance stepPoint Base18.values 1528 beginState = state1528 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 248 beginState).trans
    (by rw [through1280,step1528])

theorem excluded1831 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1831 = state1528.value :=
  excluded_of_chunks (rounds:=1528) (by decide) through1528 (by decide)

end term1831

namespace term1847

private def stepPoint : ℕ := point/1847
private def beginState : IntegerCarry := ⟨cutAt point cap/1847+1,0⟩

private def state256 : IntegerCarry := ⟨259,-624⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-991⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1392⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1168,-2075⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2403,-5163⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1521 : IntegerCarry := ⟨581344,-27⟩

private theorem step1521 : IntegerCarry.advance stepPoint Base18.values 241 state1280 = state1521 := by
  decide +kernel

private theorem through1521 : IntegerCarry.advance stepPoint Base18.values 1521 beginState = state1521 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 241 beginState).trans
    (by rw [through1280,step1521])

theorem excluded1847 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1847 = state1521.value :=
  excluded_of_chunks (rounds:=1521) (by decide) through1521 (by decide)

end term1847

namespace term1849

private def stepPoint : ℕ := point/1849
private def beginState : IntegerCarry := ⟨cutAt point cap/1849+1,0⟩

private def state256 : IntegerCarry := ⟨259,-644⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1016⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1411⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1167,-2099⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2400,-5179⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1521 : IntegerCarry := ⟨580715,-49⟩

private theorem step1521 : IntegerCarry.advance stepPoint Base18.values 241 state1280 = state1521 := by
  decide +kernel

private theorem through1521 : IntegerCarry.advance stepPoint Base18.values 1521 beginState = state1521 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 241 beginState).trans
    (by rw [through1280,step1521])

theorem excluded1849 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1849 = state1521.value :=
  excluded_of_chunks (rounds:=1521) (by decide) through1521 (by decide)

end term1849

namespace term1861

private def stepPoint : ℕ := point/1861
private def beginState : IntegerCarry := ⟨cutAt point cap/1861+1,0⟩

private def state256 : IntegerCarry := ⟨259,-624⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1037⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1401⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1171,-2117⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2435,-5163⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1516 : IntegerCarry := ⟨576971,-39⟩

private theorem step1516 : IntegerCarry.advance stepPoint Base18.values 236 state1280 = state1516 := by
  decide +kernel

private theorem through1516 : IntegerCarry.advance stepPoint Base18.values 1516 beginState = state1516 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 236 beginState).trans
    (by rw [through1280,step1516])

theorem excluded1861 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1861 = state1516.value :=
  excluded_of_chunks (rounds:=1516) (by decide) through1516 (by decide)

end term1861

private def cacheWords : ℕ → ℤ
  | 1709 => -68
  | 1721 => 0
  | 1723 => 10
  | 1733 => 56
  | 1741 => 35
  | 1747 => 48
  | 1753 => 47
  | 1759 => 24
  | 1777 => 68
  | 1783 => 30
  | 1787 => 2
  | 1789 => 8
  | 1801 => 22
  | 1811 => 2
  | 1823 => 56
  | 1831 => 5
  | 1847 => -27
  | 1849 => -49
  | 1861 => -39
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1709≤k) (hi : k≤1866) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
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

private def cachedStep := cutSmallCached point cap 1709 1866 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1709) (last:=1866)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1866 : PsiCarry := cutState% cachedStep, 158, small1708

private theorem checked : walk cachedStep 158 small1708 = small1866 := by
  decide +kernel

theorem smallCorrect1866 : SmallCorrect point cap small1866 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 158 smallCorrect1708
  rwa [checked] at exactState

#print axioms smallCorrect1866

end OppermannP2.MobiusChebyshev.Anchor30.Cut
