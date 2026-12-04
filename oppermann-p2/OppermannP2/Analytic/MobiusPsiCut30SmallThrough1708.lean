import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough1582

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1583

private def stepPoint : ℕ := point/1583
private def beginState : IntegerCarry := ⟨cutAt point cap/1583+1,0⟩

private def state256 : IntegerCarry := ⟨259,-625⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-863⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1506⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1093,-2687⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1859,-3839⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨6223,-13464⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1644 : IntegerCarry := ⟨678296,-33⟩

private theorem step1644 : IntegerCarry.advance stepPoint Base18.values 108 state1536 = state1644 := by
  decide +kernel

private theorem through1644 : IntegerCarry.advance stepPoint Base18.values 1644 beginState = state1644 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 108 beginState).trans
    (by rw [through1536,step1644])

theorem excluded1583 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1583 = state1644.value :=
  excluded_of_chunks (rounds:=1644) (by decide) through1644 (by decide)

end term1583

namespace term1597

private def stepPoint : ℕ := point/1597
private def beginState : IntegerCarry := ⟨cutAt point cap/1597+1,0⟩

private def state256 : IntegerCarry := ⟨259,-625⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-876⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1493⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1097,-2711⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1884,-3839⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨6657,-14315⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1636 : IntegerCarry := ⟨672350,-39⟩

private theorem step1636 : IntegerCarry.advance stepPoint Base18.values 100 state1536 = state1636 := by
  decide +kernel

private theorem through1636 : IntegerCarry.advance stepPoint Base18.values 1636 beginState = state1636 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 100 beginState).trans
    (by rw [through1536,step1636])

theorem excluded1597 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1597 = state1636.value :=
  excluded_of_chunks (rounds:=1636) (by decide) through1636 (by decide)

end term1597

namespace term1601

private def stepPoint : ℕ := point/1601
private def beginState : IntegerCarry := ⟨cutAt point cap/1601+1,0⟩

private def state256 : IntegerCarry := ⟨259,-678⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-929⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1535⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1098,-2752⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1890,-3869⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨6775,-14189⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1634 : IntegerCarry := ⟨670670,-87⟩

private theorem step1634 : IntegerCarry.advance stepPoint Base18.values 98 state1536 = state1634 := by
  decide +kernel

private theorem through1634 : IntegerCarry.advance stepPoint Base18.values 1634 beginState = state1634 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 98 beginState).trans
    (by rw [through1536,step1634])

theorem excluded1601 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1601 = state1634.value :=
  excluded_of_chunks (rounds:=1634) (by decide) through1634 (by decide)

end term1601

namespace term1607

private def stepPoint : ℕ := point/1607
private def beginState : IntegerCarry := ⟨cutAt point cap/1607+1,0⟩

private def state256 : IntegerCarry := ⟨259,-658⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-921⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1527⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1099,-2741⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1899,-3852⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨6961,-13851⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1631 : IntegerCarry := ⟨668166,-79⟩

private theorem step1631 : IntegerCarry.advance stepPoint Base18.values 95 state1536 = state1631 := by
  decide +kernel

private theorem through1631 : IntegerCarry.advance stepPoint Base18.values 1631 beginState = state1631 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 95 beginState).trans
    (by rw [through1536,step1631])

theorem excluded1607 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1607 = state1631.value :=
  excluded_of_chunks (rounds:=1631) (by decide) through1631 (by decide)

end term1607

namespace term1609

private def stepPoint : ℕ := point/1609
private def beginState : IntegerCarry := ⟨cutAt point cap/1609+1,0⟩

private def state256 : IntegerCarry := ⟨259,-656⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-922⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1535⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1100,-2747⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1902,-3852⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨7025,-13697⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1630 : IntegerCarry := ⟨667335,-92⟩

private theorem step1630 : IntegerCarry.advance stepPoint Base18.values 94 state1536 = state1630 := by
  decide +kernel

private theorem through1630 : IntegerCarry.advance stepPoint Base18.values 1630 beginState = state1630 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 94 beginState).trans
    (by rw [through1536,step1630])

theorem excluded1609 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1609 = state1630.value :=
  excluded_of_chunks (rounds:=1630) (by decide) through1630 (by decide)

end term1609

namespace term1613

private def stepPoint : ℕ := point/1613
private def beginState : IntegerCarry := ⟨cutAt point cap/1613+1,0⟩

private def state256 : IntegerCarry := ⟨259,-640⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-914⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1525⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1101,-2723⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1908,-3814⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨7158,-13570⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1628 : IntegerCarry := ⟨665680,-71⟩

private theorem step1628 : IntegerCarry.advance stepPoint Base18.values 92 state1536 = state1628 := by
  decide +kernel

private theorem through1628 : IntegerCarry.advance stepPoint Base18.values 1628 beginState = state1628 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 92 beginState).trans
    (by rw [through1536,step1628])

theorem excluded1613 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1613 = state1628.value :=
  excluded_of_chunks (rounds:=1628) (by decide) through1628 (by decide)

end term1613

namespace term1619

private def stepPoint : ℕ := point/1619
private def beginState : IntegerCarry := ⟨cutAt point cap/1619+1,0⟩

private def state256 : IntegerCarry := ⟨259,-629⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-897⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1512⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1102,-2693⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1917,-3752⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨7370,-13829⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1625 : IntegerCarry := ⟨663213,-60⟩

private theorem step1625 : IntegerCarry.advance stepPoint Base18.values 89 state1536 = state1625 := by
  decide +kernel

private theorem through1625 : IntegerCarry.advance stepPoint Base18.values 1625 beginState = state1625 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 89 beginState).trans
    (by rw [through1536,step1625])

theorem excluded1619 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1619 = state1625.value :=
  excluded_of_chunks (rounds:=1625) (by decide) through1625 (by decide)

end term1619

namespace term1621

private def stepPoint : ℕ := point/1621
private def beginState : IntegerCarry := ⟨cutAt point cap/1621+1,0⟩

private def state256 : IntegerCarry := ⟨259,-621⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-891⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1519⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1103,-2686⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1920,-3737⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨7443,-13979⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1624 : IntegerCarry := ⟨662395,-66⟩

private theorem step1624 : IntegerCarry.advance stepPoint Base18.values 88 state1536 = state1624 := by
  decide +kernel

private theorem through1624 : IntegerCarry.advance stepPoint Base18.values 1624 beginState = state1624 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 88 beginState).trans
    (by rw [through1536,step1624])

theorem excluded1621 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1621 = state1624.value :=
  excluded_of_chunks (rounds:=1624) (by decide) through1624 (by decide)

end term1621

namespace term1627

private def stepPoint : ℕ := point/1627
private def beginState : IntegerCarry := ⟨cutAt point cap/1627+1,0⟩

private def state256 : IntegerCarry := ⟨259,-641⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-900⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1520⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1104,-2661⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1930,-3689⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨7674,-14292⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1621 : IntegerCarry := ⟨659952,-80⟩

private theorem step1621 : IntegerCarry.advance stepPoint Base18.values 85 state1536 = state1621 := by
  decide +kernel

private theorem through1621 : IntegerCarry.advance stepPoint Base18.values 1621 beginState = state1621 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 85 beginState).trans
    (by rw [through1536,step1621])

theorem excluded1627 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1627 = state1621.value :=
  excluded_of_chunks (rounds:=1621) (by decide) through1621 (by decide)

end term1627

namespace term1637

private def stepPoint : ℕ := point/1637
private def beginState : IntegerCarry := ⟨cutAt point cap/1637+1,0⟩

private def state256 : IntegerCarry := ⟨259,-593⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-848⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1471⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1107,-2548⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1947,-3573⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨8098,-15859⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1616 : IntegerCarry := ⟨655921,-39⟩

private theorem step1616 : IntegerCarry.advance stepPoint Base18.values 80 state1536 = state1616 := by
  decide +kernel

private theorem through1616 : IntegerCarry.advance stepPoint Base18.values 1616 beginState = state1616 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 80 beginState).trans
    (by rw [through1536,step1616])

theorem excluded1637 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1637 = state1616.value :=
  excluded_of_chunks (rounds:=1616) (by decide) through1616 (by decide)

end term1637

namespace term1657

private def stepPoint : ℕ := point/1657
private def beginState : IntegerCarry := ⟨cutAt point cap/1657+1,0⟩

private def state256 : IntegerCarry := ⟨259,-642⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-879⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1508⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1112,-2444⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1982,-3550⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨9127,-19305⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1606 : IntegerCarry := ⟨648004,-82⟩

private theorem step1606 : IntegerCarry.advance stepPoint Base18.values 70 state1536 = state1606 := by
  decide +kernel

private theorem through1606 : IntegerCarry.advance stepPoint Base18.values 1606 beginState = state1606 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 70 beginState).trans
    (by rw [through1536,step1606])

theorem excluded1657 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1657 = state1606.value :=
  excluded_of_chunks (rounds:=1606) (by decide) through1606 (by decide)

end term1657

namespace term1663

private def stepPoint : ℕ := point/1663
private def beginState : IntegerCarry := ⟨cutAt point cap/1663+1,0⟩

private def state256 : IntegerCarry := ⟨259,-643⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-890⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1518⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1112,-2416⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1987,-3570⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨9358,-19633⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1604 : IntegerCarry := ⟨645666,-82⟩

private theorem step1604 : IntegerCarry.advance stepPoint Base18.values 68 state1536 = state1604 := by
  decide +kernel

private theorem through1604 : IntegerCarry.advance stepPoint Base18.values 1604 beginState = state1604 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 68 beginState).trans
    (by rw [through1536,step1604])

theorem excluded1663 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1663 = state1604.value :=
  excluded_of_chunks (rounds:=1604) (by decide) through1604 (by decide)

end term1663

namespace term1667

private def stepPoint : ℕ := point/1667
private def beginState : IntegerCarry := ⟨cutAt point cap/1667+1,0⟩

private def state256 : IntegerCarry := ⟨259,-666⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-906⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1543⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1113,-2419⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1995,-3625⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨9614,-20169⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1602 : IntegerCarry := ⟨644117,-112⟩

private theorem step1602 : IntegerCarry.advance stepPoint Base18.values 66 state1536 = state1602 := by
  decide +kernel

private theorem through1602 : IntegerCarry.advance stepPoint Base18.values 1602 beginState = state1602 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 66 beginState).trans
    (by rw [through1536,step1602])

theorem excluded1667 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1667 = state1602.value :=
  excluded_of_chunks (rounds:=1602) (by decide) through1602 (by decide)

end term1667

namespace term1669

private def stepPoint : ℕ := point/1669
private def beginState : IntegerCarry := ⟨cutAt point cap/1669+1,0⟩

private def state256 : IntegerCarry := ⟨259,-678⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-916⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1557⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1114,-2420⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1998,-3656⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨9748,-20305⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1601 : IntegerCarry := ⟨643345,-124⟩

private theorem step1601 : IntegerCarry.advance stepPoint Base18.values 65 state1536 = state1601 := by
  decide +kernel

private theorem through1601 : IntegerCarry.advance stepPoint Base18.values 1601 beginState = state1601 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 65 beginState).trans
    (by rw [through1536,step1601])

theorem excluded1669 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1669 = state1601.value :=
  excluded_of_chunks (rounds:=1601) (by decide) through1601 (by decide)

end term1669

namespace term1681

private def stepPoint : ℕ := point/1681
private def beginState : IntegerCarry := ⟨cutAt point cap/1681+1,0⟩

private def state256 : IntegerCarry := ⟨259,-647⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-873⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1518⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1117,-2313⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2022,-3739⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨10646,-21107⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1595 : IntegerCarry := ⟨638752,-81⟩

private theorem step1595 : IntegerCarry.advance stepPoint Base18.values 59 state1536 = state1595 := by
  decide +kernel

private theorem through1595 : IntegerCarry.advance stepPoint Base18.values 1595 beginState = state1595 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 59 beginState).trans
    (by rw [through1536,step1595])

theorem excluded1681 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1681 = state1595.value :=
  excluded_of_chunks (rounds:=1595) (by decide) through1595 (by decide)

end term1681

namespace term1693

private def stepPoint : ℕ := point/1693
private def beginState : IntegerCarry := ⟨cutAt point cap/1693+1,0⟩

private def state256 : IntegerCarry := ⟨259,-689⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-905⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1543⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1121,-2244⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2046,-3845⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨11745,-22794⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1589 : IntegerCarry := ⟨634225,-98⟩

private theorem step1589 : IntegerCarry.advance stepPoint Base18.values 53 state1536 = state1589 := by
  decide +kernel

private theorem through1589 : IntegerCarry.advance stepPoint Base18.values 1589 beginState = state1589 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 53 beginState).trans
    (by rw [through1536,step1589])

theorem excluded1693 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1693 = state1589.value :=
  excluded_of_chunks (rounds:=1589) (by decide) through1589 (by decide)

end term1693

namespace term1697

private def stepPoint : ℕ := point/1697
private def beginState : IntegerCarry := ⟨cutAt point cap/1697+1,0⟩

private def state256 : IntegerCarry := ⟨259,-673⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-879⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1504⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1122,-2198⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2055,-3832⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨12168,-23836⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1587 : IntegerCarry := ⟨632730,-73⟩

private theorem step1587 : IntegerCarry.advance stepPoint Base18.values 51 state1536 = state1587 := by
  decide +kernel

private theorem through1587 : IntegerCarry.advance stepPoint Base18.values 1587 beginState = state1587 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 51 beginState).trans
    (by rw [through1536,step1587])

theorem excluded1697 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1697 = state1587.value :=
  excluded_of_chunks (rounds:=1587) (by decide) through1587 (by decide)

end term1697

namespace term1699

private def stepPoint : ℕ := point/1699
private def beginState : IntegerCarry := ⟨cutAt point cap/1699+1,0⟩

private def state256 : IntegerCarry := ⟨259,-685⟩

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

private def state768 : IntegerCarry := ⟨771,-1526⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1123,-2210⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2059,-3866⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨12392,-24312⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1586 : IntegerCarry := ⟨631985,-101⟩

private theorem step1586 : IntegerCarry.advance stepPoint Base18.values 50 state1536 = state1586 := by
  decide +kernel

private theorem through1586 : IntegerCarry.advance stepPoint Base18.values 1586 beginState = state1586 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 50 beginState).trans
    (by rw [through1536,step1586])

theorem excluded1699 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1699 = state1586.value :=
  excluded_of_chunks (rounds:=1586) (by decide) through1586 (by decide)

end term1699

private def cacheWords : ℕ → ℤ
  | 1583 => -33
  | 1597 => -39
  | 1601 => -87
  | 1607 => -79
  | 1609 => -92
  | 1613 => -71
  | 1619 => -60
  | 1621 => -66
  | 1627 => -80
  | 1637 => -39
  | 1657 => -82
  | 1663 => -82
  | 1667 => -112
  | 1669 => -124
  | 1681 => -81
  | 1693 => -98
  | 1697 => -73
  | 1699 => -101
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1583≤k) (hi : k≤1708) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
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

private def cachedStep := cutSmallCached point cap 1583 1708 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1583) (last:=1708)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1708 : PsiCarry := cutState% cachedStep, 126, small1582

private theorem checked : walk cachedStep 126 small1582 = small1708 := by
  decide +kernel

theorem smallCorrect1708 : SmallCorrect point cap small1708 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 126 smallCorrect1582
  rwa [checked] at exactState

#print axioms smallCorrect1708

end OppermannP2.MobiusChebyshev.Anchor30.Cut
