import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough682

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term683

private def stepPoint : ℕ := point/683
private def beginState : IntegerCarry := ⟨cutAt point cap/683+1,0⟩

private def state256 : IntegerCarry := ⟨259,-257⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1326⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1902⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1053,-1873⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1601,-2875⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3345,-6988⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1770 : IntegerCarry := ⟨786049,-3⟩

private theorem step1770 : IntegerCarry.advance stepPoint Base18.values 234 state1536 = state1770 := by
  decide +kernel

private theorem through1770 : IntegerCarry.advance stepPoint Base18.values 1770 beginState = state1770 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 234 beginState).trans
    (by rw [through1536,step1770])

theorem excluded683 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 683 = state1770.value :=
  excluded_of_chunks (rounds:=1770) (by decide) through1770 (by decide)

end term683

namespace term691

private def stepPoint : ℕ := point/691
private def beginState : IntegerCarry := ⟨cutAt point cap/691+1,0⟩

private def state256 : IntegerCarry := ⟨259,-377⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1434⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1998⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1056,-2014⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1619,-3129⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3469,-6763⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1759 : IntegerCarry := ⟨776948,-121⟩

private theorem step1759 : IntegerCarry.advance stepPoint Base18.values 223 state1536 = state1759 := by
  decide +kernel

private theorem through1759 : IntegerCarry.advance stepPoint Base18.values 1759 beginState = state1759 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 223 beginState).trans
    (by rw [through1536,step1759])

theorem excluded691 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 691 = state1759.value :=
  excluded_of_chunks (rounds:=1759) (by decide) through1759 (by decide)

end term691

namespace term701

private def stepPoint : ℕ := point/701
private def beginState : IntegerCarry := ⟨cutAt point cap/701+1,0⟩

private def state256 : IntegerCarry := ⟨259,-355⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1363⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1906⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1058,-1967⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1637,-3280⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3613,-6233⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1747 : IntegerCarry := ⟨765865,-62⟩

private theorem step1747 : IntegerCarry.advance stepPoint Base18.values 211 state1536 = state1747 := by
  decide +kernel

private theorem through1747 : IntegerCarry.advance stepPoint Base18.values 1747 beginState = state1747 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 211 beginState).trans
    (by rw [through1536,step1747])

theorem excluded701 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 701 = state1747.value :=
  excluded_of_chunks (rounds:=1747) (by decide) through1747 (by decide)

end term701

namespace term709

private def stepPoint : ℕ := point/709
private def beginState : IntegerCarry := ⟨cutAt point cap/709+1,0⟩

private def state256 : IntegerCarry := ⟨259,-431⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1357⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1901⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1061,-2019⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1654,-3481⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3749,-6807⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1737 : IntegerCarry := ⟨757223,-98⟩

private theorem step1737 : IntegerCarry.advance stepPoint Base18.values 201 state1536 = state1737 := by
  decide +kernel

private theorem through1737 : IntegerCarry.advance stepPoint Base18.values 1737 beginState = state1737 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 201 beginState).trans
    (by rw [through1536,step1737])

theorem excluded709 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 709 = state1737.value :=
  excluded_of_chunks (rounds:=1737) (by decide) through1737 (by decide)

end term709

namespace term719

private def stepPoint : ℕ := point/719
private def beginState : IntegerCarry := ⟨cutAt point cap/719+1,0⟩

private def state256 : IntegerCarry := ⟨259,-526⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1358⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1874⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1064,-2085⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1675,-3714⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3930,-8176⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1725 : IntegerCarry := ⟨746692,-125⟩

private theorem step1725 : IntegerCarry.advance stepPoint Base18.values 189 state1536 = state1725 := by
  decide +kernel

private theorem through1725 : IntegerCarry.advance stepPoint Base18.values 1725 beginState = state1725 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 189 beginState).trans
    (by rw [through1536,step1725])

theorem excluded719 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 719 = state1725.value :=
  excluded_of_chunks (rounds:=1725) (by decide) through1725 (by decide)

end term719

namespace term727

private def stepPoint : ℕ := point/727
private def beginState : IntegerCarry := ⟨cutAt point cap/727+1,0⟩

private def state256 : IntegerCarry := ⟨259,-404⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1129⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1641⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1068,-1983⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1694,-3758⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4103,-8675⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1715 : IntegerCarry := ⟨738475,63⟩

private theorem step1715 : IntegerCarry.advance stepPoint Base18.values 179 state1536 = state1715 := by
  decide +kernel

private theorem through1715 : IntegerCarry.advance stepPoint Base18.values 1715 beginState = state1715 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 179 beginState).trans
    (by rw [through1536,step1715])

theorem excluded727 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 727 = state1715.value :=
  excluded_of_chunks (rounds:=1715) (by decide) through1715 (by decide)

end term727

namespace term729

private def stepPoint : ℕ := point/729
private def beginState : IntegerCarry := ⟨cutAt point cap/729+1,0⟩

private def state256 : IntegerCarry := ⟨259,-423⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1123⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1641⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1068,-2005⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1697,-3796⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4138,-8770⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1713 : IntegerCarry := ⟨736449,62⟩

private theorem step1713 : IntegerCarry.advance stepPoint Base18.values 177 state1536 = state1713 := by
  decide +kernel

private theorem through1713 : IntegerCarry.advance stepPoint Base18.values 1713 beginState = state1713 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 177 beginState).trans
    (by rw [through1536,step1713])

theorem excluded729 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 729 = state1713.value :=
  excluded_of_chunks (rounds:=1713) (by decide) through1713 (by decide)

end term729

namespace term733

private def stepPoint : ℕ := point/733
private def beginState : IntegerCarry := ⟨cutAt point cap/733+1,0⟩

private def state256 : IntegerCarry := ⟨259,-387⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1029⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1566⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1070,-2029⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1708,-3776⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4234,-9098⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1708 : IntegerCarry := ⟨732430,108⟩

private theorem step1708 : IntegerCarry.advance stepPoint Base18.values 172 state1536 = state1708 := by
  decide +kernel

private theorem through1708 : IntegerCarry.advance stepPoint Base18.values 1708 beginState = state1708 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 172 beginState).trans
    (by rw [through1536,step1708])

theorem excluded733 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 733 = state1708.value :=
  excluded_of_chunks (rounds:=1708) (by decide) through1708 (by decide)

end term733

namespace term739

private def stepPoint : ℕ := point/739
private def beginState : IntegerCarry := ⟨cutAt point cap/739+1,0⟩

private def state256 : IntegerCarry := ⟨259,-422⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-973⟩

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

private def state1024 : IntegerCarry := ⟨1072,-2137⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1722,-3756⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4377,-9256⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1701 : IntegerCarry := ⟨726483,103⟩

private theorem step1701 : IntegerCarry.advance stepPoint Base18.values 165 state1536 = state1701 := by
  decide +kernel

private theorem through1701 : IntegerCarry.advance stepPoint Base18.values 1701 beginState = state1701 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 165 beginState).trans
    (by rw [through1536,step1701])

theorem excluded739 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 739 = state1701.value :=
  excluded_of_chunks (rounds:=1701) (by decide) through1701 (by decide)

end term739

namespace term743

private def stepPoint : ℕ := point/743
private def beginState : IntegerCarry := ⟨cutAt point cap/743+1,0⟩

private def state256 : IntegerCarry := ⟨259,-493⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-975⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1551⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1073,-2217⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1729,-3760⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4461,-9234⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1697 : IntegerCarry := ⟨722572,75⟩

private theorem step1697 : IntegerCarry.advance stepPoint Base18.values 161 state1536 = state1697 := by
  decide +kernel

private theorem through1697 : IntegerCarry.advance stepPoint Base18.values 1697 beginState = state1697 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 161 beginState).trans
    (by rw [through1536,step1697])

theorem excluded743 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 743 = state1697.value :=
  excluded_of_chunks (rounds:=1697) (by decide) through1697 (by decide)

end term743

namespace term751

private def stepPoint : ℕ := point/751
private def beginState : IntegerCarry := ⟨cutAt point cap/751+1,0⟩

private def state256 : IntegerCarry := ⟨259,-520⟩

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

private def state768 : IntegerCarry := ⟨771,-1488⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1075,-2333⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1748,-3717⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4673,-9336⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1688 : IntegerCarry := ⟨714875,84⟩

private theorem step1688 : IntegerCarry.advance stepPoint Base18.values 152 state1536 = state1688 := by
  decide +kernel

private theorem through1688 : IntegerCarry.advance stepPoint Base18.values 1688 beginState = state1688 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 152 beginState).trans
    (by rw [through1536,step1688])

theorem excluded751 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 751 = state1688.value :=
  excluded_of_chunks (rounds:=1688) (by decide) through1688 (by decide)

end term751

namespace term757

private def stepPoint : ℕ := point/757
private def beginState : IntegerCarry := ⟨cutAt point cap/757+1,0⟩

private def state256 : IntegerCarry := ⟨259,-593⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-910⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1499⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1078,-2469⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1765,-3735⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4858,-9254⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1681 : IntegerCarry := ⟨709209,49⟩

private theorem step1681 : IntegerCarry.advance stepPoint Base18.values 145 state1536 = state1681 := by
  decide +kernel

private theorem through1681 : IntegerCarry.advance stepPoint Base18.values 1681 beginState = state1681 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 145 beginState).trans
    (by rw [through1536,step1681])

theorem excluded757 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 757 = state1681.value :=
  excluded_of_chunks (rounds:=1681) (by decide) through1681 (by decide)

end term757

namespace term761

private def stepPoint : ℕ := point/761
private def beginState : IntegerCarry := ⟨cutAt point cap/761+1,0⟩

private def state256 : IntegerCarry := ⟨259,-608⟩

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

private def state768 : IntegerCarry := ⟨771,-1480⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1081,-2533⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1778,-3698⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5004,-9457⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1676 : IntegerCarry := ⟨705481,43⟩

private theorem step1676 : IntegerCarry.advance stepPoint Base18.values 140 state1536 = state1676 := by
  decide +kernel

private theorem through1676 : IntegerCarry.advance stepPoint Base18.values 1676 beginState = state1676 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 140 beginState).trans
    (by rw [through1536,step1676])

theorem excluded761 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 761 = state1676.value :=
  excluded_of_chunks (rounds:=1676) (by decide) through1676 (by decide)

end term761

namespace term769

private def stepPoint : ℕ := point/769
private def beginState : IntegerCarry := ⟨cutAt point cap/769+1,0⟩

private def state256 : IntegerCarry := ⟨259,-687⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-908⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1538⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1083,-2649⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1795,-3722⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5250,-10076⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1668 : IntegerCarry := ⟨698142,-16⟩

private theorem step1668 : IntegerCarry.advance stepPoint Base18.values 132 state1536 = state1668 := by
  decide +kernel

private theorem through1668 : IntegerCarry.advance stepPoint Base18.values 1668 beginState = state1668 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 132 beginState).trans
    (by rw [through1536,step1668])

theorem excluded769 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 769 = state1668.value :=
  excluded_of_chunks (rounds:=1668) (by decide) through1668 (by decide)

end term769

namespace term773

private def stepPoint : ℕ := point/773
private def beginState : IntegerCarry := ⟨cutAt point cap/773+1,0⟩

private def state256 : IntegerCarry := ⟨259,-685⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-888⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1540⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1086,-2666⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1809,-3758⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5427,-10473⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1663 : IntegerCarry := ⟨694529,-16⟩

private theorem step1663 : IntegerCarry.advance stepPoint Base18.values 127 state1536 = state1663 := by
  decide +kernel

private theorem through1663 : IntegerCarry.advance stepPoint Base18.values 1663 beginState = state1663 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 127 beginState).trans
    (by rw [through1536,step1663])

theorem excluded773 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 773 = state1663.value :=
  excluded_of_chunks (rounds:=1663) (by decide) through1663 (by decide)

end term773

namespace term787

private def stepPoint : ℕ := point/787
private def beginState : IntegerCarry := ⟨cutAt point cap/787+1,0⟩

private def state256 : IntegerCarry := ⟨259,-603⟩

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

private def state768 : IntegerCarry := ⟨771,-1471⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1092,-2624⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1849,-3807⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨6037,-12553⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1648 : IntegerCarry := ⟨682174,12⟩

private theorem step1648 : IntegerCarry.advance stepPoint Base18.values 112 state1536 = state1648 := by
  decide +kernel

private theorem through1648 : IntegerCarry.advance stepPoint Base18.values 1648 beginState = state1648 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 112 beginState).trans
    (by rw [through1536,step1648])

theorem excluded787 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 787 = state1648.value :=
  excluded_of_chunks (rounds:=1648) (by decide) through1648 (by decide)

end term787

namespace term797

private def stepPoint : ℕ := point/797
private def beginState : IntegerCarry := ⟨cutAt point cap/797+1,0⟩

private def state256 : IntegerCarry := ⟨259,-616⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-865⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1485⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1096,-2690⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1877,-3812⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨6540,-14258⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1638 : IntegerCarry := ⟨673615,-21⟩

private theorem step1638 : IntegerCarry.advance stepPoint Base18.values 102 state1536 = state1638 := by
  decide +kernel

private theorem through1638 : IntegerCarry.advance stepPoint Base18.values 1638 beginState = state1638 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 102 beginState).trans
    (by rw [through1536,step1638])

theorem excluded797 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 797 = state1638.value :=
  excluded_of_chunks (rounds:=1638) (by decide) through1638 (by decide)

end term797

private def cacheWords : ℕ → ℤ
  | 683 => -3
  | 691 => -121
  | 701 => -62
  | 709 => -98
  | 719 => -125
  | 727 => 63
  | 729 => 62
  | 733 => 108
  | 739 => 103
  | 743 => 75
  | 751 => 84
  | 757 => 49
  | 761 => 43
  | 769 => -16
  | 773 => -16
  | 787 => 12
  | 797 => -21
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 683≤k) (hi : k≤808) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term683.excluded683
  · exact ((by decide +kernel : ¬IsPrimePow 684) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 685) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 686) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 687) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 688) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 689) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 690) power).elim
  · exact term691.excluded691
  · exact ((by decide +kernel : ¬IsPrimePow 692) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 693) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 694) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 695) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 696) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 697) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 698) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 699) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 700) power).elim
  · exact term701.excluded701
  · exact ((by decide +kernel : ¬IsPrimePow 702) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 703) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 704) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 705) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 706) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 707) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 708) power).elim
  · exact term709.excluded709
  · exact ((by decide +kernel : ¬IsPrimePow 710) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 711) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 712) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 713) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 714) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 715) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 716) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 717) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 718) power).elim
  · exact term719.excluded719
  · exact ((by decide +kernel : ¬IsPrimePow 720) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 721) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 722) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 723) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 724) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 725) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 726) power).elim
  · exact term727.excluded727
  · exact ((by decide +kernel : ¬IsPrimePow 728) power).elim
  · exact term729.excluded729
  · exact ((by decide +kernel : ¬IsPrimePow 730) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 731) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 732) power).elim
  · exact term733.excluded733
  · exact ((by decide +kernel : ¬IsPrimePow 734) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 735) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 736) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 737) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 738) power).elim
  · exact term739.excluded739
  · exact ((by decide +kernel : ¬IsPrimePow 740) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 741) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 742) power).elim
  · exact term743.excluded743
  · exact ((by decide +kernel : ¬IsPrimePow 744) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 745) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 746) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 747) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 748) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 749) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 750) power).elim
  · exact term751.excluded751
  · exact ((by decide +kernel : ¬IsPrimePow 752) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 753) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 754) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 755) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 756) power).elim
  · exact term757.excluded757
  · exact ((by decide +kernel : ¬IsPrimePow 758) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 759) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 760) power).elim
  · exact term761.excluded761
  · exact ((by decide +kernel : ¬IsPrimePow 762) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 763) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 764) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 765) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 766) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 767) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 768) power).elim
  · exact term769.excluded769
  · exact ((by decide +kernel : ¬IsPrimePow 770) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 771) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 772) power).elim
  · exact term773.excluded773
  · exact ((by decide +kernel : ¬IsPrimePow 774) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 775) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 776) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 777) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 778) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 779) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 780) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 781) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 782) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 783) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 784) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 785) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 786) power).elim
  · exact term787.excluded787
  · exact ((by decide +kernel : ¬IsPrimePow 788) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 789) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 790) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 791) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 792) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 793) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 794) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 795) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 796) power).elim
  · exact term797.excluded797
  · exact ((by decide +kernel : ¬IsPrimePow 798) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 799) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 800) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 801) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 802) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 803) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 804) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 805) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 806) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 807) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 808) power).elim

private def cachedStep := cutSmallCached point cap 683 808 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=683) (last:=808)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small808 : PsiCarry := cutState% cachedStep, 126, small682

private theorem checked : walk cachedStep 126 small682 = small808 := by
  decide +kernel

theorem smallCorrect808 : SmallCorrect point cap small808 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 126 smallCorrect682
  rwa [checked] at exactState

#print axioms smallCorrect808

end OppermannP2.MobiusChebyshev.Anchor29.Cut
