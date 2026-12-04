import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough808

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term809

private def stepPoint : ℕ := point/809
private def beginState : IntegerCarry := ⟨cutAt point cap/809+1,0⟩

private def state256 : IntegerCarry := ⟨259,-629⟩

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

private def state768 : IntegerCarry := ⟨771,-1515⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1101,-2705⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1913,-3777⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨7293,-13676⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1626 : IntegerCarry := ⟨663623,-66⟩

private theorem step1626 : IntegerCarry.advance stepPoint Base18.values 90 state1536 = state1626 := by
  decide +kernel

private theorem through1626 : IntegerCarry.advance stepPoint Base18.values 1626 beginState = state1626 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 90 beginState).trans
    (by rw [through1536,step1626])

theorem excluded809 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 809 = state1626.value :=
  excluded_of_chunks (rounds:=1626) (by decide) through1626 (by decide)

end term809

namespace term811

private def stepPoint : ℕ := point/811
private def beginState : IntegerCarry := ⟨cutAt point cap/811+1,0⟩

private def state256 : IntegerCarry := ⟨259,-615⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-903⟩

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

private def state1024 : IntegerCarry := ⟨1102,-2688⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1919,-3745⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨7439,-13974⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1624 : IntegerCarry := ⟨661987,-67⟩

private theorem step1624 : IntegerCarry.advance stepPoint Base18.values 88 state1536 = state1624 := by
  decide +kernel

private theorem through1624 : IntegerCarry.advance stepPoint Base18.values 1624 beginState = state1624 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 88 beginState).trans
    (by rw [through1536,step1624])

theorem excluded811 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 811 = state1624.value :=
  excluded_of_chunks (rounds:=1624) (by decide) through1624 (by decide)

end term811

namespace term821

private def stepPoint : ℕ := point/821
private def beginState : IntegerCarry := ⟨cutAt point cap/821+1,0⟩

private def state256 : IntegerCarry := ⟨259,-636⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-896⟩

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

private def state1024 : IntegerCarry := ⟨1107,-2558⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1953,-3581⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨8278,-16672⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1614 : IntegerCarry := ⟨653924,-83⟩

private theorem step1614 : IntegerCarry.advance stepPoint Base18.values 78 state1536 = state1614 := by
  decide +kernel

private theorem through1614 : IntegerCarry.advance stepPoint Base18.values 1614 beginState = state1614 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 78 beginState).trans
    (by rw [through1536,step1614])

theorem excluded821 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 821 = state1614.value :=
  excluded_of_chunks (rounds:=1614) (by decide) through1614 (by decide)

end term821

namespace term823

private def stepPoint : ℕ := point/823
private def beginState : IntegerCarry := ⟨cutAt point cap/823+1,0⟩

private def state256 : IntegerCarry := ⟨259,-667⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-915⟩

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

private def state1024 : IntegerCarry := ⟨1108,-2561⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1959,-3594⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨8472,-17193⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1612 : IntegerCarry := ⟨652335,-111⟩

private theorem step1612 : IntegerCarry.advance stepPoint Base18.values 76 state1536 = state1612 := by
  decide +kernel

private theorem through1612 : IntegerCarry.advance stepPoint Base18.values 1612 beginState = state1612 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 76 beginState).trans
    (by rw [through1536,step1612])

theorem excluded823 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 823 = state1612.value :=
  excluded_of_chunks (rounds:=1612) (by decide) through1612 (by decide)

end term823

namespace term827

private def stepPoint : ℕ := point/827
private def beginState : IntegerCarry := ⟨cutAt point cap/827+1,0⟩

private def state256 : IntegerCarry := ⟨259,-624⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-884⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1502⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1110,-2462⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1974,-3537⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨8893,-18576⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1608 : IntegerCarry := ⟨649179,-71⟩

private theorem step1608 : IntegerCarry.advance stepPoint Base18.values 72 state1536 = state1608 := by
  decide +kernel

private theorem through1608 : IntegerCarry.advance stepPoint Base18.values 1608 beginState = state1608 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 72 beginState).trans
    (by rw [through1536,step1608])

theorem excluded827 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 827 = state1608.value :=
  excluded_of_chunks (rounds:=1608) (by decide) through1608 (by decide)

end term827

namespace term829

private def stepPoint : ℕ := point/829
private def beginState : IntegerCarry := ⟨cutAt point cap/829+1,0⟩

private def state256 : IntegerCarry := ⟨259,-627⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-866⟩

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

private def state1024 : IntegerCarry := ⟨1111,-2429⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1981,-3532⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨9122,-19281⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1606 : IntegerCarry := ⟨647613,-67⟩

private theorem step1606 : IntegerCarry.advance stepPoint Base18.values 70 state1536 = state1606 := by
  decide +kernel

private theorem through1606 : IntegerCarry.advance stepPoint Base18.values 1606 beginState = state1606 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 70 beginState).trans
    (by rw [through1536,step1606])

theorem excluded829 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 829 = state1606.value :=
  excluded_of_chunks (rounds:=1606) (by decide) through1606 (by decide)

end term829

namespace term839

private def stepPoint : ℕ := point/839
private def beginState : IntegerCarry := ⟨cutAt point cap/839+1,0⟩

private def state256 : IntegerCarry := ⟨259,-671⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-918⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1555⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1117,-2355⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2019,-3757⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨10491,-21005⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1596 : IntegerCarry := ⟨639894,-117⟩

private theorem step1596 : IntegerCarry.advance stepPoint Base18.values 60 state1536 = state1596 := by
  decide +kernel

private theorem through1596 : IntegerCarry.advance stepPoint Base18.values 1596 beginState = state1596 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 60 beginState).trans
    (by rw [through1536,step1596])

theorem excluded839 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 839 = state1596.value :=
  excluded_of_chunks (rounds:=1596) (by decide) through1596 (by decide)

end term839

namespace term841

private def stepPoint : ℕ := point/841
private def beginState : IntegerCarry := ⟨cutAt point cap/841+1,0⟩

private def state256 : IntegerCarry := ⟨259,-608⟩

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

private def state768 : IntegerCarry := ⟨771,-1488⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1118,-2260⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2027,-3713⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨10820,-21232⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1594 : IntegerCarry := ⟨638373,-40⟩

private theorem step1594 : IntegerCarry.advance stepPoint Base18.values 58 state1536 = state1594 := by
  decide +kernel

private theorem through1594 : IntegerCarry.advance stepPoint Base18.values 1594 beginState = state1594 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 58 beginState).trans
    (by rw [through1536,step1594])

theorem excluded841 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 841 = state1594.value :=
  excluded_of_chunks (rounds:=1594) (by decide) through1594 (by decide)

end term841

namespace term853

private def stepPoint : ℕ := point/853
private def beginState : IntegerCarry := ⟨cutAt point cap/853+1,0⟩

private def state256 : IntegerCarry := ⟨259,-676⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-895⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1507⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1124,-2173⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2071,-3873⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨13113,-26521⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1583 : IntegerCarry := ⟨629392,-93⟩

private theorem step1583 : IntegerCarry.advance stepPoint Base18.values 47 state1536 = state1583 := by
  decide +kernel

private theorem through1583 : IntegerCarry.advance stepPoint Base18.values 1583 beginState = state1583 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 47 beginState).trans
    (by rw [through1536,step1583])

theorem excluded853 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 853 = state1583.value :=
  excluded_of_chunks (rounds:=1583) (by decide) through1583 (by decide)

end term853

namespace term857

private def stepPoint : ℕ := point/857
private def beginState : IntegerCarry := ⟨cutAt point cap/857+1,0⟩

private def state256 : IntegerCarry := ⟨259,-620⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-812⟩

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

private def state1024 : IntegerCarry := ⟨1127,-2041⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2089,-3871⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨14238,-29585⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1579 : IntegerCarry := ⟨626454,-11⟩

private theorem step1579 : IntegerCarry.advance stepPoint Base18.values 43 state1536 = state1579 := by
  decide +kernel

private theorem through1579 : IntegerCarry.advance stepPoint Base18.values 1579 beginState = state1579 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 43 beginState).trans
    (by rw [through1536,step1579])

theorem excluded857 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 857 = state1579.value :=
  excluded_of_chunks (rounds:=1579) (by decide) through1579 (by decide)

end term857

namespace term859

private def stepPoint : ℕ := point/859
private def beginState : IntegerCarry := ⟨cutAt point cap/859+1,0⟩

private def state256 : IntegerCarry := ⟨259,-575⟩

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

private def state768 : IntegerCarry := ⟨771,-1363⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1127,-1970⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2091,-3840⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨14535,-30457⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1578 : IntegerCarry := ⟨624996,40⟩

private theorem step1578 : IntegerCarry.advance stepPoint Base18.values 42 state1536 = state1578 := by
  decide +kernel

private theorem through1578 : IntegerCarry.advance stepPoint Base18.values 1578 beginState = state1578 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 42 beginState).trans
    (by rw [through1536,step1578])

theorem excluded859 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 859 = state1578.value :=
  excluded_of_chunks (rounds:=1578) (by decide) through1578 (by decide)

end term859

namespace term863

private def stepPoint : ℕ := point/863
private def beginState : IntegerCarry := ⟨cutAt point cap/863+1,0⟩

private def state256 : IntegerCarry := ⟨259,-586⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-758⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1338⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1130,-1914⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2109,-4005⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨15952,-31365⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1574 : IntegerCarry := ⟨622099,41⟩

private theorem step1574 : IntegerCarry.advance stepPoint Base18.values 38 state1536 = state1574 := by
  decide +kernel

private theorem through1574 : IntegerCarry.advance stepPoint Base18.values 1574 beginState = state1574 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 38 beginState).trans
    (by rw [through1536,step1574])

theorem excluded863 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 863 = state1574.value :=
  excluded_of_chunks (rounds:=1574) (by decide) through1574 (by decide)

end term863

namespace term877

private def stepPoint : ℕ := point/877
private def beginState : IntegerCarry := ⟨cutAt point cap/877+1,0⟩

private def state256 : IntegerCarry := ⟨259,-610⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-784⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1301⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1138,-1829⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2171,-4608⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨23545,-46357⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1561 : IntegerCarry := ⟨612168,47⟩

private theorem step1561 : IntegerCarry.advance stepPoint Base18.values 25 state1536 = state1561 := by
  decide +kernel

private theorem through1561 : IntegerCarry.advance stepPoint Base18.values 1561 beginState = state1561 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 25 beginState).trans
    (by rw [through1536,step1561])

theorem excluded877 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 877 = state1561.value :=
  excluded_of_chunks (rounds:=1561) (by decide) through1561 (by decide)

end term877

namespace term881

private def stepPoint : ℕ := point/881
private def beginState : IntegerCarry := ⟨cutAt point cap/881+1,0⟩

private def state256 : IntegerCarry := ⟨259,-598⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-785⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1294⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1140,-1824⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2185,-4658⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨26496,-52254⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1558 : IntegerCarry := ⟨609389,52⟩

private theorem step1558 : IntegerCarry.advance stepPoint Base18.values 22 state1536 = state1558 := by
  decide +kernel

private theorem through1558 : IntegerCarry.advance stepPoint Base18.values 1558 beginState = state1558 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 22 beginState).trans
    (by rw [through1536,step1558])

theorem excluded881 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 881 = state1558.value :=
  excluded_of_chunks (rounds:=1558) (by decide) through1558 (by decide)

end term881

namespace term883

private def stepPoint : ℕ := point/883
private def beginState : IntegerCarry := ⟨cutAt point cap/883+1,0⟩

private def state256 : IntegerCarry := ⟨259,-639⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-827⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1329⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1141,-1853⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2195,-4733⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨28953,-55996⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1556 : IntegerCarry := ⟨608008,25⟩

private theorem step1556 : IntegerCarry.advance stepPoint Base18.values 20 state1536 = state1556 := by
  decide +kernel

private theorem through1556 : IntegerCarry.advance stepPoint Base18.values 1556 beginState = state1556 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 20 beginState).trans
    (by rw [through1536,step1556])

theorem excluded883 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 883 = state1556.value :=
  excluded_of_chunks (rounds:=1556) (by decide) through1556 (by decide)

end term883

namespace term887

private def stepPoint : ℕ := point/887
private def beginState : IntegerCarry := ⟨cutAt point cap/887+1,0⟩

private def state256 : IntegerCarry := ⟨259,-585⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-790⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1284⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1145,-1816⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2218,-4775⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨35604,-72300⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1552 : IntegerCarry := ⟨605266,67⟩

private theorem step1552 : IntegerCarry.advance stepPoint Base18.values 16 state1536 = state1552 := by
  decide +kernel

private theorem through1552 : IntegerCarry.advance stepPoint Base18.values 1552 beginState = state1552 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 16 beginState).trans
    (by rw [through1536,step1552])

theorem excluded887 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 887 = state1552.value :=
  excluded_of_chunks (rounds:=1552) (by decide) through1552 (by decide)

end term887

namespace term907

private def stepPoint : ℕ := point/907
private def beginState : IntegerCarry := ⟨cutAt point cap/907+1,0⟩

private def state256 : IntegerCarry := ⟨259,-652⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-909⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1364⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1157,-1939⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2313,-5017⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1535 : IntegerCarry := ⟨591920,-11⟩

private theorem step1535 : IntegerCarry.advance stepPoint Base18.values 255 state1280 = state1535 := by
  decide +kernel

private theorem through1535 : IntegerCarry.advance stepPoint Base18.values 1535 beginState = state1535 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 255 beginState).trans
    (by rw [through1280,step1535])

theorem excluded907 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 907 = state1535.value :=
  excluded_of_chunks (rounds:=1535) (by decide) through1535 (by decide)

end term907

namespace term911

private def stepPoint : ℕ := point/911
private def beginState : IntegerCarry := ⟨cutAt point cap/911+1,0⟩

private def state256 : IntegerCarry := ⟨259,-589⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-868⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1310⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1158,-1906⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2330,-4960⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1532 : IntegerCarry := ⟨589321,42⟩

private theorem step1532 : IntegerCarry.advance stepPoint Base18.values 252 state1280 = state1532 := by
  decide +kernel

private theorem through1532 : IntegerCarry.advance stepPoint Base18.values 1532 beginState = state1532 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 252 beginState).trans
    (by rw [through1280,step1532])

theorem excluded911 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 911 = state1532.value :=
  excluded_of_chunks (rounds:=1532) (by decide) through1532 (by decide)

end term911

private def cacheWords : ℕ → ℤ
  | 809 => -66
  | 811 => -67
  | 821 => -83
  | 823 => -111
  | 827 => -71
  | 829 => -67
  | 839 => -117
  | 841 => -40
  | 853 => -93
  | 857 => -11
  | 859 => 40
  | 863 => 41
  | 877 => 47
  | 881 => 52
  | 883 => 25
  | 887 => 67
  | 907 => -11
  | 911 => 42
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 809≤k) (hi : k≤918) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term809.excluded809
  · exact ((by decide +kernel : ¬IsPrimePow 810) power).elim
  · exact term811.excluded811
  · exact ((by decide +kernel : ¬IsPrimePow 812) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 813) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 814) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 815) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 816) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 817) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 818) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 819) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 820) power).elim
  · exact term821.excluded821
  · exact ((by decide +kernel : ¬IsPrimePow 822) power).elim
  · exact term823.excluded823
  · exact ((by decide +kernel : ¬IsPrimePow 824) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 825) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 826) power).elim
  · exact term827.excluded827
  · exact ((by decide +kernel : ¬IsPrimePow 828) power).elim
  · exact term829.excluded829
  · exact ((by decide +kernel : ¬IsPrimePow 830) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 831) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 832) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 833) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 834) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 835) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 836) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 837) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 838) power).elim
  · exact term839.excluded839
  · exact ((by decide +kernel : ¬IsPrimePow 840) power).elim
  · exact term841.excluded841
  · exact ((by decide +kernel : ¬IsPrimePow 842) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 843) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 844) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 845) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 846) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 847) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 848) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 849) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 850) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 851) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 852) power).elim
  · exact term853.excluded853
  · exact ((by decide +kernel : ¬IsPrimePow 854) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 855) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 856) power).elim
  · exact term857.excluded857
  · exact ((by decide +kernel : ¬IsPrimePow 858) power).elim
  · exact term859.excluded859
  · exact ((by decide +kernel : ¬IsPrimePow 860) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 861) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 862) power).elim
  · exact term863.excluded863
  · exact ((by decide +kernel : ¬IsPrimePow 864) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 865) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 866) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 867) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 868) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 869) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 870) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 871) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 872) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 873) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 874) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 875) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 876) power).elim
  · exact term877.excluded877
  · exact ((by decide +kernel : ¬IsPrimePow 878) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 879) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 880) power).elim
  · exact term881.excluded881
  · exact ((by decide +kernel : ¬IsPrimePow 882) power).elim
  · exact term883.excluded883
  · exact ((by decide +kernel : ¬IsPrimePow 884) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 885) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 886) power).elim
  · exact term887.excluded887
  · exact ((by decide +kernel : ¬IsPrimePow 888) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 889) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 890) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 891) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 892) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 893) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 894) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 895) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 896) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 897) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 898) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 899) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 900) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 901) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 902) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 903) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 904) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 905) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 906) power).elim
  · exact term907.excluded907
  · exact ((by decide +kernel : ¬IsPrimePow 908) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 909) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 910) power).elim
  · exact term911.excluded911
  · exact ((by decide +kernel : ¬IsPrimePow 912) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 913) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 914) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 915) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 916) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 917) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 918) power).elim

private def cachedStep := cutSmallCached point cap 809 918 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=809) (last:=918)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small918 : PsiCarry := cutState% cachedStep, 110, small808

private theorem checked : walk cachedStep 110 small808 = small918 := by
  decide +kernel

theorem smallCorrect918 : SmallCorrect point cap small918 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 110 smallCorrect808
  rwa [checked] at exactState

#print axioms smallCorrect918

end OppermannP2.MobiusChebyshev.Anchor29.Cut
