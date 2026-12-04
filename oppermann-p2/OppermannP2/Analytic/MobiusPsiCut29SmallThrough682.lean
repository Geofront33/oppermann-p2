import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough598

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term599

private def stepPoint : ℕ := point/599
private def beginState : IntegerCarry := ⟨cutAt point cap/599+1,0⟩

private def state256 : IntegerCarry := ⟨260,-658⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-947⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1317⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1035,-1944⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1470,-3574⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2532,-5074⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨9146,-18767⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1889 : IntegerCarry := ⟨896279,-9⟩

private theorem step1889 : IntegerCarry.advance stepPoint Base18.values 97 state1792 = state1889 := by
  decide +kernel

private theorem through1889 : IntegerCarry.advance stepPoint Base18.values 1889 beginState = state1889 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 97 beginState).trans
    (by rw [through1792,step1889])

theorem excluded599 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 599 = state1889.value :=
  excluded_of_chunks (rounds:=1889) (by decide) through1889 (by decide)

end term599

namespace term601

private def stepPoint : ℕ := point/601
private def beginState : IntegerCarry := ⟨cutAt point cap/601+1,0⟩

private def state256 : IntegerCarry := ⟨260,-636⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-963⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1329⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1036,-1943⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1472,-3557⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2546,-5032⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨9404,-18210⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1886 : IntegerCarry := ⟨893297,3⟩

private theorem step1886 : IntegerCarry.advance stepPoint Base18.values 94 state1792 = state1886 := by
  decide +kernel

private theorem through1886 : IntegerCarry.advance stepPoint Base18.values 1886 beginState = state1886 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 94 beginState).trans
    (by rw [through1792,step1886])

theorem excluded601 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 601 = state1886.value :=
  excluded_of_chunks (rounds:=1886) (by decide) through1886 (by decide)

end term601

namespace term607

private def stepPoint : ℕ := point/607
private def beginState : IntegerCarry := ⟨cutAt point cap/607+1,0⟩

private def state256 : IntegerCarry := ⟨260,-575⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-974⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1339⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1037,-1928⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1482,-3439⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2594,-4799⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨10406,-19394⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1876 : IntegerCarry := ⟨884467,14⟩

private theorem step1876 : IntegerCarry.advance stepPoint Base18.values 84 state1792 = state1876 := by
  decide +kernel

private theorem through1876 : IntegerCarry.advance stepPoint Base18.values 1876 beginState = state1876 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 84 beginState).trans
    (by rw [through1792,step1876])

theorem excluded607 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 607 = state1876.value :=
  excluded_of_chunks (rounds:=1876) (by decide) through1876 (by decide)

end term607

namespace term613

private def stepPoint : ℕ := point/613
private def beginState : IntegerCarry := ⟨cutAt point cap/613+1,0⟩

private def state256 : IntegerCarry := ⟨260,-495⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-989⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1349⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1038,-1864⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1490,-3209⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2638,-4614⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨11524,-23315⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1867 : IntegerCarry := ⟨875809,70⟩

private theorem step1867 : IntegerCarry.advance stepPoint Base18.values 75 state1792 = state1867 := by
  decide +kernel

private theorem through1867 : IntegerCarry.advance stepPoint Base18.values 1867 beginState = state1867 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 75 beginState).trans
    (by rw [through1792,step1867])

theorem excluded613 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 613 = state1867.value :=
  excluded_of_chunks (rounds:=1867) (by decide) through1867 (by decide)

end term613

namespace term617

private def stepPoint : ℕ := point/617
private def beginState : IntegerCarry := ⟨cutAt point cap/617+1,0⟩

private def state256 : IntegerCarry := ⟨260,-449⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1001⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1403⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1039,-1873⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1496,-3104⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2670,-4615⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨12431,-26103⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1861 : IntegerCarry := ⟨870132,62⟩

private theorem step1861 : IntegerCarry.advance stepPoint Base18.values 69 state1792 = state1861 := by
  decide +kernel

private theorem through1861 : IntegerCarry.advance stepPoint Base18.values 1861 beginState = state1861 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 69 beginState).trans
    (by rw [through1792,step1861])

theorem excluded617 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 617 = state1861.value :=
  excluded_of_chunks (rounds:=1861) (by decide) through1861 (by decide)

end term617

namespace term619

private def stepPoint : ℕ := point/619
private def beginState : IntegerCarry := ⟨cutAt point cap/619+1,0⟩

private def state256 : IntegerCarry := ⟨260,-474⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1046⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1453⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1039,-1906⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1498,-3097⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2686,-4713⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨12946,-26983⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1858 : IntegerCarry := ⟨867320,27⟩

private theorem step1858 : IntegerCarry.advance stepPoint Base18.values 66 state1792 = state1858 := by
  decide +kernel

private theorem through1858 : IntegerCarry.advance stepPoint Base18.values 1858 beginState = state1858 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 66 beginState).trans
    (by rw [through1792,step1858])

theorem excluded619 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 619 = state1858.value :=
  excluded_of_chunks (rounds:=1858) (by decide) through1858 (by decide)

end term619

namespace term625

private def stepPoint : ℕ := point/625
private def beginState : IntegerCarry := ⟨cutAt point cap/625+1,0⟩

private def state256 : IntegerCarry := ⟨260,-484⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1163⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1597⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1040,-1977⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1508,-2992⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2736,-4999⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨14811,-28553⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1849 : IntegerCarry := ⟨858994,-37⟩

private theorem step1849 : IntegerCarry.advance stepPoint Base18.values 57 state1792 = state1849 := by
  decide +kernel

private theorem through1849 : IntegerCarry.advance stepPoint Base18.values 1849 beginState = state1849 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 57 beginState).trans
    (by rw [through1792,step1849])

theorem excluded625 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 625 = state1849.value :=
  excluded_of_chunks (rounds:=1849) (by decide) through1849 (by decide)

end term625

namespace term631

private def stepPoint : ℕ := point/631
private def beginState : IntegerCarry := ⟨cutAt point cap/631+1,0⟩

private def state256 : IntegerCarry := ⟨260,-447⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1224⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1699⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1042,-1971⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1517,-2884⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2790,-5150⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨17364,-34703⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1840 : IntegerCarry := ⟨850826,-60⟩

private theorem step1840 : IntegerCarry.advance stepPoint Base18.values 48 state1792 = state1840 := by
  decide +kernel

private theorem through1840 : IntegerCarry.advance stepPoint Base18.values 1840 beginState = state1840 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 48 beginState).trans
    (by rw [through1792,step1840])

theorem excluded631 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 631 = state1840.value :=
  excluded_of_chunks (rounds:=1840) (by decide) through1840 (by decide)

end term631

namespace term641

private def stepPoint : ℕ := point/641
private def beginState : IntegerCarry := ⟨cutAt point cap/641+1,0⟩

private def state256 : IntegerCarry := ⟨260,-320⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1265⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1750⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1044,-1872⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1532,-2631⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2879,-5771⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨23931,-45348⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1826 : IntegerCarry := ⟨837553,-16⟩

private theorem step1826 : IntegerCarry.advance stepPoint Base18.values 34 state1792 = state1826 := by
  decide +kernel

private theorem through1826 : IntegerCarry.advance stepPoint Base18.values 1826 beginState = state1826 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 34 beginState).trans
    (by rw [through1792,step1826])

theorem excluded641 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 641 = state1826.value :=
  excluded_of_chunks (rounds:=1826) (by decide) through1826 (by decide)

end term641

namespace term643

private def stepPoint : ℕ := point/643
private def beginState : IntegerCarry := ⟨cutAt point cap/643+1,0⟩

private def state256 : IntegerCarry := ⟨260,-287⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1247⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1718⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1044,-1818⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1535,-2553⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2900,-5933⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨26093,-51969⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1823 : IntegerCarry := ⟨834947,22⟩

private theorem step1823 : IntegerCarry.advance stepPoint Base18.values 31 state1792 = state1823 := by
  decide +kernel

private theorem through1823 : IntegerCarry.advance stepPoint Base18.values 1823 beginState = state1823 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 31 beginState).trans
    (by rw [through1792,step1823])

theorem excluded643 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 643 = state1823.value :=
  excluded_of_chunks (rounds:=1823) (by decide) through1823 (by decide)

end term643

namespace term647

private def stepPoint : ℕ := point/647
private def beginState : IntegerCarry := ⟨cutAt point cap/647+1,0⟩

private def state256 : IntegerCarry := ⟨260,-257⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1260⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1728⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1046,-1790⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1543,-2501⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2943,-6267⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨31915,-62856⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1817 : IntegerCarry := ⟨829786,44⟩

private theorem step1817 : IntegerCarry.advance stepPoint Base18.values 25 state1792 = state1817 := by
  decide +kernel

private theorem through1817 : IntegerCarry.advance stepPoint Base18.values 1817 beginState = state1817 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 25 beginState).trans
    (by rw [through1792,step1817])

theorem excluded647 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 647 = state1817.value :=
  excluded_of_chunks (rounds:=1817) (by decide) through1817 (by decide)

end term647

namespace term653

private def stepPoint : ℕ := point/653
private def beginState : IntegerCarry := ⟨cutAt point cap/653+1,0⟩

private def state256 : IntegerCarry := ⟨260,-229⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1302⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1784⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1047,-1800⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1552,-2524⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3001,-6503⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨45676,-92898⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1809 : IntegerCarry := ⟨822161,27⟩

private theorem step1809 : IntegerCarry.advance stepPoint Base18.values 17 state1792 = state1809 := by
  decide +kernel

private theorem through1809 : IntegerCarry.advance stepPoint Base18.values 1809 beginState = state1809 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 17 beginState).trans
    (by rw [through1792,step1809])

theorem excluded653 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 653 = state1809.value :=
  excluded_of_chunks (rounds:=1809) (by decide) through1809 (by decide)

end term653

namespace term659

private def stepPoint : ℕ := point/659
private def beginState : IntegerCarry := ⟨cutAt point cap/659+1,0⟩

private def state256 : IntegerCarry := ⟨260,-241⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1322⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1807⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1048,-1798⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1561,-2552⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3063,-6648⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨81468,-155150⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1801 : IntegerCarry := ⟨814676,26⟩

private theorem step1801 : IntegerCarry.advance stepPoint Base18.values 9 state1792 = state1801 := by
  decide +kernel

private theorem through1801 : IntegerCarry.advance stepPoint Base18.values 1801 beginState = state1801 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 9 beginState).trans
    (by rw [through1792,step1801])

theorem excluded659 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 659 = state1801.value :=
  excluded_of_chunks (rounds:=1801) (by decide) through1801 (by decide)

end term659

namespace term661

private def stepPoint : ℕ := point/661
private def beginState : IntegerCarry := ⟨cutAt point cap/661+1,0⟩

private def state256 : IntegerCarry := ⟨260,-179⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1262⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1771⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1049,-1763⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1565,-2517⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3089,-6648⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨116031,-224261⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1798 : IntegerCarry := ⟨812211,64⟩

private theorem step1798 : IntegerCarry.advance stepPoint Base18.values 6 state1792 = state1798 := by
  decide +kernel

private theorem through1798 : IntegerCarry.advance stepPoint Base18.values 1798 beginState = state1798 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 6 beginState).trans
    (by rw [through1792,step1798])

theorem excluded661 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 661 = state1798.value :=
  excluded_of_chunks (rounds:=1798) (by decide) through1798 (by decide)

end term661

namespace term673

private def stepPoint : ℕ := point/673
private def beginState : IntegerCarry := ⟨cutAt point cap/673+1,0⟩

private def state256 : IntegerCarry := ⟨260,-182⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1292⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1849⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1052,-1813⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1586,-2678⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3230,-6846⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1782 : IntegerCarry := ⟨797728,49⟩

private theorem step1782 : IntegerCarry.advance stepPoint Base18.values 246 state1536 = state1782 := by
  decide +kernel

private theorem through1782 : IntegerCarry.advance stepPoint Base18.values 1782 beginState = state1782 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 246 beginState).trans
    (by rw [through1536,step1782])

theorem excluded673 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 673 = state1782.value :=
  excluded_of_chunks (rounds:=1782) (by decide) through1782 (by decide)

end term673

namespace term677

private def stepPoint : ℕ := point/677
private def beginState : IntegerCarry := ⟨cutAt point cap/677+1,0⟩

private def state256 : IntegerCarry := ⟨260,-245⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1333⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1903⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1052,-1864⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1593,-2802⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3277,-7010⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1777 : IntegerCarry := ⟨793015,-6⟩

private theorem step1777 : IntegerCarry.advance stepPoint Base18.values 241 state1536 = state1777 := by
  decide +kernel

private theorem through1777 : IntegerCarry.advance stepPoint Base18.values 1777 beginState = state1777 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 241 beginState).trans
    (by rw [through1536,step1777])

theorem excluded677 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 677 = state1777.value :=
  excluded_of_chunks (rounds:=1777) (by decide) through1777 (by decide)

end term677

private def cacheWords : ℕ → ℤ
  | 599 => -9
  | 601 => 3
  | 607 => 14
  | 613 => 70
  | 617 => 62
  | 619 => 27
  | 625 => -37
  | 631 => -60
  | 641 => -16
  | 643 => 22
  | 647 => 44
  | 653 => 27
  | 659 => 26
  | 661 => 64
  | 673 => 49
  | 677 => -6
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 599≤k) (hi : k≤682) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term599.excluded599
  · exact ((by decide +kernel : ¬IsPrimePow 600) power).elim
  · exact term601.excluded601
  · exact ((by decide +kernel : ¬IsPrimePow 602) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 603) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 604) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 605) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 606) power).elim
  · exact term607.excluded607
  · exact ((by decide +kernel : ¬IsPrimePow 608) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 609) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 610) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 611) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 612) power).elim
  · exact term613.excluded613
  · exact ((by decide +kernel : ¬IsPrimePow 614) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 615) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 616) power).elim
  · exact term617.excluded617
  · exact ((by decide +kernel : ¬IsPrimePow 618) power).elim
  · exact term619.excluded619
  · exact ((by decide +kernel : ¬IsPrimePow 620) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 621) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 622) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 623) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 624) power).elim
  · exact term625.excluded625
  · exact ((by decide +kernel : ¬IsPrimePow 626) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 627) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 628) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 629) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 630) power).elim
  · exact term631.excluded631
  · exact ((by decide +kernel : ¬IsPrimePow 632) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 633) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 634) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 635) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 636) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 637) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 638) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 639) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 640) power).elim
  · exact term641.excluded641
  · exact ((by decide +kernel : ¬IsPrimePow 642) power).elim
  · exact term643.excluded643
  · exact ((by decide +kernel : ¬IsPrimePow 644) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 645) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 646) power).elim
  · exact term647.excluded647
  · exact ((by decide +kernel : ¬IsPrimePow 648) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 649) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 650) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 651) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 652) power).elim
  · exact term653.excluded653
  · exact ((by decide +kernel : ¬IsPrimePow 654) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 655) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 656) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 657) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 658) power).elim
  · exact term659.excluded659
  · exact ((by decide +kernel : ¬IsPrimePow 660) power).elim
  · exact term661.excluded661
  · exact ((by decide +kernel : ¬IsPrimePow 662) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 663) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 664) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 665) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 666) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 667) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 668) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 669) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 670) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 671) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 672) power).elim
  · exact term673.excluded673
  · exact ((by decide +kernel : ¬IsPrimePow 674) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 675) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 676) power).elim
  · exact term677.excluded677
  · exact ((by decide +kernel : ¬IsPrimePow 678) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 679) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 680) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 681) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 682) power).elim

private def cachedStep := cutSmallCached point cap 599 682 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=599) (last:=682)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small682 : PsiCarry := cutState% cachedStep, 84, small598

private theorem checked : walk cachedStep 84 small598 = small682 := by
  decide +kernel

theorem smallCorrect682 : SmallCorrect point cap small682 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 84 smallCorrect598
  rwa [checked] at exactState

#print axioms smallCorrect682

end OppermannP2.MobiusChebyshev.Anchor29.Cut
