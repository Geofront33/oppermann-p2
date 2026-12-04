import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough1230

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1231

private def stepPoint : ℕ := point/1231
private def beginState : IntegerCarry := ⟨cutAt point cap/1231+1,0⟩

private def state256 : IntegerCarry := ⟨260,-488⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1009⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1387⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1039,-1876⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1494,-3151⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2660,-4607⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨12115,-25309⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1863 : IntegerCarry := ⟨872252,57⟩

private theorem step1863 : IntegerCarry.advance stepPoint Base18.values 71 state1792 = state1863 := by
  decide +kernel

private theorem through1863 : IntegerCarry.advance stepPoint Base18.values 1863 beginState = state1863 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 71 beginState).trans
    (by rw [through1792,step1863])

theorem excluded1231 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1231 = state1863.value :=
  excluded_of_chunks (rounds:=1863) (by decide) through1863 (by decide)

end term1231

namespace term1237

private def stepPoint : ℕ := point/1237
private def beginState : IntegerCarry := ⟨cutAt point cap/1237+1,0⟩

private def state256 : IntegerCarry := ⟨260,-481⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1049⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1442⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1039,-1900⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1497,-3099⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2680,-4692⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨12766,-26627⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1859 : IntegerCarry := ⟨868021,26⟩

private theorem step1859 : IntegerCarry.advance stepPoint Base18.values 67 state1792 = state1859 := by
  decide +kernel

private theorem through1859 : IntegerCarry.advance stepPoint Base18.values 1859 beginState = state1859 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 67 beginState).trans
    (by rw [through1792,step1859])

theorem excluded1237 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1237 = state1859.value :=
  excluded_of_chunks (rounds:=1859) (by decide) through1859 (by decide)

end term1237

namespace term1249

private def stepPoint : ℕ := point/1249
private def beginState : IntegerCarry := ⟨cutAt point cap/1249+1,0⟩

private def state256 : IntegerCarry := ⟨260,-527⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1198⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1619⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1040,-2010⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1506,-3048⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2730,-5003⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨14571,-28597⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1850 : IntegerCarry := ⟨859682,-57⟩

private theorem step1850 : IntegerCarry.advance stepPoint Base18.values 58 state1792 = state1850 := by
  decide +kernel

private theorem through1850 : IntegerCarry.advance stepPoint Base18.values 1850 beginState = state1850 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 58 beginState).trans
    (by rw [through1792,step1850])

theorem excluded1249 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1249 = state1850.value :=
  excluded_of_chunks (rounds:=1850) (by decide) through1850 (by decide)

end term1249

namespace term1259

private def stepPoint : ℕ := point/1259
private def beginState : IntegerCarry := ⟨cutAt point cap/1259+1,0⟩

private def state256 : IntegerCarry := ⟨260,-493⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1233⟩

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

private def state1024 : IntegerCarry := ⟨1041,-1996⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1513,-2932⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2770,-5138⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨16402,-32107⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1843 : IntegerCarry := ⟨852853,-72⟩

private theorem step1843 : IntegerCarry.advance stepPoint Base18.values 51 state1792 = state1843 := by
  decide +kernel

private theorem through1843 : IntegerCarry.advance stepPoint Base18.values 1843 beginState = state1843 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 51 beginState).trans
    (by rw [through1792,step1843])

theorem excluded1259 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1259 = state1843.value :=
  excluded_of_chunks (rounds:=1843) (by decide) through1843 (by decide)

end term1259

namespace term1277

private def stepPoint : ℕ := point/1277
private def beginState : IntegerCarry := ⟨cutAt point cap/1277+1,0⟩

private def state256 : IntegerCarry := ⟨260,-374⟩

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

private def state768 : IntegerCarry := ⟨772,-1759⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1044,-1912⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1529,-2681⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2860,-5587⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨22128,-43044⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1829 : IntegerCarry := ⟨840832,-29⟩

private theorem step1829 : IntegerCarry.advance stepPoint Base18.values 37 state1792 = state1829 := by
  decide +kernel

private theorem through1829 : IntegerCarry.advance stepPoint Base18.values 1829 beginState = state1829 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 37 beginState).trans
    (by rw [through1792,step1829])

theorem excluded1277 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1277 = state1829.value :=
  excluded_of_chunks (rounds:=1829) (by decide) through1829 (by decide)

end term1277

namespace term1279

private def stepPoint : ℕ := point/1279
private def beginState : IntegerCarry := ⟨cutAt point cap/1279+1,0⟩

private def state256 : IntegerCarry := ⟨260,-362⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1264⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1751⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1043,-1898⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1530,-2662⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2866,-5655⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨22690,-44167⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1828 : IntegerCarry := ⟨839517,-26⟩

private theorem step1828 : IntegerCarry.advance stepPoint Base18.values 36 state1792 = state1828 := by
  decide +kernel

private theorem through1828 : IntegerCarry.advance stepPoint Base18.values 1828 beginState = state1828 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 36 beginState).trans
    (by rw [through1792,step1828])

theorem excluded1279 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1279 = state1828.value :=
  excluded_of_chunks (rounds:=1828) (by decide) through1828 (by decide)

end term1279

namespace term1283

private def stepPoint : ℕ := point/1283
private def beginState : IntegerCarry := ⟨cutAt point cap/1283+1,0⟩

private def state256 : IntegerCarry := ⟨260,-318⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1252⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1724⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1044,-1834⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1533,-2581⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2886,-5806⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨24615,-46683⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1825 : IntegerCarry := ⟨836900,21⟩

private theorem step1825 : IntegerCarry.advance stepPoint Base18.values 33 state1792 = state1825 := by
  decide +kernel

private theorem through1825 : IntegerCarry.advance stepPoint Base18.values 1825 beginState = state1825 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 33 beginState).trans
    (by rw [through1792,step1825])

theorem excluded1283 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1283 = state1825.value :=
  excluded_of_chunks (rounds:=1825) (by decide) through1825 (by decide)

end term1283

namespace term1289

private def stepPoint : ℕ := point/1289
private def beginState : IntegerCarry := ⟨cutAt point cap/1289+1,0⟩

private def state256 : IntegerCarry := ⟨260,-246⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1222⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1695⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1044,-1779⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1537,-2501⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2913,-6023⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨27767,-57848⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1821 : IntegerCarry := ⟨833004,65⟩

private theorem step1821 : IntegerCarry.advance stepPoint Base18.values 29 state1792 = state1821 := by
  decide +kernel

private theorem through1821 : IntegerCarry.advance stepPoint Base18.values 1821 beginState = state1821 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 29 beginState).trans
    (by rw [through1792,step1821])

theorem excluded1289 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1289 = state1821.value :=
  excluded_of_chunks (rounds:=1821) (by decide) through1821 (by decide)

end term1289

namespace term1291

private def stepPoint : ℕ := point/1291
private def beginState : IntegerCarry := ⟨cutAt point cap/1291+1,0⟩

private def state256 : IntegerCarry := ⟨260,-288⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1277⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1752⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1045,-1836⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1541,-2549⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2929,-6203⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨29705,-60745⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1819 : IntegerCarry := ⟨831714,17⟩

private theorem step1819 : IntegerCarry.advance stepPoint Base18.values 27 state1792 = state1819 := by
  decide +kernel

private theorem through1819 : IntegerCarry.advance stepPoint Base18.values 1819 beginState = state1819 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 27 beginState).trans
    (by rw [through1792,step1819])

theorem excluded1291 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1291 = state1819.value :=
  excluded_of_chunks (rounds:=1819) (by decide) through1819 (by decide)

end term1291

namespace term1297

private def stepPoint : ℕ := point/1297
private def beginState : IntegerCarry := ⟨cutAt point cap/1297+1,0⟩

private def state256 : IntegerCarry := ⟨260,-240⟩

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

private def state768 : IntegerCarry := ⟨772,-1722⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1046,-1775⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1545,-2486⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2957,-6312⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨34495,-68001⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1815 : IntegerCarry := ⟨827866,62⟩

private theorem step1815 : IntegerCarry.advance stepPoint Base18.values 23 state1792 = state1815 := by
  decide +kernel

private theorem through1815 : IntegerCarry.advance stepPoint Base18.values 1815 beginState = state1815 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 23 beginState).trans
    (by rw [through1792,step1815])

theorem excluded1297 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1297 = state1815.value :=
  excluded_of_chunks (rounds:=1815) (by decide) through1815 (by decide)

end term1297

namespace term1301

private def stepPoint : ℕ := point/1301
private def beginState : IntegerCarry := ⟨cutAt point cap/1301+1,0⟩

private def state256 : IntegerCarry := ⟨260,-209⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1258⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1737⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1047,-1765⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1549,-2481⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2980,-6393⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨39301,-75980⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1812 : IntegerCarry := ⟨825321,65⟩

private theorem step1812 : IntegerCarry.advance stepPoint Base18.values 20 state1792 = state1812 := by
  decide +kernel

private theorem through1812 : IntegerCarry.advance stepPoint Base18.values 1812 beginState = state1812 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 20 beginState).trans
    (by rw [through1792,step1812])

theorem excluded1301 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1301 = state1812.value :=
  excluded_of_chunks (rounds:=1812) (by decide) through1812 (by decide)

end term1301

namespace term1303

private def stepPoint : ℕ := point/1303
private def beginState : IntegerCarry := ⟨cutAt point cap/1303+1,0⟩

private def state256 : IntegerCarry := ⟨260,-210⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1257⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1742⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1046,-1769⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1549,-2481⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2986,-6417⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨41203,-81752⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1811 : IntegerCarry := ⟨824054,64⟩

private theorem step1811 : IntegerCarry.advance stepPoint Base18.values 19 state1792 = state1811 := by
  decide +kernel

private theorem through1811 : IntegerCarry.advance stepPoint Base18.values 1811 beginState = state1811 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 19 beginState).trans
    (by rw [through1792,step1811])

theorem excluded1303 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1303 = state1811.value :=
  excluded_of_chunks (rounds:=1811) (by decide) through1811 (by decide)

end term1303

namespace term1307

private def stepPoint : ℕ := point/1307
private def beginState : IntegerCarry := ⟨cutAt point cap/1307+1,0⟩

private def state256 : IntegerCarry := ⟨260,-237⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1283⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1775⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1047,-1785⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1553,-2514⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3010,-6526⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨48326,-98180⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1808 : IntegerCarry := ⟨821532,45⟩

private theorem step1808 : IntegerCarry.advance stepPoint Base18.values 16 state1792 = state1808 := by
  decide +kernel

private theorem through1808 : IntegerCarry.advance stepPoint Base18.values 1808 beginState = state1808 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 16 beginState).trans
    (by rw [through1792,step1808])

theorem excluded1307 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1307 = state1808.value :=
  excluded_of_chunks (rounds:=1808) (by decide) through1808 (by decide)

end term1307

namespace term1319

private def stepPoint : ℕ := point/1319
private def beginState : IntegerCarry := ⟨cutAt point cap/1319+1,0⟩

private def state256 : IntegerCarry := ⟨260,-207⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1299⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1792⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1048,-1785⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1563,-2546⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3072,-6640⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨90451,-173111⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1800 : IntegerCarry := ⟨814058,38⟩

private theorem step1800 : IntegerCarry.advance stepPoint Base18.values 8 state1792 = state1800 := by
  decide +kernel

private theorem through1800 : IntegerCarry.advance stepPoint Base18.values 1800 beginState = state1800 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 8 beginState).trans
    (by rw [through1792,step1800])

theorem excluded1319 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1319 = state1800.value :=
  excluded_of_chunks (rounds:=1800) (by decide) through1800 (by decide)

end term1319

namespace term1321

private def stepPoint : ℕ := point/1321
private def beginState : IntegerCarry := ⟨cutAt point cap/1321+1,0⟩

private def state256 : IntegerCarry := ⟨260,-201⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1282⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1780⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1048,-1764⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1564,-2516⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3079,-6623⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨101604,-195397⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1799 : IntegerCarry := ⟨812825,69⟩

private theorem step1799 : IntegerCarry.advance stepPoint Base18.values 7 state1792 = state1799 := by
  decide +kernel

private theorem through1799 : IntegerCarry.advance stepPoint Base18.values 1799 beginState = state1799 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 7 beginState).trans
    (by rw [through1792,step1799])

theorem excluded1321 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1321 = state1799.value :=
  excluded_of_chunks (rounds:=1799) (by decide) through1799 (by decide)

end term1321

namespace term1327

private def stepPoint : ℕ := point/1327
private def beginState : IntegerCarry := ⟨cutAt point cap/1327+1,0⟩

private def state256 : IntegerCarry := ⟨260,-196⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1295⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1803⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1049,-1783⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1569,-2549⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3113,-6702⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨202288,-337102⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1795 : IntegerCarry := ⟨809150,44⟩

private theorem step1795 : IntegerCarry.advance stepPoint Base18.values 3 state1792 = state1795 := by
  decide +kernel

private theorem through1795 : IntegerCarry.advance stepPoint Base18.values 1795 beginState = state1795 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 3 beginState).trans
    (by rw [through1792,step1795])

theorem excluded1327 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1327 = state1795.value :=
  excluded_of_chunks (rounds:=1795) (by decide) through1795 (by decide)

end term1327

private def cacheWords : ℕ → ℤ
  | 1231 => 57
  | 1237 => 26
  | 1249 => -57
  | 1259 => -72
  | 1277 => -29
  | 1279 => -26
  | 1283 => 21
  | 1289 => 65
  | 1291 => 17
  | 1297 => 62
  | 1301 => 65
  | 1303 => 64
  | 1307 => 45
  | 1319 => 38
  | 1321 => 69
  | 1327 => 44
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1231≤k) (hi : k≤1330) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1231.excluded1231
  · exact ((by decide +kernel : ¬IsPrimePow 1232) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1233) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1234) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1235) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1236) power).elim
  · exact term1237.excluded1237
  · exact ((by decide +kernel : ¬IsPrimePow 1238) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1239) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1240) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1241) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1242) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1243) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1244) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1245) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1246) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1247) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1248) power).elim
  · exact term1249.excluded1249
  · exact ((by decide +kernel : ¬IsPrimePow 1250) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1251) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1252) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1253) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1254) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1255) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1256) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1257) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1258) power).elim
  · exact term1259.excluded1259
  · exact ((by decide +kernel : ¬IsPrimePow 1260) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1261) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1262) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1263) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1264) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1265) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1266) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1267) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1268) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1269) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1270) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1271) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1272) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1273) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1274) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1275) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1276) power).elim
  · exact term1277.excluded1277
  · exact ((by decide +kernel : ¬IsPrimePow 1278) power).elim
  · exact term1279.excluded1279
  · exact ((by decide +kernel : ¬IsPrimePow 1280) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1281) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1282) power).elim
  · exact term1283.excluded1283
  · exact ((by decide +kernel : ¬IsPrimePow 1284) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1285) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1286) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1287) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1288) power).elim
  · exact term1289.excluded1289
  · exact ((by decide +kernel : ¬IsPrimePow 1290) power).elim
  · exact term1291.excluded1291
  · exact ((by decide +kernel : ¬IsPrimePow 1292) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1293) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1294) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1295) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1296) power).elim
  · exact term1297.excluded1297
  · exact ((by decide +kernel : ¬IsPrimePow 1298) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1299) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1300) power).elim
  · exact term1301.excluded1301
  · exact ((by decide +kernel : ¬IsPrimePow 1302) power).elim
  · exact term1303.excluded1303
  · exact ((by decide +kernel : ¬IsPrimePow 1304) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1305) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1306) power).elim
  · exact term1307.excluded1307
  · exact ((by decide +kernel : ¬IsPrimePow 1308) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1309) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1310) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1311) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1312) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1313) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1314) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1315) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1316) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1317) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1318) power).elim
  · exact term1319.excluded1319
  · exact ((by decide +kernel : ¬IsPrimePow 1320) power).elim
  · exact term1321.excluded1321
  · exact ((by decide +kernel : ¬IsPrimePow 1322) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1323) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1324) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1325) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1326) power).elim
  · exact term1327.excluded1327
  · exact ((by decide +kernel : ¬IsPrimePow 1328) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1329) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1330) power).elim

private def cachedStep := cutSmallCached point cap 1231 1330 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1231) (last:=1330)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1330 : PsiCarry := cutState% cachedStep, 100, small1230

private theorem checked : walk cachedStep 100 small1230 = small1330 := by
  decide +kernel

theorem smallCorrect1330 : SmallCorrect point cap small1330 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 100 smallCorrect1230
  rwa [checked] at exactState

#print axioms smallCorrect1330

end OppermannP2.MobiusChebyshev.Anchor30.Cut
