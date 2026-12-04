import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough1866

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1867

private def stepPoint : ℕ := point/1867
private def beginState : IntegerCarry := ⟨cutAt point cap/1867+1,0⟩

private def state256 : IntegerCarry := ⟨259,-612⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1065⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1412⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1174,-2159⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2458,-5167⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1513 : IntegerCarry := ⟨575117,-49⟩

private theorem step1513 : IntegerCarry.advance stepPoint Base18.values 233 state1280 = state1513 := by
  decide +kernel

private theorem through1513 : IntegerCarry.advance stepPoint Base18.values 1513 beginState = state1513 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 233 beginState).trans
    (by rw [through1280,step1513])

theorem excluded1867 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1867 = state1513.value :=
  excluded_of_chunks (rounds:=1513) (by decide) through1513 (by decide)

end term1867

namespace term1871

private def stepPoint : ℕ := point/1871
private def beginState : IntegerCarry := ⟨cutAt point cap/1871+1,0⟩

private def state256 : IntegerCarry := ⟨259,-583⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1047⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1394⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1174,-2140⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2464,-5141⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1512 : IntegerCarry := ⟨573887,-25⟩

private theorem step1512 : IntegerCarry.advance stepPoint Base18.values 232 state1280 = state1512 := by
  decide +kernel

private theorem through1512 : IntegerCarry.advance stepPoint Base18.values 1512 beginState = state1512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 232 beginState).trans
    (by rw [through1280,step1512])

theorem excluded1871 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1871 = state1512.value :=
  excluded_of_chunks (rounds:=1512) (by decide) through1512 (by decide)

end term1871

namespace term1873

private def stepPoint : ℕ := point/1873
private def beginState : IntegerCarry := ⟨cutAt point cap/1873+1,0⟩

private def state256 : IntegerCarry := ⟨259,-615⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1096⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1434⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1175,-2184⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2472,-5165⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1511 : IntegerCarry := ⟨573274,-54⟩

private theorem step1511 : IntegerCarry.advance stepPoint Base18.values 231 state1280 = state1511 := by
  decide +kernel

private theorem through1511 : IntegerCarry.advance stepPoint Base18.values 1511 beginState = state1511 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 231 beginState).trans
    (by rw [through1280,step1511])

theorem excluded1873 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1873 = state1511.value :=
  excluded_of_chunks (rounds:=1511) (by decide) through1511 (by decide)

end term1873

namespace term1877

private def stepPoint : ℕ := point/1877
private def beginState : IntegerCarry := ⟨cutAt point cap/1877+1,0⟩

private def state256 : IntegerCarry := ⟨259,-641⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1134⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1461⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1178,-2224⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2488,-5169⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1509 : IntegerCarry := ⟨572053,-80⟩

private theorem step1509 : IntegerCarry.advance stepPoint Base18.values 229 state1280 = state1509 := by
  decide +kernel

private theorem through1509 : IntegerCarry.advance stepPoint Base18.values 1509 beginState = state1509 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 229 beginState).trans
    (by rw [through1280,step1509])

theorem excluded1877 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1877 = state1509.value :=
  excluded_of_chunks (rounds:=1509) (by decide) through1509 (by decide)

end term1877

namespace term1879

private def stepPoint : ℕ := point/1879
private def beginState : IntegerCarry := ⟨cutAt point cap/1879+1,0⟩

private def state256 : IntegerCarry := ⟨259,-620⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1125⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1457⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1179,-2221⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2496,-5128⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1508 : IntegerCarry := ⟨571444,-68⟩

private theorem step1508 : IntegerCarry.advance stepPoint Base18.values 228 state1280 = state1508 := by
  decide +kernel

private theorem through1508 : IntegerCarry.advance stepPoint Base18.values 1508 beginState = state1508 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 228 beginState).trans
    (by rw [through1280,step1508])

theorem excluded1879 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1879 = state1508.value :=
  excluded_of_chunks (rounds:=1508) (by decide) through1508 (by decide)

end term1879

namespace term1889

private def stepPoint : ℕ := point/1889
private def beginState : IntegerCarry := ⟨cutAt point cap/1889+1,0⟩

private def state256 : IntegerCarry := ⟨259,-630⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1184⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1479⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1182,-2282⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2527,-4993⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1504 : IntegerCarry := ⟨568419,-99⟩

private theorem step1504 : IntegerCarry.advance stepPoint Base18.values 224 state1280 = state1504 := by
  decide +kernel

private theorem through1504 : IntegerCarry.advance stepPoint Base18.values 1504 beginState = state1504 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 224 beginState).trans
    (by rw [through1280,step1504])

theorem excluded1889 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1889 = state1504.value :=
  excluded_of_chunks (rounds:=1504) (by decide) through1504 (by decide)

end term1889

namespace term1901

private def stepPoint : ℕ := point/1901
private def beginState : IntegerCarry := ⟨cutAt point cap/1901+1,0⟩

private def state256 : IntegerCarry := ⟨259,-558⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1153⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1422⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1185,-2271⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2556,-4733⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1500 : IntegerCarry := ⟨564830,-37⟩

private theorem step1500 : IntegerCarry.advance stepPoint Base18.values 220 state1280 = state1500 := by
  decide +kernel

private theorem through1500 : IntegerCarry.advance stepPoint Base18.values 1500 beginState = state1500 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 220 beginState).trans
    (by rw [through1280,step1500])

theorem excluded1901 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1901 = state1500.value :=
  excluded_of_chunks (rounds:=1500) (by decide) through1500 (by decide)

end term1901

namespace term1907

private def stepPoint : ℕ := point/1907
private def beginState : IntegerCarry := ⟨cutAt point cap/1907+1,0⟩

private def state256 : IntegerCarry := ⟨259,-598⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1204⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1458⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1188,-2338⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2583,-4622⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1497 : IntegerCarry := ⟨563053,-69⟩

private theorem step1497 : IntegerCarry.advance stepPoint Base18.values 217 state1280 = state1497 := by
  decide +kernel

private theorem through1497 : IntegerCarry.advance stepPoint Base18.values 1497 beginState = state1497 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 217 beginState).trans
    (by rw [through1280,step1497])

theorem excluded1907 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1907 = state1497.value :=
  excluded_of_chunks (rounds:=1497) (by decide) through1497 (by decide)

end term1907

namespace term1913

private def stepPoint : ℕ := point/1913
private def beginState : IntegerCarry := ⟨cutAt point cap/1913+1,0⟩

private def state256 : IntegerCarry := ⟨259,-527⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1142⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1381⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1190,-2292⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2599,-4498⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1495 : IntegerCarry := ⟨561287,0⟩

private theorem step1495 : IntegerCarry.advance stepPoint Base18.values 215 state1280 = state1495 := by
  decide +kernel

private theorem through1495 : IntegerCarry.advance stepPoint Base18.values 1495 beginState = state1495 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 215 beginState).trans
    (by rw [through1280,step1495])

theorem excluded1913 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1913 = state1495.value :=
  excluded_of_chunks (rounds:=1495) (by decide) through1495 (by decide)

end term1913

namespace term1931

private def stepPoint : ℕ := point/1931
private def beginState : IntegerCarry := ⟨cutAt point cap/1931+1,0⟩

private def state256 : IntegerCarry := ⟨259,-539⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1192⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1407⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1196,-2407⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2661,-4571⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1488 : IntegerCarry := ⟨556055,-27⟩

private theorem step1488 : IntegerCarry.advance stepPoint Base18.values 208 state1280 = state1488 := by
  decide +kernel

private theorem through1488 : IntegerCarry.advance stepPoint Base18.values 1488 beginState = state1488 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 208 beginState).trans
    (by rw [through1280,step1488])

theorem excluded1931 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1931 = state1488.value :=
  excluded_of_chunks (rounds:=1488) (by decide) through1488 (by decide)

end term1931

namespace term1933

private def stepPoint : ℕ := point/1933
private def beginState : IntegerCarry := ⟨cutAt point cap/1933+1,0⟩

private def state256 : IntegerCarry := ⟨259,-541⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1188⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1408⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1198,-2419⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2671,-4598⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1487 : IntegerCarry := ⟨555480,-19⟩

private theorem step1487 : IntegerCarry.advance stepPoint Base18.values 207 state1280 = state1487 := by
  decide +kernel

private theorem through1487 : IntegerCarry.advance stepPoint Base18.values 1487 beginState = state1487 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 207 beginState).trans
    (by rw [through1280,step1487])

theorem excluded1933 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1933 = state1487.value :=
  excluded_of_chunks (rounds:=1487) (by decide) through1487 (by decide)

end term1933

namespace term1949

private def stepPoint : ℕ := point/1949
private def beginState : IntegerCarry := ⟨cutAt point cap/1949+1,0⟩

private def state256 : IntegerCarry := ⟨259,-518⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1203⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1402⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1203,-2468⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2728,-4889⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1481 : IntegerCarry := ⟨550920,-6⟩

private theorem step1481 : IntegerCarry.advance stepPoint Base18.values 201 state1280 = state1481 := by
  decide +kernel

private theorem through1481 : IntegerCarry.advance stepPoint Base18.values 1481 beginState = state1481 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 201 beginState).trans
    (by rw [through1280,step1481])

theorem excluded1949 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1949 = state1481.value :=
  excluded_of_chunks (rounds:=1481) (by decide) through1481 (by decide)

end term1949

namespace term1951

private def stepPoint : ℕ := point/1951
private def beginState : IntegerCarry := ⟨cutAt point cap/1951+1,0⟩

private def state256 : IntegerCarry := ⟨259,-508⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1217⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1416⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1205,-2490⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2739,-4994⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1480 : IntegerCarry := ⟨550355,-17⟩

private theorem step1480 : IntegerCarry.advance stepPoint Base18.values 200 state1280 = state1480 := by
  decide +kernel

private theorem through1480 : IntegerCarry.advance stepPoint Base18.values 1480 beginState = state1480 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 200 beginState).trans
    (by rw [through1280,step1480])

theorem excluded1951 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1951 = state1480.value :=
  excluded_of_chunks (rounds:=1480) (by decide) through1480 (by decide)

end term1951

namespace term1973

private def stepPoint : ℕ := point/1973
private def beginState : IntegerCarry := ⟨cutAt point cap/1973+1,0⟩

private def state256 : IntegerCarry := ⟨259,-395⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1119⟩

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

private def state1024 : IntegerCarry := ⟨1213,-2469⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2820,-5548⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1472 : IntegerCarry := ⟨544218,107⟩

private theorem step1472 : IntegerCarry.advance stepPoint Base18.values 192 state1280 = state1472 := by
  decide +kernel

private theorem through1472 : IntegerCarry.advance stepPoint Base18.values 1472 beginState = state1472 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 192 beginState).trans
    (by rw [through1280,step1472])

theorem excluded1973 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1973 = state1472.value :=
  excluded_of_chunks (rounds:=1472) (by decide) through1472 (by decide)

end term1973

namespace term1979

private def stepPoint : ℕ := point/1979
private def beginState : IntegerCarry := ⟨cutAt point cap/1979+1,0⟩

private def state256 : IntegerCarry := ⟨259,-399⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1125⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1320⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1214,-2486⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2841,-5681⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1470 : IntegerCarry := ⟨542568,105⟩

private theorem step1470 : IntegerCarry.advance stepPoint Base18.values 190 state1280 = state1470 := by
  decide +kernel

private theorem through1470 : IntegerCarry.advance stepPoint Base18.values 1470 beginState = state1470 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 190 beginState).trans
    (by rw [through1280,step1470])

theorem excluded1979 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1979 = state1470.value :=
  excluded_of_chunks (rounds:=1470) (by decide) through1470 (by decide)

end term1979

namespace term1987

private def stepPoint : ℕ := point/1987
private def beginState : IntegerCarry := ⟨cutAt point cap/1987+1,0⟩

private def state256 : IntegerCarry := ⟨259,-378⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1119⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1327⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1218,-2539⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2875,-5808⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1467 : IntegerCarry := ⟨540384,110⟩

private theorem step1467 : IntegerCarry.advance stepPoint Base18.values 187 state1280 = state1467 := by
  decide +kernel

private theorem through1467 : IntegerCarry.advance stepPoint Base18.values 1467 beginState = state1467 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 187 beginState).trans
    (by rw [through1280,step1467])

theorem excluded1987 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1987 = state1467.value :=
  excluded_of_chunks (rounds:=1467) (by decide) through1467 (by decide)

end term1987

namespace term1993

private def stepPoint : ℕ := point/1993
private def beginState : IntegerCarry := ⟨cutAt point cap/1993+1,0⟩

private def state256 : IntegerCarry := ⟨259,-371⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1126⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1323⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1219,-2560⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2897,-5886⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1465 : IntegerCarry := ⟨538757,117⟩

private theorem step1465 : IntegerCarry.advance stepPoint Base18.values 185 state1280 = state1465 := by
  decide +kernel

private theorem through1465 : IntegerCarry.advance stepPoint Base18.values 1465 beginState = state1465 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 185 beginState).trans
    (by rw [through1280,step1465])

theorem excluded1993 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1993 = state1465.value :=
  excluded_of_chunks (rounds:=1465) (by decide) through1465 (by decide)

end term1993

namespace term1997

private def stepPoint : ℕ := point/1997
private def beginState : IntegerCarry := ⟨cutAt point cap/1997+1,0⟩

private def state256 : IntegerCarry := ⟨259,-380⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1132⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1341⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1222,-2608⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2923,-5998⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1463 : IntegerCarry := ⟨537678,106⟩

private theorem step1463 : IntegerCarry.advance stepPoint Base18.values 183 state1280 = state1463 := by
  decide +kernel

private theorem through1463 : IntegerCarry.advance stepPoint Base18.values 1463 beginState = state1463 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 183 beginState).trans
    (by rw [through1280,step1463])

theorem excluded1997 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1997 = state1463.value :=
  excluded_of_chunks (rounds:=1463) (by decide) through1463 (by decide)

end term1997

namespace term1999

private def stepPoint : ℕ := point/1999
private def beginState : IntegerCarry := ⟨cutAt point cap/1999+1,0⟩

private def state256 : IntegerCarry := ⟨259,-358⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1112⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1320⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1224,-2603⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2936,-6039⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1462 : IntegerCarry := ⟨537140,124⟩

private theorem step1462 : IntegerCarry.advance stepPoint Base18.values 182 state1280 = state1462 := by
  decide +kernel

private theorem through1462 : IntegerCarry.advance stepPoint Base18.values 1462 beginState = state1462 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 182 beginState).trans
    (by rw [through1280,step1462])

theorem excluded1999 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1999 = state1462.value :=
  excluded_of_chunks (rounds:=1462) (by decide) through1462 (by decide)

end term1999

namespace term2003

private def stepPoint : ℕ := point/2003
private def beginState : IntegerCarry := ⟨cutAt point cap/2003+1,0⟩

private def state256 : IntegerCarry := ⟨259,-366⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1124⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1354⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1224,-2630⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2946,-6120⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1461 : IntegerCarry := ⟨536067,112⟩

private theorem step1461 : IntegerCarry.advance stepPoint Base18.values 181 state1280 = state1461 := by
  decide +kernel

private theorem through1461 : IntegerCarry.advance stepPoint Base18.values 1461 beginState = state1461 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 181 beginState).trans
    (by rw [through1280,step1461])

theorem excluded2003 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2003 = state1461.value :=
  excluded_of_chunks (rounds:=1461) (by decide) through1461 (by decide)

end term2003

private def cacheWords : ℕ → ℤ
  | 1867 => -49
  | 1871 => -25
  | 1873 => -54
  | 1877 => -80
  | 1879 => -68
  | 1889 => -99
  | 1901 => -37
  | 1907 => -69
  | 1913 => 0
  | 1931 => -27
  | 1933 => -19
  | 1949 => -6
  | 1951 => -17
  | 1973 => 107
  | 1979 => 105
  | 1987 => 110
  | 1993 => 117
  | 1997 => 106
  | 1999 => 124
  | 2003 => 112
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1867≤k) (hi : k≤2010) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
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
  · exact term1889.excluded1889
  · exact ((by decide +kernel : ¬IsPrimePow 1890) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1891) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1892) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1893) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1894) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1895) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1896) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1897) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1898) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1899) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1900) power).elim
  · exact term1901.excluded1901
  · exact ((by decide +kernel : ¬IsPrimePow 1902) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1903) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1904) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1905) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1906) power).elim
  · exact term1907.excluded1907
  · exact ((by decide +kernel : ¬IsPrimePow 1908) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1909) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1910) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1911) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1912) power).elim
  · exact term1913.excluded1913
  · exact ((by decide +kernel : ¬IsPrimePow 1914) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1915) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1916) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1917) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1918) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1919) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1920) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1921) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1922) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1923) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1924) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1925) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1926) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1927) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1928) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1929) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1930) power).elim
  · exact term1931.excluded1931
  · exact ((by decide +kernel : ¬IsPrimePow 1932) power).elim
  · exact term1933.excluded1933
  · exact ((by decide +kernel : ¬IsPrimePow 1934) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1935) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1936) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1937) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1938) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1939) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1940) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1941) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1942) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1943) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1944) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1945) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1946) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1947) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1948) power).elim
  · exact term1949.excluded1949
  · exact ((by decide +kernel : ¬IsPrimePow 1950) power).elim
  · exact term1951.excluded1951
  · exact ((by decide +kernel : ¬IsPrimePow 1952) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1953) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1954) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1955) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1956) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1957) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1958) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1959) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1960) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1961) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1962) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1963) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1964) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1965) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1966) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1967) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1968) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1969) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1970) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1971) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1972) power).elim
  · exact term1973.excluded1973
  · exact ((by decide +kernel : ¬IsPrimePow 1974) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1975) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1976) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1977) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1978) power).elim
  · exact term1979.excluded1979
  · exact ((by decide +kernel : ¬IsPrimePow 1980) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1981) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1982) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1983) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1984) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1985) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1986) power).elim
  · exact term1987.excluded1987
  · exact ((by decide +kernel : ¬IsPrimePow 1988) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1989) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1990) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1991) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1992) power).elim
  · exact term1993.excluded1993
  · exact ((by decide +kernel : ¬IsPrimePow 1994) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1995) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1996) power).elim
  · exact term1997.excluded1997
  · exact ((by decide +kernel : ¬IsPrimePow 1998) power).elim
  · exact term1999.excluded1999
  · exact ((by decide +kernel : ¬IsPrimePow 2000) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2001) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2002) power).elim
  · exact term2003.excluded2003
  · exact ((by decide +kernel : ¬IsPrimePow 2004) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2005) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2006) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2007) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2008) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2009) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2010) power).elim

private def cachedStep := cutSmallCached point cap 1867 2010 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1867) (last:=2010)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small2010 : PsiCarry := cutState% cachedStep, 144, small1866

private theorem checked : walk cachedStep 144 small1866 = small2010 := by
  decide +kernel

theorem smallCorrect2010 : SmallCorrect point cap small2010 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 144 smallCorrect1866
  rwa [checked] at exactState

#print axioms smallCorrect2010

end OppermannP2.MobiusChebyshev.Anchor30.Cut
