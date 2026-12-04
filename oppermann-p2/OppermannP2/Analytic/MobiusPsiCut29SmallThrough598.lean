import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough502

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term503

private def stepPoint : ℕ := point/503
private def beginState : IntegerCarry := ⟨cutAt point cap/503+1,0⟩

private def state256 : IntegerCarry := ⟨261,-630⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1021⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1518⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2581⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1365,-2465⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2030,-3417⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3954,-8732⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨76239,-146227⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2061 : IntegerCarry := ⟨1067338,-76⟩

private theorem step2061 : IntegerCarry.advance stepPoint Base18.values 13 state2048 = state2061 := by
  decide +kernel

private theorem through2061 : IntegerCarry.advance stepPoint Base18.values 2061 beginState = state2061 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 13 beginState).trans
    (by rw [through2048,step2061])

theorem excluded503 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 503 = state2061.value :=
  excluded_of_chunks (rounds:=2061) (by decide) through2061 (by decide)

end term503

namespace term509

private def stepPoint : ℕ := point/509
private def beginState : IntegerCarry := ⟨cutAt point cap/509+1,0⟩

private def state256 : IntegerCarry := ⟨261,-574⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-862⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1344⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2521⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1370,-2365⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2053,-3377⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4089,-8846⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨527379,-527356⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2049 : IntegerCarry := ⟨1054757,22⟩

private theorem step2049 : IntegerCarry.advance stepPoint Base18.values 1 state2048 = state2049 := by
  decide +kernel

private theorem through2049 : IntegerCarry.advance stepPoint Base18.values 2049 beginState = state2049 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 1 beginState).trans
    (by rw [through2048,step2049])

theorem excluded509 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 509 = state2049.value :=
  excluded_of_chunks (rounds:=2049) (by decide) through2049 (by decide)

end term509

namespace term512

private def stepPoint : ℕ := point/512
private def beginState : IntegerCarry := ⟨cutAt point cap/512+1,0⟩

private def state256 : IntegerCarry := ⟨260,-513⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-803⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1269⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1028,-2467⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1371,-2330⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2061,-3400⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4145,-8835⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2044 : IntegerCarry := ⟨1048577,66⟩

private theorem step2044 : IntegerCarry.advance stepPoint Base18.values 252 state1792 = state2044 := by
  decide +kernel

private theorem through2044 : IntegerCarry.advance stepPoint Base18.values 2044 beginState = state2044 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 252 beginState).trans
    (by rw [through1792,step2044])

theorem excluded512 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 512 = state2044.value :=
  excluded_of_chunks (rounds:=2044) (by decide) through2044 (by decide)

end term512

namespace term521

private def stepPoint : ℕ := point/521
private def beginState : IntegerCarry := ⟨cutAt point cap/521+1,0⟩

private def state256 : IntegerCarry := ⟨260,-498⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-681⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1109⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1028,-2328⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1380,-2301⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2099,-3617⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4385,-9003⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2026 : IntegerCarry := ⟨1030463,151⟩

private theorem step2026 : IntegerCarry.advance stepPoint Base18.values 234 state1792 = state2026 := by
  decide +kernel

private theorem through2026 : IntegerCarry.advance stepPoint Base18.values 2026 beginState = state2026 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 234 beginState).trans
    (by rw [through1792,step2026])

theorem excluded521 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 521 = state2026.value :=
  excluded_of_chunks (rounds:=2026) (by decide) through2026 (by decide)

end term521

namespace term523

private def stepPoint : ℕ := point/523
private def beginState : IntegerCarry := ⟨cutAt point cap/523+1,0⟩

private def state256 : IntegerCarry := ⟨260,-512⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-697⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1131⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1028,-2338⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1382,-2337⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2108,-3700⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4444,-9023⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2022 : IntegerCarry := ⟨1026522,132⟩

private theorem step2022 : IntegerCarry.advance stepPoint Base18.values 230 state1792 = state2022 := by
  decide +kernel

private theorem through2022 : IntegerCarry.advance stepPoint Base18.values 2022 beginState = state2022 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 230 beginState).trans
    (by rw [through1792,step2022])

theorem excluded523 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 523 = state2022.value :=
  excluded_of_chunks (rounds:=2022) (by decide) through2022 (by decide)

end term523

namespace term529

private def stepPoint : ℕ := point/529
private def beginState : IntegerCarry := ⟨cutAt point cap/529+1,0⟩

private def state256 : IntegerCarry := ⟨260,-539⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-644⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1121⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2291⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1389,-2359⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2137,-3921⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4635,-8118⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2010 : IntegerCarry := ⟨1014879,140⟩

private theorem step2010 : IntegerCarry.advance stepPoint Base18.values 218 state1792 = state2010 := by
  decide +kernel

private theorem through2010 : IntegerCarry.advance stepPoint Base18.values 2010 beginState = state2010 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 218 beginState).trans
    (by rw [through1792,step2010])

theorem excluded529 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 529 = state2010.value :=
  excluded_of_chunks (rounds:=2010) (by decide) through2010 (by decide)

end term529

namespace term541

private def stepPoint : ℕ := point/541
private def beginState : IntegerCarry := ⟨cutAt point cap/541+1,0⟩

private def state256 : IntegerCarry := ⟨260,-816⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-848⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1336⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2415⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1400,-2661⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2191,-4653⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5038,-9822⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1988 : IntegerCarry := ⟨992368,-102⟩

private theorem step1988 : IntegerCarry.advance stepPoint Base18.values 196 state1792 = state1988 := by
  decide +kernel

private theorem through1988 : IntegerCarry.advance stepPoint Base18.values 1988 beginState = state1988 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 196 beginState).trans
    (by rw [through1792,step1988])

theorem excluded541 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 541 = state1988.value :=
  excluded_of_chunks (rounds:=1988) (by decide) through1988 (by decide)

end term541

namespace term547

private def stepPoint : ℕ := point/547
private def beginState : IntegerCarry := ⟨cutAt point cap/547+1,0⟩

private def state256 : IntegerCarry := ⟨260,-757⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-802⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1257⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2284⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1407,-2657⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2221,-4920⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5277,-10971⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1977 : IntegerCarry := ⟨981483,-31⟩

private theorem step1977 : IntegerCarry.advance stepPoint Base18.values 185 state1792 = state1977 := by
  decide +kernel

private theorem through1977 : IntegerCarry.advance stepPoint Base18.values 1977 beginState = state1977 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 185 beginState).trans
    (by rw [through1792,step1977])

theorem excluded547 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 547 = state1977.value :=
  excluded_of_chunks (rounds:=1977) (by decide) through1977 (by decide)

end term547

namespace term557

private def stepPoint : ℕ := point/557
private def beginState : IntegerCarry := ⟨cutAt point cap/557+1,0⟩

private def state256 : IntegerCarry := ⟨260,-774⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-831⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1240⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1030,-2199⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1418,-2961⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2274,-5160⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5738,-12420⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1959 : IntegerCarry := ⟨963862,-35⟩

private theorem step1959 : IntegerCarry.advance stepPoint Base18.values 167 state1792 = state1959 := by
  decide +kernel

private theorem through1959 : IntegerCarry.advance stepPoint Base18.values 1959 beginState = state1959 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 167 beginState).trans
    (by rw [through1792,step1959])

theorem excluded557 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 557 = state1959.value :=
  excluded_of_chunks (rounds:=1959) (by decide) through1959 (by decide)

end term557

namespace term563

private def stepPoint : ℕ := point/563
private def beginState : IntegerCarry := ⟨cutAt point cap/563+1,0⟩

private def state256 : IntegerCarry := ⟨260,-813⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-826⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1252⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1030,-2132⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1424,-3157⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2304,-5084⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨6036,-12328⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1949 : IntegerCarry := ⟨953590,-38⟩

private theorem step1949 : IntegerCarry.advance stepPoint Base18.values 157 state1792 = state1949 := by
  decide +kernel

private theorem through1949 : IntegerCarry.advance stepPoint Base18.values 1949 beginState = state1949 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 157 beginState).trans
    (by rw [through1792,step1949])

theorem excluded563 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 563 = state1949.value :=
  excluded_of_chunks (rounds:=1949) (by decide) through1949 (by decide)

end term563

namespace term569

private def stepPoint : ℕ := point/569
private def beginState : IntegerCarry := ⟨cutAt point cap/569+1,0⟩

private def state256 : IntegerCarry := ⟨260,-754⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-784⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1204⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1032,-2043⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1432,-3323⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2342,-5014⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨6419,-12416⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1938 : IntegerCarry := ⟨943535,9⟩

private theorem step1938 : IntegerCarry.advance stepPoint Base18.values 146 state1792 = state1938 := by
  decide +kernel

private theorem through1938 : IntegerCarry.advance stepPoint Base18.values 1938 beginState = state1938 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 146 beginState).trans
    (by rw [through1792,step1938])

theorem excluded569 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 569 = state1938.value :=
  excluded_of_chunks (rounds:=1938) (by decide) through1938 (by decide)

end term569

namespace term571

private def stepPoint : ℕ := point/571
private def beginState : IntegerCarry := ⟨cutAt point cap/571+1,0⟩

private def state256 : IntegerCarry := ⟨260,-827⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-834⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1251⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1031,-2087⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1434,-3428⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2351,-5057⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨6530,-12433⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1935 : IntegerCarry := ⟨940230,-49⟩

private theorem step1935 : IntegerCarry.advance stepPoint Base18.values 143 state1792 = state1935 := by
  decide +kernel

private theorem through1935 : IntegerCarry.advance stepPoint Base18.values 1935 beginState = state1935 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 143 beginState).trans
    (by rw [through1792,step1935])

theorem excluded571 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 571 = state1935.value :=
  excluded_of_chunks (rounds:=1935) (by decide) through1935 (by decide)

end term571

namespace term577

private def stepPoint : ℕ := point/577
private def beginState : IntegerCarry := ⟨cutAt point cap/577+1,0⟩

private def state256 : IntegerCarry := ⟨260,-836⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-891⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1285⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1032,-2097⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1441,-3575⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2386,-5004⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨6944,-13386⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1925 : IntegerCarry := ⟨930453,-81⟩

private theorem step1925 : IntegerCarry.advance stepPoint Base18.values 133 state1792 = state1925 := by
  decide +kernel

private theorem through1925 : IntegerCarry.advance stepPoint Base18.values 1925 beginState = state1925 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 133 beginState).trans
    (by rw [through1792,step1925])

theorem excluded577 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 577 = state1925.value :=
  excluded_of_chunks (rounds:=1925) (by decide) through1925 (by decide)

end term577

namespace term587

private def stepPoint : ℕ := point/587
private def beginState : IntegerCarry := ⟨cutAt point cap/587+1,0⟩

private def state256 : IntegerCarry := ⟨260,-812⟩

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

private def state768 : IntegerCarry := ⟨772,-1346⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1034,-2081⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1455,-3595⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2453,-5176⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨7818,-15485⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1908 : IntegerCarry := ⟨914602,-82⟩

private theorem step1908 : IntegerCarry.advance stepPoint Base18.values 116 state1792 = state1908 := by
  decide +kernel

private theorem through1908 : IntegerCarry.advance stepPoint Base18.values 1908 beginState = state1908 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 116 beginState).trans
    (by rw [through1792,step1908])

theorem excluded587 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 587 = state1908.value :=
  excluded_of_chunks (rounds:=1908) (by decide) through1908 (by decide)

end term587

namespace term593

private def stepPoint : ℕ := point/593
private def beginState : IntegerCarry := ⟨cutAt point cap/593+1,0⟩

private def state256 : IntegerCarry := ⟨260,-728⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-930⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1311⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1035,-1990⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1463,-3591⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2495,-5108⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨8462,-18427⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1898 : IntegerCarry := ⟨905348,-29⟩

private theorem step1898 : IntegerCarry.advance stepPoint Base18.values 106 state1792 = state1898 := by
  decide +kernel

private theorem through1898 : IntegerCarry.advance stepPoint Base18.values 1898 beginState = state1898 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 106 beginState).trans
    (by rw [through1792,step1898])

theorem excluded593 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 593 = state1898.value :=
  excluded_of_chunks (rounds:=1898) (by decide) through1898 (by decide)

end term593

private def cacheWords : ℕ → ℤ
  | 503 => -76
  | 509 => 22
  | 512 => 66
  | 521 => 151
  | 523 => 132
  | 529 => 140
  | 541 => -102
  | 547 => -31
  | 557 => -35
  | 563 => -38
  | 569 => 9
  | 571 => -49
  | 577 => -81
  | 587 => -82
  | 593 => -29
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 503≤k) (hi : k≤598) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term503.excluded503
  · exact ((by decide +kernel : ¬IsPrimePow 504) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 505) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 506) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 507) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 508) power).elim
  · exact term509.excluded509
  · exact ((by decide +kernel : ¬IsPrimePow 510) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 511) power).elim
  · exact term512.excluded512
  · exact ((by decide +kernel : ¬IsPrimePow 513) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 514) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 515) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 516) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 517) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 518) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 519) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 520) power).elim
  · exact term521.excluded521
  · exact ((by decide +kernel : ¬IsPrimePow 522) power).elim
  · exact term523.excluded523
  · exact ((by decide +kernel : ¬IsPrimePow 524) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 525) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 526) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 527) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 528) power).elim
  · exact term529.excluded529
  · exact ((by decide +kernel : ¬IsPrimePow 530) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 531) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 532) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 533) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 534) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 535) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 536) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 537) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 538) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 539) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 540) power).elim
  · exact term541.excluded541
  · exact ((by decide +kernel : ¬IsPrimePow 542) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 543) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 544) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 545) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 546) power).elim
  · exact term547.excluded547
  · exact ((by decide +kernel : ¬IsPrimePow 548) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 549) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 550) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 551) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 552) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 553) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 554) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 555) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 556) power).elim
  · exact term557.excluded557
  · exact ((by decide +kernel : ¬IsPrimePow 558) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 559) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 560) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 561) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 562) power).elim
  · exact term563.excluded563
  · exact ((by decide +kernel : ¬IsPrimePow 564) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 565) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 566) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 567) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 568) power).elim
  · exact term569.excluded569
  · exact ((by decide +kernel : ¬IsPrimePow 570) power).elim
  · exact term571.excluded571
  · exact ((by decide +kernel : ¬IsPrimePow 572) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 573) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 574) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 575) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 576) power).elim
  · exact term577.excluded577
  · exact ((by decide +kernel : ¬IsPrimePow 578) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 579) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 580) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 581) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 582) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 583) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 584) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 585) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 586) power).elim
  · exact term587.excluded587
  · exact ((by decide +kernel : ¬IsPrimePow 588) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 589) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 590) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 591) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 592) power).elim
  · exact term593.excluded593
  · exact ((by decide +kernel : ¬IsPrimePow 594) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 595) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 596) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 597) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 598) power).elim

private def cachedStep := cutSmallCached point cap 503 598 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=503) (last:=598)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small598 : PsiCarry := cutState% cachedStep, 96, small502

private theorem checked : walk cachedStep 96 small502 = small598 := by
  decide +kernel

theorem smallCorrect598 : SmallCorrect point cap small598 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 96 smallCorrect502
  rwa [checked] at exactState

#print axioms smallCorrect598

end OppermannP2.MobiusChebyshev.Anchor29.Cut
