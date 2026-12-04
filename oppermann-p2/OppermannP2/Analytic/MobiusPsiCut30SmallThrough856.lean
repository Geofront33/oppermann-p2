import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough768

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term769

private def stepPoint : ℕ := point/769
private def beginState : IntegerCarry := ⟨cutAt point cap/769+1,0⟩

private def state256 : IntegerCarry := ⟨262,-580⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨518,-1420⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1303⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1030,-1865⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1296,-3049⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1699,-3254⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2467,-4811⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨4505,-8334⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2304 : IntegerCarry := ⟨25858,-50055⟩

private theorem step2304 : IntegerCarry.advance stepPoint Base18.values 256 state2048 = state2304 := by
  decide +kernel

private theorem through2304 : IntegerCarry.advance stepPoint Base18.values 2304 beginState = state2304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 256 beginState).trans
    (by rw [through2048,step2304])

private def state2357 : IntegerCarry := ⟨1396284,-85⟩

private theorem step2357 : IntegerCarry.advance stepPoint Base18.values 53 state2304 = state2357 := by
  decide +kernel

private theorem through2357 : IntegerCarry.advance stepPoint Base18.values 2357 beginState = state2357 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2304 53 beginState).trans
    (by rw [through2304,step2357])

theorem excluded769 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 769 = state2357.value :=
  excluded_of_chunks (rounds:=2357) (by decide) through2357 (by decide)

end term769

namespace term773

private def stepPoint : ℕ := point/773
private def beginState : IntegerCarry := ⟨cutAt point cap/773+1,0⟩

private def state256 : IntegerCarry := ⟨262,-614⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨518,-1441⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1344⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1030,-1840⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1296,-3118⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1703,-3240⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2481,-4701⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨4570,-8463⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2304 : IntegerCarry := ⟨28939,-58453⟩

private theorem step2304 : IntegerCarry.advance stepPoint Base18.values 256 state2048 = state2304 := by
  decide +kernel

private theorem through2304 : IntegerCarry.advance stepPoint Base18.values 2304 beginState = state2304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 256 beginState).trans
    (by rw [through2048,step2304])

private def state2351 : IntegerCarry := ⟨1389058,-128⟩

private theorem step2351 : IntegerCarry.advance stepPoint Base18.values 47 state2304 = state2351 := by
  decide +kernel

private theorem through2351 : IntegerCarry.advance stepPoint Base18.values 2351 beginState = state2351 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2304 47 beginState).trans
    (by rw [through2304,step2351])

theorem excluded773 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 773 = state2351.value :=
  excluded_of_chunks (rounds:=2351) (by decide) through2351 (by decide)

end term773

namespace term787

private def stepPoint : ℕ := point/787
private def beginState : IntegerCarry := ⟨cutAt point cap/787+1,0⟩

private def state256 : IntegerCarry := ⟨262,-514⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨518,-1218⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1312⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1030,-1675⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1299,-3105⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1717,-3007⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2532,-4183⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨4822,-10285⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2304 : IntegerCarry := ⟨50532,-101466⟩

private theorem step2304 : IntegerCarry.advance stepPoint Base18.values 256 state2048 = state2304 := by
  decide +kernel

private theorem through2304 : IntegerCarry.advance stepPoint Base18.values 2304 beginState = state2304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 256 beginState).trans
    (by rw [through2048,step2304])

private def state2330 : IntegerCarry := ⟨1364348,12⟩

private theorem step2330 : IntegerCarry.advance stepPoint Base18.values 26 state2304 = state2330 := by
  decide +kernel

private theorem through2330 : IntegerCarry.advance stepPoint Base18.values 2330 beginState = state2330 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2304 26 beginState).trans
    (by rw [through2304,step2330])

theorem excluded787 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 787 = state2330.value :=
  excluded_of_chunks (rounds:=2330) (by decide) through2330 (by decide)

end term787

namespace term797

private def stepPoint : ℕ := point/797
private def beginState : IntegerCarry := ⟨cutAt point cap/797+1,0⟩

private def state256 : IntegerCarry := ⟨262,-449⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨518,-1115⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1358⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1030,-1638⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1301,-3139⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1728,-2969⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2572,-4200⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨5027,-10935⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2304 : IntegerCarry := ⟨112270,-223911⟩

private theorem step2304 : IntegerCarry.advance stepPoint Base18.values 256 state2048 = state2304 := by
  decide +kernel

private theorem through2304 : IntegerCarry.advance stepPoint Base18.values 2304 beginState = state2304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 256 beginState).trans
    (by rw [through2048,step2304])

private def state2315 : IntegerCarry := ⟨1347230,45⟩

private theorem step2315 : IntegerCarry.advance stepPoint Base18.values 11 state2304 = state2315 := by
  decide +kernel

private theorem through2315 : IntegerCarry.advance stepPoint Base18.values 2315 beginState = state2315 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2304 11 beginState).trans
    (by rw [through2304,step2315])

theorem excluded797 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 797 = state2315.value :=
  excluded_of_chunks (rounds:=2315) (by decide) through2315 (by decide)

end term797

namespace term809

private def stepPoint : ℕ := point/809
private def beginState : IntegerCarry := ⟨cutAt point cap/809+1,0⟩

private def state256 : IntegerCarry := ⟨262,-440⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨518,-1061⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1406⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1030,-1583⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1303,-3143⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1740,-2984⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2618,-4372⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨5288,-11284⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2298 : IntegerCarry := ⟨1327246,72⟩

private theorem step2298 : IntegerCarry.advance stepPoint Base18.values 250 state2048 = state2298 := by
  decide +kernel

private theorem through2298 : IntegerCarry.advance stepPoint Base18.values 2298 beginState = state2298 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 250 beginState).trans
    (by rw [through2048,step2298])

theorem excluded809 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 809 = state2298.value :=
  excluded_of_chunks (rounds:=2298) (by decide) through2298 (by decide)

end term809

namespace term811

private def stepPoint : ℕ := point/811
private def beginState : IntegerCarry := ⟨cutAt point cap/811+1,0⟩

private def state256 : IntegerCarry := ⟨262,-394⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨518,-1010⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨774,-1396⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1030,-1550⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1304,-3110⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1743,-2972⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2627,-4399⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨5339,-11306⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2295 : IntegerCarry := ⟨1323973,99⟩

private theorem step2295 : IntegerCarry.advance stepPoint Base18.values 247 state2048 = state2295 := by
  decide +kernel

private theorem through2295 : IntegerCarry.advance stepPoint Base18.values 2295 beginState = state2295 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 247 beginState).trans
    (by rw [through2048,step2295])

theorem excluded811 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 811 = state2295.value :=
  excluded_of_chunks (rounds:=2295) (by decide) through2295 (by decide)

end term811

namespace term821

private def stepPoint : ℕ := point/821
private def beginState : IntegerCarry := ⟨cutAt point cap/821+1,0⟩

private def state256 : IntegerCarry := ⟨261,-420⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1049⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1513⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1559⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1304,-3088⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1751,-3038⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2664,-4709⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨5566,-11534⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2282 : IntegerCarry := ⟨1307847,79⟩

private theorem step2282 : IntegerCarry.advance stepPoint Base18.values 234 state2048 = state2282 := by
  decide +kernel

private theorem through2282 : IntegerCarry.advance stepPoint Base18.values 2282 beginState = state2282 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 234 beginState).trans
    (by rw [through2048,step2282])

theorem excluded821 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 821 = state2282.value :=
  excluded_of_chunks (rounds:=2282) (by decide) through2282 (by decide)

end term821

namespace term823

private def stepPoint : ℕ := point/823
private def beginState : IntegerCarry := ⟨cutAt point cap/823+1,0⟩

private def state256 : IntegerCarry := ⟨261,-457⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1083⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1552⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1575⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1305,-3099⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1754,-3092⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2674,-4802⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨5624,-11590⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2279 : IntegerCarry := ⟨1304669,45⟩

private theorem step2279 : IntegerCarry.advance stepPoint Base18.values 231 state2048 = state2279 := by
  decide +kernel

private theorem through2279 : IntegerCarry.advance stepPoint Base18.values 2279 beginState = state2279 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 231 beginState).trans
    (by rw [through2048,step2279])

theorem excluded823 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 823 = state2279.value :=
  excluded_of_chunks (rounds:=2279) (by decide) through2279 (by decide)

end term823

namespace term827

private def stepPoint : ℕ := point/827
private def beginState : IntegerCarry := ⟨cutAt point cap/827+1,0⟩

private def state256 : IntegerCarry := ⟨261,-431⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1068⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1582⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1557⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1307,-3066⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1760,-3103⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2694,-4914⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨5745,-11204⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2273 : IntegerCarry := ⟨1298358,52⟩

private theorem step2273 : IntegerCarry.advance stepPoint Base18.values 225 state2048 = state2273 := by
  decide +kernel

private theorem through2273 : IntegerCarry.advance stepPoint Base18.values 2273 beginState = state2273 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 225 beginState).trans
    (by rw [through2048,step2273])

theorem excluded827 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 827 = state2273.value :=
  excluded_of_chunks (rounds:=2273) (by decide) through2273 (by decide)

end term827

namespace term829

private def stepPoint : ℕ := point/829
private def beginState : IntegerCarry := ⟨cutAt point cap/829+1,0⟩

private def state256 : IntegerCarry := ⟨261,-463⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1113⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1640⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1599⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1306,-3098⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1760,-3145⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2699,-5006⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨5783,-11065⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2271 : IntegerCarry := ⟨1295226,10⟩

private theorem step2271 : IntegerCarry.advance stepPoint Base18.values 223 state2048 = state2271 := by
  decide +kernel

private theorem through2271 : IntegerCarry.advance stepPoint Base18.values 2271 beginState = state2271 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 223 beginState).trans
    (by rw [through2048,step2271])

theorem excluded829 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 829 = state2271.value :=
  excluded_of_chunks (rounds:=2271) (by decide) through2271 (by decide)

end term829

namespace term839

private def stepPoint : ℕ := point/839
private def beginState : IntegerCarry := ⟨cutAt point cap/839+1,0⟩

private def state256 : IntegerCarry := ⟨261,-556⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1216⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1831⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1706⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1309,-3135⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1773,-3281⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2747,-5544⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨6095,-10502⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2257 : IntegerCarry := ⟨1279788,-105⟩

private theorem step2257 : IntegerCarry.advance stepPoint Base18.values 209 state2048 = state2257 := by
  decide +kernel

private theorem through2257 : IntegerCarry.advance stepPoint Base18.values 2257 beginState = state2257 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 209 beginState).trans
    (by rw [through2048,step2257])

theorem excluded839 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 839 = state2257.value :=
  excluded_of_chunks (rounds:=2257) (by decide) through2257 (by decide)

end term839

namespace term841

private def stepPoint : ℕ := point/841
private def beginState : IntegerCarry := ⟨cutAt point cap/841+1,0⟩

private def state256 : IntegerCarry := ⟨261,-494⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1187⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1794⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1661⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1310,-3075⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1776,-3254⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2758,-5605⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨6168,-10671⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2254 : IntegerCarry := ⟨1276745,-59⟩

private theorem step2254 : IntegerCarry.advance stepPoint Base18.values 206 state2048 = state2254 := by
  decide +kernel

private theorem through2254 : IntegerCarry.advance stepPoint Base18.values 2254 beginState = state2254 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 206 beginState).trans
    (by rw [through2048,step2254])

theorem excluded841 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 841 = state2254.value :=
  excluded_of_chunks (rounds:=2254) (by decide) through2254 (by decide)

end term841

namespace term853

private def stepPoint : ℕ := point/853
private def beginState : IntegerCarry := ⟨cutAt point cap/853+1,0⟩

private def state256 : IntegerCarry := ⟨261,-498⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1325⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1997⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1745⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1313,-3042⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1791,-3440⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2817,-6147⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨6591,-13563⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2238 : IntegerCarry := ⟨1258783,-135⟩

private theorem step2238 : IntegerCarry.advance stepPoint Base18.values 190 state2048 = state2238 := by
  decide +kernel

private theorem through2238 : IntegerCarry.advance stepPoint Base18.values 2238 beginState = state2238 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 190 beginState).trans
    (by rw [through2048,step2238])

theorem excluded853 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 853 = state2238.value :=
  excluded_of_chunks (rounds:=2238) (by decide) through2238 (by decide)

end term853

private def cacheWords : ℕ → ℤ
  | 769 => -85
  | 773 => -128
  | 787 => 12
  | 797 => 45
  | 809 => 72
  | 811 => 99
  | 821 => 79
  | 823 => 45
  | 827 => 52
  | 829 => 10
  | 839 => -105
  | 841 => -59
  | 853 => -135
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 769≤k) (hi : k≤856) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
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

private def cachedStep := cutSmallCached point cap 769 856 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=769) (last:=856)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small856 : PsiCarry := cutState% cachedStep, 88, small768

private theorem checked : walk cachedStep 88 small768 = small856 := by
  decide +kernel

theorem smallCorrect856 : SmallCorrect point cap small856 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 88 smallCorrect768
  rwa [checked] at exactState

#print axioms smallCorrect856

end OppermannP2.MobiusChebyshev.Anchor30.Cut
