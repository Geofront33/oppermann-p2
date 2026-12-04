import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough2446

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term2447

private def stepPoint : ℕ := point/2447
private def beginState : IntegerCarry := ⟨cutAt point cap/2447+1,0⟩

private def state256 : IntegerCarry := ⟨258,-501⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-943⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨791,-1398⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1468,-2713⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨10205,-21399⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1322 : IntegerCarry := ⟨438800,13⟩

private theorem step1322 : IntegerCarry.advance stepPoint Base18.values 42 state1280 = state1322 := by
  decide +kernel

private theorem through1322 : IntegerCarry.advance stepPoint Base18.values 1322 beginState = state1322 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 42 beginState).trans
    (by rw [through1280,step1322])

theorem excluded2447 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2447 = state1322.value :=
  excluded_of_chunks (rounds:=1322) (by decide) through1322 (by decide)

end term2447

namespace term2459

private def stepPoint : ℕ := point/2459
private def beginState : IntegerCarry := ⟨cutAt point cap/2459+1,0⟩

private def state256 : IntegerCarry := ⟨258,-479⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-911⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨792,-1332⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1476,-2761⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨10917,-21991⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1319 : IntegerCarry := ⟨436658,52⟩

private theorem step1319 : IntegerCarry.advance stepPoint Base18.values 39 state1280 = state1319 := by
  decide +kernel

private theorem through1319 : IntegerCarry.advance stepPoint Base18.values 1319 beginState = state1319 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 39 beginState).trans
    (by rw [through1280,step1319])

theorem excluded2459 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2459 = state1319.value :=
  excluded_of_chunks (rounds:=1319) (by decide) through1319 (by decide)

end term2459

namespace term2467

private def stepPoint : ℕ := point/2467
private def beginState : IntegerCarry := ⟨cutAt point cap/2467+1,0⟩

private def state256 : IntegerCarry := ⟨258,-504⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-929⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨792,-1340⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1481,-2851⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨11454,-22239⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1317 : IntegerCarry := ⟨435242,26⟩

private theorem step1317 : IntegerCarry.advance stepPoint Base18.values 37 state1280 = state1317 := by
  decide +kernel

private theorem through1317 : IntegerCarry.advance stepPoint Base18.values 1317 beginState = state1317 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 37 beginState).trans
    (by rw [through1280,step1317])

theorem excluded2467 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2467 = state1317.value :=
  excluded_of_chunks (rounds:=1317) (by decide) through1317 (by decide)

end term2467

namespace term2473

private def stepPoint : ℕ := point/2473
private def beginState : IntegerCarry := ⟨cutAt point cap/2473+1,0⟩

private def state256 : IntegerCarry := ⟨258,-515⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-937⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨793,-1341⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1487,-2937⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨12061,-23152⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1315 : IntegerCarry := ⟨434186,6⟩

private theorem step1315 : IntegerCarry.advance stepPoint Base18.values 35 state1280 = state1315 := by
  decide +kernel

private theorem through1315 : IntegerCarry.advance stepPoint Base18.values 1315 beginState = state1315 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 35 beginState).trans
    (by rw [through1280,step1315])

theorem excluded2473 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2473 = state1315.value :=
  excluded_of_chunks (rounds:=1315) (by decide) through1315 (by decide)

end term2473

namespace term2477

private def stepPoint : ℕ := point/2477
private def beginState : IntegerCarry := ⟨cutAt point cap/2477+1,0⟩

private def state256 : IntegerCarry := ⟨258,-529⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-944⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨793,-1339⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1490,-2964⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨12386,-23447⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1314 : IntegerCarry := ⟨433485,16⟩

private theorem step1314 : IntegerCarry.advance stepPoint Base18.values 34 state1280 = state1314 := by
  decide +kernel

private theorem through1314 : IntegerCarry.advance stepPoint Base18.values 1314 beginState = state1314 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 34 beginState).trans
    (by rw [through1280,step1314])

theorem excluded2477 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2477 = state1314.value :=
  excluded_of_chunks (rounds:=1314) (by decide) through1314 (by decide)

end term2477

namespace term2503

private def stepPoint : ℕ := point/2503
private def beginState : IntegerCarry := ⟨cutAt point cap/2503+1,0⟩

private def state256 : IntegerCarry := ⟨258,-657⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1049⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨795,-1412⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1511,-3301⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨15321,-31433⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1307 : IntegerCarry := ⟨428982,-94⟩

private theorem step1307 : IntegerCarry.advance stepPoint Base18.values 27 state1280 = state1307 := by
  decide +kernel

private theorem through1307 : IntegerCarry.advance stepPoint Base18.values 1307 beginState = state1307 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 27 beginState).trans
    (by rw [through1280,step1307])

theorem excluded2503 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2503 = state1307.value :=
  excluded_of_chunks (rounds:=1307) (by decide) through1307 (by decide)

end term2503

namespace term2521

private def stepPoint : ℕ := point/2521
private def beginState : IntegerCarry := ⟨cutAt point cap/2521+1,0⟩

private def state256 : IntegerCarry := ⟨258,-699⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1085⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨795,-1435⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1522,-3402⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨17747,-35135⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1303 : IntegerCarry := ⟨425920,-121⟩

private theorem step1303 : IntegerCarry.advance stepPoint Base18.values 23 state1280 = state1303 := by
  decide +kernel

private theorem through1303 : IntegerCarry.advance stepPoint Base18.values 1303 beginState = state1303 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 23 beginState).trans
    (by rw [through1280,step1303])

theorem excluded2521 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2521 = state1303.value :=
  excluded_of_chunks (rounds:=1303) (by decide) through1303 (by decide)

end term2521

namespace term2531

private def stepPoint : ℕ := point/2531
private def beginState : IntegerCarry := ⟨cutAt point cap/2531+1,0⟩

private def state256 : IntegerCarry := ⟨258,-720⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1085⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨796,-1435⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1532,-3441⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨20202,-39209⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1300 : IntegerCarry := ⟨424237,-121⟩

private theorem step1300 : IntegerCarry.advance stepPoint Base18.values 20 state1280 = state1300 := by
  decide +kernel

private theorem through1300 : IntegerCarry.advance stepPoint Base18.values 1300 beginState = state1300 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 20 beginState).trans
    (by rw [through1280,step1300])

theorem excluded2531 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2531 = state1300.value :=
  excluded_of_chunks (rounds:=1300) (by decide) through1300 (by decide)

end term2531

namespace term2539

private def stepPoint : ℕ := point/2539
private def beginState : IntegerCarry := ⟨cutAt point cap/2539+1,0⟩

private def state256 : IntegerCarry := ⟨258,-758⟩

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

private def state768 : IntegerCarry := ⟨797,-1490⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1538,-3515⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨22258,-45499⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1298 : IntegerCarry := ⟨422900,-173⟩

private theorem step1298 : IntegerCarry.advance stepPoint Base18.values 18 state1280 = state1298 := by
  decide +kernel

private theorem through1298 : IntegerCarry.advance stepPoint Base18.values 1298 beginState = state1298 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 18 beginState).trans
    (by rw [through1280,step1298])

theorem excluded2539 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2539 = state1298.value :=
  excluded_of_chunks (rounds:=1298) (by decide) through1298 (by decide)

end term2539

namespace term2543

private def stepPoint : ℕ := point/2543
private def beginState : IntegerCarry := ⟨cutAt point cap/2543+1,0⟩

private def state256 : IntegerCarry := ⟨258,-791⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1150⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨797,-1502⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1542,-3543⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨23458,-47910⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1297 : IntegerCarry := ⟨422235,-186⟩

private theorem step1297 : IntegerCarry.advance stepPoint Base18.values 17 state1280 = state1297 := by
  decide +kernel

private theorem through1297 : IntegerCarry.advance stepPoint Base18.values 1297 beginState = state1297 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 17 beginState).trans
    (by rw [through1280,step1297])

theorem excluded2543 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2543 = state1297.value :=
  excluded_of_chunks (rounds:=1297) (by decide) through1297 (by decide)

end term2543

namespace term2549

private def stepPoint : ℕ := point/2549
private def beginState : IntegerCarry := ⟨cutAt point cap/2549+1,0⟩

private def state256 : IntegerCarry := ⟨258,-767⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1119⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨797,-1478⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1544,-3532⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨24779,-50523⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1296 : IntegerCarry := ⟨421241,-160⟩

private theorem step1296 : IntegerCarry.advance stepPoint Base18.values 16 state1280 = state1296 := by
  decide +kernel

private theorem through1296 : IntegerCarry.advance stepPoint Base18.values 1296 beginState = state1296 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 16 beginState).trans
    (by rw [through1280,step1296])

theorem excluded2549 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2549 = state1296.value :=
  excluded_of_chunks (rounds:=1296) (by decide) through1296 (by decide)

end term2549

namespace term2551

private def stepPoint : ℕ := point/2551
private def beginState : IntegerCarry := ⟨cutAt point cap/2551+1,0⟩

private def state256 : IntegerCarry := ⟨258,-776⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1101⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨798,-1470⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1548,-3537⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨26307,-52026⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1295 : IntegerCarry := ⟨420911,-154⟩

private theorem step1295 : IntegerCarry.advance stepPoint Base18.values 15 state1280 = state1295 := by
  decide +kernel

private theorem through1295 : IntegerCarry.advance stepPoint Base18.values 1295 beginState = state1295 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 15 beginState).trans
    (by rw [through1280,step1295])

theorem excluded2551 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2551 = state1295.value :=
  excluded_of_chunks (rounds:=1295) (by decide) through1295 (by decide)

end term2551

namespace term2557

private def stepPoint : ℕ := point/2557
private def beginState : IntegerCarry := ⟨cutAt point cap/2557+1,0⟩

private def state256 : IntegerCarry := ⟨258,-746⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1073⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨797,-1444⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1550,-3528⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨27995,-53634⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1294 : IntegerCarry := ⟨419923,-133⟩

private theorem step1294 : IntegerCarry.advance stepPoint Base18.values 14 state1280 = state1294 := by
  decide +kernel

private theorem through1294 : IntegerCarry.advance stepPoint Base18.values 1294 beginState = state1294 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 14 beginState).trans
    (by rw [through1280,step1294])

theorem excluded2557 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2557 = state1294.value :=
  excluded_of_chunks (rounds:=1294) (by decide) through1294 (by decide)

end term2557

namespace term2579

private def stepPoint : ℕ := point/2579
private def beginState : IntegerCarry := ⟨cutAt point cap/2579+1,0⟩

private def state256 : IntegerCarry := ⟨258,-797⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1092⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨800,-1482⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1572,-3573⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨46261,-88713⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1288 : IntegerCarry := ⟨416341,-158⟩

private theorem step1288 : IntegerCarry.advance stepPoint Base18.values 8 state1280 = state1288 := by
  decide +kernel

private theorem through1288 : IntegerCarry.advance stepPoint Base18.values 1288 beginState = state1288 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 8 beginState).trans
    (by rw [through1280,step1288])

theorem excluded2579 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2579 = state1288.value :=
  excluded_of_chunks (rounds:=1288) (by decide) through1288 (by decide)

end term2579

namespace term2591

private def stepPoint : ℕ := point/2591
private def beginState : IntegerCarry := ⟨cutAt point cap/2591+1,0⟩

private def state256 : IntegerCarry := ⟨258,-788⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1071⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨801,-1462⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1582,-3571⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨69069,-124467⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1285 : IntegerCarry := ⟨414413,-144⟩

private theorem step1285 : IntegerCarry.advance stepPoint Base18.values 5 state1280 = state1285 := by
  decide +kernel

private theorem through1285 : IntegerCarry.advance stepPoint Base18.values 1285 beginState = state1285 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 5 beginState).trans
    (by rw [through1280,step1285])

theorem excluded2591 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2591 = state1285.value :=
  excluded_of_chunks (rounds:=1285) (by decide) through1285 (by decide)

end term2591

namespace term2593

private def stepPoint : ℕ := point/2593
private def beginState : IntegerCarry := ⟨cutAt point cap/2593+1,0⟩

private def state256 : IntegerCarry := ⟨258,-795⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1057⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨800,-1462⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1581,-3574⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨69016,-124375⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1285 : IntegerCarry := ⟨414093,-147⟩

private theorem step1285 : IntegerCarry.advance stepPoint Base18.values 5 state1280 = state1285 := by
  decide +kernel

private theorem through1285 : IntegerCarry.advance stepPoint Base18.values 1285 beginState = state1285 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 5 beginState).trans
    (by rw [through1280,step1285])

theorem excluded2593 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2593 = state1285.value :=
  excluded_of_chunks (rounds:=1285) (by decide) through1285 (by decide)

end term2593

namespace term2609

private def stepPoint : ℕ := point/2609
private def beginState : IntegerCarry := ⟨cutAt point cap/2609+1,0⟩

private def state256 : IntegerCarry := ⟨258,-778⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1034⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨801,-1445⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1596,-3586⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨205777,-205902⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1281 : IntegerCarry := ⟨411554,-125⟩

private theorem step1281 : IntegerCarry.advance stepPoint Base18.values 1 state1280 = state1281 := by
  decide +kernel

private theorem through1281 : IntegerCarry.advance stepPoint Base18.values 1281 beginState = state1281 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 1 beginState).trans
    (by rw [through1280,step1281])

theorem excluded2609 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2609 = state1281.value :=
  excluded_of_chunks (rounds:=1281) (by decide) through1281 (by decide)

end term2609

namespace term2617

private def stepPoint : ℕ := point/2617
private def beginState : IntegerCarry := ⟨cutAt point cap/2617+1,0⟩

private def state256 : IntegerCarry := ⟨258,-766⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1006⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨802,-1435⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1603,-3571⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1279 : IntegerCarry := ⟨410295,-101⟩

private theorem step1279 : IntegerCarry.advance stepPoint Base18.values 255 state1024 = state1279 := by
  decide +kernel

private theorem through1279 : IntegerCarry.advance stepPoint Base18.values 1279 beginState = state1279 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 255 beginState).trans
    (by rw [through1024,step1279])

theorem excluded2617 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2617 = state1279.value :=
  excluded_of_chunks (rounds:=1279) (by decide) through1279 (by decide)

end term2617

namespace term2621

private def stepPoint : ℕ := point/2621
private def beginState : IntegerCarry := ⟨cutAt point cap/2621+1,0⟩

private def state256 : IntegerCarry := ⟨258,-738⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-983⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨802,-1413⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1607,-3547⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1278 : IntegerCarry := ⟨409669,-80⟩

private theorem step1278 : IntegerCarry.advance stepPoint Base18.values 254 state1024 = state1278 := by
  decide +kernel

private theorem through1278 : IntegerCarry.advance stepPoint Base18.values 1278 beginState = state1278 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 254 beginState).trans
    (by rw [through1024,step1278])

theorem excluded2621 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2621 = state1278.value :=
  excluded_of_chunks (rounds:=1278) (by decide) through1278 (by decide)

end term2621

namespace term2633

private def stepPoint : ℕ := point/2633
private def beginState : IntegerCarry := ⟨cutAt point cap/2633+1,0⟩

private def state256 : IntegerCarry := ⟨258,-763⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-988⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨803,-1438⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1619,-3561⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1275 : IntegerCarry := ⟨407802,-88⟩

private theorem step1275 : IntegerCarry.advance stepPoint Base18.values 251 state1024 = state1275 := by
  decide +kernel

private theorem through1275 : IntegerCarry.advance stepPoint Base18.values 1275 beginState = state1275 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 251 beginState).trans
    (by rw [through1024,step1275])

theorem excluded2633 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2633 = state1275.value :=
  excluded_of_chunks (rounds:=1275) (by decide) through1275 (by decide)

end term2633

namespace term2647

private def stepPoint : ℕ := point/2647
private def beginState : IntegerCarry := ⟨cutAt point cap/2647+1,0⟩

private def state256 : IntegerCarry := ⟨258,-732⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-960⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨805,-1437⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1636,-3554⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1271 : IntegerCarry := ⟨405645,-65⟩

private theorem step1271 : IntegerCarry.advance stepPoint Base18.values 247 state1024 = state1271 := by
  decide +kernel

private theorem through1271 : IntegerCarry.advance stepPoint Base18.values 1271 beginState = state1271 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 247 beginState).trans
    (by rw [through1024,step1271])

theorem excluded2647 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2647 = state1271.value :=
  excluded_of_chunks (rounds:=1271) (by decide) through1271 (by decide)

end term2647

namespace term2657

private def stepPoint : ℕ := point/2657
private def beginState : IntegerCarry := ⟨cutAt point cap/2657+1,0⟩

private def state256 : IntegerCarry := ⟨258,-719⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-954⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨806,-1446⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1643,-3569⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1269 : IntegerCarry := ⟨404119,-51⟩

private theorem step1269 : IntegerCarry.advance stepPoint Base18.values 245 state1024 = state1269 := by
  decide +kernel

private theorem through1269 : IntegerCarry.advance stepPoint Base18.values 1269 beginState = state1269 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 245 beginState).trans
    (by rw [through1024,step1269])

theorem excluded2657 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2657 = state1269.value :=
  excluded_of_chunks (rounds:=1269) (by decide) through1269 (by decide)

end term2657

namespace term2659

private def stepPoint : ℕ := point/2659
private def beginState : IntegerCarry := ⟨cutAt point cap/2659+1,0⟩

private def state256 : IntegerCarry := ⟨258,-720⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-946⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨807,-1443⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1649,-3571⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1268 : IntegerCarry := ⟨403815,-51⟩

private theorem step1268 : IntegerCarry.advance stepPoint Base18.values 244 state1024 = state1268 := by
  decide +kernel

private theorem through1268 : IntegerCarry.advance stepPoint Base18.values 1268 beginState = state1268 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 244 beginState).trans
    (by rw [through1024,step1268])

theorem excluded2659 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2659 = state1268.value :=
  excluded_of_chunks (rounds:=1268) (by decide) through1268 (by decide)

end term2659

private def cacheWords : ℕ → ℤ
  | 2447 => 13
  | 2459 => 52
  | 2467 => 26
  | 2473 => 6
  | 2477 => 16
  | 2503 => -94
  | 2521 => -121
  | 2531 => -121
  | 2539 => -173
  | 2543 => -186
  | 2549 => -160
  | 2551 => -154
  | 2557 => -133
  | 2579 => -158
  | 2591 => -144
  | 2593 => -147
  | 2609 => -125
  | 2617 => -101
  | 2621 => -80
  | 2633 => -88
  | 2647 => -65
  | 2657 => -51
  | 2659 => -51
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 2447≤k) (hi : k≤2662) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term2447.excluded2447
  · exact ((by decide +kernel : ¬IsPrimePow 2448) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2449) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2450) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2451) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2452) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2453) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2454) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2455) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2456) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2457) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2458) power).elim
  · exact term2459.excluded2459
  · exact ((by decide +kernel : ¬IsPrimePow 2460) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2461) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2462) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2463) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2464) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2465) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2466) power).elim
  · exact term2467.excluded2467
  · exact ((by decide +kernel : ¬IsPrimePow 2468) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2469) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2470) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2471) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2472) power).elim
  · exact term2473.excluded2473
  · exact ((by decide +kernel : ¬IsPrimePow 2474) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2475) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2476) power).elim
  · exact term2477.excluded2477
  · exact ((by decide +kernel : ¬IsPrimePow 2478) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2479) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2480) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2481) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2482) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2483) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2484) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2485) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2486) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2487) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2488) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2489) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2490) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2491) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2492) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2493) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2494) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2495) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2496) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2497) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2498) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2499) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2500) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2501) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2502) power).elim
  · exact term2503.excluded2503
  · exact ((by decide +kernel : ¬IsPrimePow 2504) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2505) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2506) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2507) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2508) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2509) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2510) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2511) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2512) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2513) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2514) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2515) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2516) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2517) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2518) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2519) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2520) power).elim
  · exact term2521.excluded2521
  · exact ((by decide +kernel : ¬IsPrimePow 2522) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2523) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2524) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2525) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2526) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2527) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2528) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2529) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2530) power).elim
  · exact term2531.excluded2531
  · exact ((by decide +kernel : ¬IsPrimePow 2532) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2533) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2534) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2535) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2536) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2537) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2538) power).elim
  · exact term2539.excluded2539
  · exact ((by decide +kernel : ¬IsPrimePow 2540) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2541) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2542) power).elim
  · exact term2543.excluded2543
  · exact ((by decide +kernel : ¬IsPrimePow 2544) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2545) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2546) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2547) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2548) power).elim
  · exact term2549.excluded2549
  · exact ((by decide +kernel : ¬IsPrimePow 2550) power).elim
  · exact term2551.excluded2551
  · exact ((by decide +kernel : ¬IsPrimePow 2552) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2553) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2554) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2555) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2556) power).elim
  · exact term2557.excluded2557
  · exact ((by decide +kernel : ¬IsPrimePow 2558) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2559) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2560) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2561) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2562) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2563) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2564) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2565) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2566) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2567) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2568) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2569) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2570) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2571) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2572) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2573) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2574) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2575) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2576) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2577) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2578) power).elim
  · exact term2579.excluded2579
  · exact ((by decide +kernel : ¬IsPrimePow 2580) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2581) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2582) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2583) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2584) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2585) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2586) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2587) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2588) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2589) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2590) power).elim
  · exact term2591.excluded2591
  · exact ((by decide +kernel : ¬IsPrimePow 2592) power).elim
  · exact term2593.excluded2593
  · exact ((by decide +kernel : ¬IsPrimePow 2594) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2595) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2596) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2597) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2598) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2599) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2600) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2601) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2602) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2603) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2604) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2605) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2606) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2607) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2608) power).elim
  · exact term2609.excluded2609
  · exact ((by decide +kernel : ¬IsPrimePow 2610) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2611) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2612) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2613) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2614) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2615) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2616) power).elim
  · exact term2617.excluded2617
  · exact ((by decide +kernel : ¬IsPrimePow 2618) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2619) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2620) power).elim
  · exact term2621.excluded2621
  · exact ((by decide +kernel : ¬IsPrimePow 2622) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2623) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2624) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2625) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2626) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2627) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2628) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2629) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2630) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2631) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2632) power).elim
  · exact term2633.excluded2633
  · exact ((by decide +kernel : ¬IsPrimePow 2634) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2635) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2636) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2637) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2638) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2639) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2640) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2641) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2642) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2643) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2644) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2645) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2646) power).elim
  · exact term2647.excluded2647
  · exact ((by decide +kernel : ¬IsPrimePow 2648) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2649) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2650) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2651) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2652) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2653) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2654) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2655) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2656) power).elim
  · exact term2657.excluded2657
  · exact ((by decide +kernel : ¬IsPrimePow 2658) power).elim
  · exact term2659.excluded2659
  · exact ((by decide +kernel : ¬IsPrimePow 2660) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2661) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2662) power).elim

private def cachedStep := cutSmallCached point cap 2447 2662 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=2447) (last:=2662)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small2662 : PsiCarry := cutState% cachedStep, 216, small2446

private theorem checked : walk cachedStep 216 small2446 = small2662 := by
  decide +kernel

theorem smallCorrect2662 : SmallCorrect point cap small2662 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 216 smallCorrect2446
  rwa [checked] at exactState

#print axioms smallCorrect2662

end OppermannP2.MobiusChebyshev.Anchor30.Cut
