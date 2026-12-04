import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough1192

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1193

private def stepPoint : ℕ := point/1193
private def beginState : IntegerCarry := ⟨cutAt point cap/1193+1,0⟩

private def state256 : IntegerCarry := ⟨258,-526⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1037⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨787,-1627⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1425,-2632⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7501,-14866⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1339 : IntegerCarry := ⟨450018,-53⟩

private theorem step1339 : IntegerCarry.advance stepPoint Base18.values 59 state1280 = state1339 := by
  decide +kernel

private theorem through1339 : IntegerCarry.advance stepPoint Base18.values 1339 beginState = state1339 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 59 beginState).trans
    (by rw [through1280,step1339])

theorem excluded1193 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1193 = state1339.value :=
  excluded_of_chunks (rounds:=1339) (by decide) through1339 (by decide)

end term1193

namespace term1201

private def stepPoint : ℕ := point/1201
private def beginState : IntegerCarry := ⟨cutAt point cap/1201+1,0⟩

private def state256 : IntegerCarry := ⟨258,-479⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-972⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨788,-1531⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1433,-2625⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨7983,-15263⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1335 : IntegerCarry := ⟨447020,-7⟩

private theorem step1335 : IntegerCarry.advance stepPoint Base18.values 55 state1280 = state1335 := by
  decide +kernel

private theorem through1335 : IntegerCarry.advance stepPoint Base18.values 1335 beginState = state1335 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 55 beginState).trans
    (by rw [through1280,step1335])

theorem excluded1201 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1201 = state1335.value :=
  excluded_of_chunks (rounds:=1335) (by decide) through1335 (by decide)

end term1201

namespace term1213

private def stepPoint : ℕ := point/1213
private def beginState : IntegerCarry := ⟨cutAt point cap/1213+1,0⟩

private def state256 : IntegerCarry := ⟨258,-457⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-938⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨789,-1442⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1452,-2619⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨9033,-17992⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1328 : IntegerCarry := ⟨442598,28⟩

private theorem step1328 : IntegerCarry.advance stepPoint Base18.values 48 state1280 = state1328 := by
  decide +kernel

private theorem through1328 : IntegerCarry.advance stepPoint Base18.values 1328 beginState = state1328 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 48 beginState).trans
    (by rw [through1280,step1328])

theorem excluded1213 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1213 = state1328.value :=
  excluded_of_chunks (rounds:=1328) (by decide) through1328 (by decide)

end term1213

namespace term1217

private def stepPoint : ℕ := point/1217
private def beginState : IntegerCarry := ⟨cutAt point cap/1217+1,0⟩

private def state256 : IntegerCarry := ⟨258,-465⟩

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

private def state768 : IntegerCarry := ⟨790,-1423⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1456,-2638⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨9387,-19088⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1326 : IntegerCarry := ⟨441143,23⟩

private theorem step1326 : IntegerCarry.advance stepPoint Base18.values 46 state1280 = state1326 := by
  decide +kernel

private theorem through1326 : IntegerCarry.advance stepPoint Base18.values 1326 beginState = state1326 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 46 beginState).trans
    (by rw [through1280,step1326])

theorem excluded1217 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1217 = state1326.value :=
  excluded_of_chunks (rounds:=1326) (by decide) through1326 (by decide)

end term1217

namespace term1223

private def stepPoint : ℕ := point/1223
private def beginState : IntegerCarry := ⟨cutAt point cap/1223+1,0⟩

private def state256 : IntegerCarry := ⟨258,-517⟩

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

private def state768 : IntegerCarry := ⟨790,-1419⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1464,-2698⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨9977,-20715⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1323 : IntegerCarry := ⟨438979,7⟩

private theorem step1323 : IntegerCarry.advance stepPoint Base18.values 43 state1280 = state1323 := by
  decide +kernel

private theorem through1323 : IntegerCarry.advance stepPoint Base18.values 1323 beginState = state1323 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 43 beginState).trans
    (by rw [through1280,step1323])

theorem excluded1223 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1223 = state1323.value :=
  excluded_of_chunks (rounds:=1323) (by decide) through1323 (by decide)

end term1223

namespace term1229

private def stepPoint : ℕ := point/1229
private def beginState : IntegerCarry := ⟨cutAt point cap/1229+1,0⟩

private def state256 : IntegerCarry := ⟨258,-474⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-907⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨792,-1334⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1476,-2765⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨10921,-22005⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1319 : IntegerCarry := ⟨436836,47⟩

private theorem step1319 : IntegerCarry.advance stepPoint Base18.values 39 state1280 = state1319 := by
  decide +kernel

private theorem through1319 : IntegerCarry.advance stepPoint Base18.values 1319 beginState = state1319 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 39 beginState).trans
    (by rw [through1280,step1319])

theorem excluded1229 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1229 = state1319.value :=
  excluded_of_chunks (rounds:=1319) (by decide) through1319 (by decide)

end term1229

namespace term1231

private def stepPoint : ℕ := point/1231
private def beginState : IntegerCarry := ⟨cutAt point cap/1231+1,0⟩

private def state256 : IntegerCarry := ⟨258,-458⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-883⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨792,-1307⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1479,-2773⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨11183,-21949⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1318 : IntegerCarry := ⟨436126,67⟩

private theorem step1318 : IntegerCarry.advance stepPoint Base18.values 38 state1280 = state1318 := by
  decide +kernel

private theorem through1318 : IntegerCarry.advance stepPoint Base18.values 1318 beginState = state1318 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 38 beginState).trans
    (by rw [through1280,step1318])

theorem excluded1231 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1231 = state1318.value :=
  excluded_of_chunks (rounds:=1318) (by decide) through1318 (by decide)

end term1231

namespace term1237

private def stepPoint : ℕ := point/1237
private def beginState : IntegerCarry := ⟨cutAt point cap/1237+1,0⟩

private def state256 : IntegerCarry := ⟨258,-527⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-945⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨792,-1361⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1487,-2941⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨12056,-23136⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1315 : IntegerCarry := ⟨434011,9⟩

private theorem step1315 : IntegerCarry.advance stepPoint Base18.values 35 state1280 = state1315 := by
  decide +kernel

private theorem through1315 : IntegerCarry.advance stepPoint Base18.values 1315 beginState = state1315 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 35 beginState).trans
    (by rw [through1280,step1315])

theorem excluded1237 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1237 = state1315.value :=
  excluded_of_chunks (rounds:=1315) (by decide) through1315 (by decide)

end term1237

namespace term1249

private def stepPoint : ℕ := point/1249
private def beginState : IntegerCarry := ⟨cutAt point cap/1249+1,0⟩

private def state256 : IntegerCarry := ⟨258,-629⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1014⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨794,-1385⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1503,-3202⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨14329,-29951⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1309 : IntegerCarry := ⟨429841,-65⟩

private theorem step1309 : IntegerCarry.advance stepPoint Base18.values 29 state1280 = state1309 := by
  decide +kernel

private theorem through1309 : IntegerCarry.advance stepPoint Base18.values 1309 beginState = state1309 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 29 beginState).trans
    (by rw [through1280,step1309])

theorem excluded1249 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1249 = state1309.value :=
  excluded_of_chunks (rounds:=1309) (by decide) through1309 (by decide)

end term1249

namespace term1259

private def stepPoint : ℕ := point/1259
private def beginState : IntegerCarry := ⟨cutAt point cap/1259+1,0⟩

private def state256 : IntegerCarry := ⟨258,-716⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1106⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨795,-1459⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1518,-3414⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨17058,-33783⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1304 : IntegerCarry := ⟨426427,-146⟩

private theorem step1304 : IntegerCarry.advance stepPoint Base18.values 24 state1280 = state1304 := by
  decide +kernel

private theorem through1304 : IntegerCarry.advance stepPoint Base18.values 1304 beginState = state1304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 24 beginState).trans
    (by rw [through1280,step1304])

theorem excluded1259 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1259 = state1304.value :=
  excluded_of_chunks (rounds:=1304) (by decide) through1304 (by decide)

end term1259

namespace term1277

private def stepPoint : ℕ := point/1277
private def beginState : IntegerCarry := ⟨cutAt point cap/1277+1,0⟩

private def state256 : IntegerCarry := ⟨258,-755⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1100⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨798,-1457⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1552,-3539⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨28028,-53704⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1294 : IntegerCarry := ⟨420416,-141⟩

private theorem step1294 : IntegerCarry.advance stepPoint Base18.values 14 state1280 = state1294 := by
  decide +kernel

private theorem through1294 : IntegerCarry.advance stepPoint Base18.values 1294 beginState = state1294 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 14 beginState).trans
    (by rw [through1280,step1294])

theorem excluded1277 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1277 = state1294.value :=
  excluded_of_chunks (rounds:=1294) (by decide) through1294 (by decide)

end term1277

namespace term1279

private def stepPoint : ℕ := point/1279
private def beginState : IntegerCarry := ⟨cutAt point cap/1279+1,0⟩

private def state256 : IntegerCarry := ⟨258,-748⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1074⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨799,-1442⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1555,-3531⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨29983,-57607⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1293 : IntegerCarry := ⟨419759,-131⟩

private theorem step1293 : IntegerCarry.advance stepPoint Base18.values 13 state1280 = state1293 := by
  decide +kernel

private theorem through1293 : IntegerCarry.advance stepPoint Base18.values 1293 beginState = state1293 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 13 beginState).trans
    (by rw [through1280,step1293])

theorem excluded1279 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1279 = state1293.value :=
  excluded_of_chunks (rounds:=1293) (by decide) through1293 (by decide)

end term1279

namespace term1283

private def stepPoint : ℕ := point/1283
private def beginState : IntegerCarry := ⟨cutAt point cap/1283+1,0⟩

private def state256 : IntegerCarry := ⟨258,-770⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1083⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨799,-1458⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1562,-3550⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨34871,-69703⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1291 : IntegerCarry := ⟨418450,-143⟩

private theorem step1291 : IntegerCarry.advance stepPoint Base18.values 11 state1280 = state1291 := by
  decide +kernel

private theorem through1291 : IntegerCarry.advance stepPoint Base18.values 1291 beginState = state1291 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 11 beginState).trans
    (by rw [through1280,step1291])

theorem excluded1283 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1283 = state1291.value :=
  excluded_of_chunks (rounds:=1291) (by decide) through1291 (by decide)

end term1283

namespace term1289

private def stepPoint : ℕ := point/1289
private def beginState : IntegerCarry := ⟨cutAt point cap/1289+1,0⟩

private def state256 : IntegerCarry := ⟨258,-811⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1096⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨800,-1479⟩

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

private def state1280 : IntegerCarry := ⟨46278,-88744⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1288 : IntegerCarry := ⟨416502,-156⟩

private theorem step1288 : IntegerCarry.advance stepPoint Base18.values 8 state1280 = state1288 := by
  decide +kernel

private theorem through1288 : IntegerCarry.advance stepPoint Base18.values 1288 beginState = state1288 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 8 beginState).trans
    (by rw [through1280,step1288])

theorem excluded1289 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1289 = state1288.value :=
  excluded_of_chunks (rounds:=1288) (by decide) through1288 (by decide)

end term1289

namespace term1291

private def stepPoint : ℕ := point/1291
private def beginState : IntegerCarry := ⟨cutAt point cap/1291+1,0⟩

private def state256 : IntegerCarry := ⟨258,-785⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1084⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨800,-1470⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1576,-3574⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨51983,-100154⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1287 : IntegerCarry := ⟨415857,-150⟩

private theorem step1287 : IntegerCarry.advance stepPoint Base18.values 7 state1280 = state1287 := by
  decide +kernel

private theorem through1287 : IntegerCarry.advance stepPoint Base18.values 1287 beginState = state1287 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 7 beginState).trans
    (by rw [through1280,step1287])

theorem excluded1291 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1291 = state1287.value :=
  excluded_of_chunks (rounds:=1287) (by decide) through1287 (by decide)

end term1291

namespace term1297

private def stepPoint : ℕ := point/1297
private def beginState : IntegerCarry := ⟨cutAt point cap/1297+1,0⟩

private def state256 : IntegerCarry := ⟨258,-814⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1083⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨801,-1481⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1586,-3594⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨82787,-151929⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1284 : IntegerCarry := ⟨413933,-154⟩

private theorem step1284 : IntegerCarry.advance stepPoint Base18.values 4 state1280 = state1284 := by
  decide +kernel

private theorem through1284 : IntegerCarry.advance stepPoint Base18.values 1284 beginState = state1284 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 4 beginState).trans
    (by rw [through1280,step1284])

theorem excluded1297 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1297 = state1284.value :=
  excluded_of_chunks (rounds:=1284) (by decide) through1284 (by decide)

end term1297

namespace term1301

private def stepPoint : ℕ := point/1301
private def beginState : IntegerCarry := ⟨cutAt point cap/1301+1,0⟩

private def state256 : IntegerCarry := ⟨258,-787⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1044⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨802,-1448⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1594,-3576⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨137554,-206454⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1282 : IntegerCarry := ⟨412661,-124⟩

private theorem step1282 : IntegerCarry.advance stepPoint Base18.values 2 state1280 = state1282 := by
  decide +kernel

private theorem through1282 : IntegerCarry.advance stepPoint Base18.values 1282 beginState = state1282 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 2 beginState).trans
    (by rw [through1280,step1282])

theorem excluded1301 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1301 = state1282.value :=
  excluded_of_chunks (rounds:=1282) (by decide) through1282 (by decide)

end term1301

namespace term1303

private def stepPoint : ℕ := point/1303
private def beginState : IntegerCarry := ⟨cutAt point cap/1303+1,0⟩

private def state256 : IntegerCarry := ⟨258,-777⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1025⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨802,-1431⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1598,-3579⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨206014,-206126⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1281 : IntegerCarry := ⟨412027,-113⟩

private theorem step1281 : IntegerCarry.advance stepPoint Base18.values 1 state1280 = state1281 := by
  decide +kernel

private theorem through1281 : IntegerCarry.advance stepPoint Base18.values 1281 beginState = state1281 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 1 beginState).trans
    (by rw [through1280,step1281])

theorem excluded1303 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1303 = state1281.value :=
  excluded_of_chunks (rounds:=1281) (by decide) through1281 (by decide)

end term1303

namespace term1307

private def stepPoint : ℕ := point/1307
private def beginState : IntegerCarry := ⟨cutAt point cap/1307+1,0⟩

private def state256 : IntegerCarry := ⟨258,-782⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1030⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨803,-1456⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1605,-3590⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1279 : IntegerCarry := ⟨410766,-115⟩

private theorem step1279 : IntegerCarry.advance stepPoint Base18.values 255 state1024 = state1279 := by
  decide +kernel

private theorem through1279 : IntegerCarry.advance stepPoint Base18.values 1279 beginState = state1279 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 255 beginState).trans
    (by rw [through1024,step1279])

theorem excluded1307 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1307 = state1279.value :=
  excluded_of_chunks (rounds:=1279) (by decide) through1279 (by decide)

end term1307

namespace term1319

private def stepPoint : ℕ := point/1319
private def beginState : IntegerCarry := ⟨cutAt point cap/1319+1,0⟩

private def state256 : IntegerCarry := ⟨258,-752⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-986⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨805,-1459⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1629,-3576⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1273 : IntegerCarry := ⟨407029,-91⟩

private theorem step1273 : IntegerCarry.advance stepPoint Base18.values 249 state1024 = state1273 := by
  decide +kernel

private theorem through1273 : IntegerCarry.advance stepPoint Base18.values 1273 beginState = state1273 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 249 beginState).trans
    (by rw [through1024,step1273])

theorem excluded1319 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1319 = state1273.value :=
  excluded_of_chunks (rounds:=1273) (by decide) through1273 (by decide)

end term1319

namespace term1321

private def stepPoint : ℕ := point/1321
private def beginState : IntegerCarry := ⟨cutAt point cap/1321+1,0⟩

private def state256 : IntegerCarry := ⟨258,-732⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-968⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨804,-1440⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1626,-3553⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1273 : IntegerCarry := ⟨406413,-70⟩

private theorem step1273 : IntegerCarry.advance stepPoint Base18.values 249 state1024 = state1273 := by
  decide +kernel

private theorem through1273 : IntegerCarry.advance stepPoint Base18.values 1273 beginState = state1273 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 249 beginState).trans
    (by rw [through1024,step1273])

theorem excluded1321 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1321 = state1273.value :=
  excluded_of_chunks (rounds:=1273) (by decide) through1273 (by decide)

end term1321

namespace term1327

private def stepPoint : ℕ := point/1327
private def beginState : IntegerCarry := ⟨cutAt point cap/1327+1,0⟩

private def state256 : IntegerCarry := ⟨258,-710⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-940⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨805,-1422⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1638,-3526⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1270 : IntegerCarry := ⟨404575,-31⟩

private theorem step1270 : IntegerCarry.advance stepPoint Base18.values 246 state1024 = state1270 := by
  decide +kernel

private theorem through1270 : IntegerCarry.advance stepPoint Base18.values 1270 beginState = state1270 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 246 beginState).trans
    (by rw [through1024,step1270])

theorem excluded1327 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1327 = state1270.value :=
  excluded_of_chunks (rounds:=1270) (by decide) through1270 (by decide)

end term1327

private def cacheWords : ℕ → ℤ
  | 1193 => -53
  | 1201 => -7
  | 1213 => 28
  | 1217 => 23
  | 1223 => 7
  | 1229 => 47
  | 1231 => 67
  | 1237 => 9
  | 1249 => -65
  | 1259 => -146
  | 1277 => -141
  | 1279 => -131
  | 1283 => -143
  | 1289 => -156
  | 1291 => -150
  | 1297 => -154
  | 1301 => -124
  | 1303 => -113
  | 1307 => -115
  | 1319 => -91
  | 1321 => -70
  | 1327 => -31
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1193≤k) (hi : k≤1330) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1193.excluded1193
  · exact ((by decide +kernel : ¬IsPrimePow 1194) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1195) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1196) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1197) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1198) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1199) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1200) power).elim
  · exact term1201.excluded1201
  · exact ((by decide +kernel : ¬IsPrimePow 1202) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1203) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1204) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1205) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1206) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1207) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1208) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1209) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1210) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1211) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1212) power).elim
  · exact term1213.excluded1213
  · exact ((by decide +kernel : ¬IsPrimePow 1214) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1215) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1216) power).elim
  · exact term1217.excluded1217
  · exact ((by decide +kernel : ¬IsPrimePow 1218) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1219) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1220) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1221) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1222) power).elim
  · exact term1223.excluded1223
  · exact ((by decide +kernel : ¬IsPrimePow 1224) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1225) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1226) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1227) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1228) power).elim
  · exact term1229.excluded1229
  · exact ((by decide +kernel : ¬IsPrimePow 1230) power).elim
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

private def cachedStep := cutSmallCached point cap 1193 1330 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1193) (last:=1330)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1330 : PsiCarry := cutState% cachedStep, 138, small1192

private theorem checked : walk cachedStep 138 small1192 = small1330 := by
  decide +kernel

theorem smallCorrect1330 : SmallCorrect point cap small1330 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 138 smallCorrect1192
  rwa [checked] at exactState

#print axioms smallCorrect1330

end OppermannP2.MobiusChebyshev.Anchor29.Cut
