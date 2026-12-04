import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough856

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term857

private def stepPoint : ℕ := point/857
private def beginState : IntegerCarry := ⟨cutAt point cap/857+1,0⟩

private def state256 : IntegerCarry := ⟨261,-448⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1333⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-2019⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1728⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1314,-2992⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1795,-3463⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2835,-6360⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨6737,-14087⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2233 : IntegerCarry := ⟨1252908,-121⟩

private theorem step2233 : IntegerCarry.advance stepPoint Base18.values 185 state2048 = state2233 := by
  decide +kernel

private theorem through2233 : IntegerCarry.advance stepPoint Base18.values 2233 beginState = state2233 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 185 beginState).trans
    (by rw [through2048,step2233])

theorem excluded857 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 857 = state2233.value :=
  excluded_of_chunks (rounds:=2233) (by decide) through2233 (by decide)

end term857

namespace term859

private def stepPoint : ℕ := point/859
private def beginState : IntegerCarry := ⟨cutAt point cap/859+1,0⟩

private def state256 : IntegerCarry := ⟨261,-414⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1314⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-2009⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1705⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1314,-2956⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1796,-3466⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2841,-6408⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨6794,-14284⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2231 : IntegerCarry := ⟨1249991,-93⟩

private theorem step2231 : IntegerCarry.advance stepPoint Base18.values 183 state2048 = state2231 := by
  decide +kernel

private theorem through2231 : IntegerCarry.advance stepPoint Base18.values 2231 beginState = state2231 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 183 beginState).trans
    (by rw [through2048,step2231])

theorem excluded859 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 859 = state2231.value :=
  excluded_of_chunks (rounds:=2231) (by decide) through2231 (by decide)

end term859

namespace term863

private def stepPoint : ℕ := point/863
private def beginState : IntegerCarry := ⟨cutAt point cap/863+1,0⟩

private def state256 : IntegerCarry := ⟨261,-465⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1407⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-2103⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1761⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1316,-2983⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1804,-3634⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2867,-6659⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨6990,-15060⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2225 : IntegerCarry := ⟨1244197,-142⟩

private theorem step2225 : IntegerCarry.advance stepPoint Base18.values 177 state2048 = state2225 := by
  decide +kernel

private theorem through2225 : IntegerCarry.advance stepPoint Base18.values 2225 beginState = state2225 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 177 beginState).trans
    (by rw [through2048,step2225])

theorem excluded863 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 863 = state2225.value :=
  excluded_of_chunks (rounds:=2225) (by decide) through2225 (by decide)

end term863

namespace term877

private def stepPoint : ℕ := point/877
private def beginState : IntegerCarry := ⟨cutAt point cap/877+1,0⟩

private def state256 : IntegerCarry := ⟨261,-314⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1305⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-2008⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1650⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1320,-2689⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1822,-3931⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2944,-6479⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨7653,-15716⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2207 : IntegerCarry := ⟨1224336,6⟩

private theorem step2207 : IntegerCarry.advance stepPoint Base18.values 159 state2048 = state2207 := by
  decide +kernel

private theorem through2207 : IntegerCarry.advance stepPoint Base18.values 2207 beginState = state2207 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 159 beginState).trans
    (by rw [through2048,step2207])

theorem excluded877 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 877 = state2207.value :=
  excluded_of_chunks (rounds:=2207) (by decide) through2207 (by decide)

end term877

namespace term881

private def stepPoint : ℕ := point/881
private def beginState : IntegerCarry := ⟨cutAt point cap/881+1,0⟩

private def state256 : IntegerCarry := ⟨261,-216⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1218⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1931⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1595⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1321,-2570⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1828,-3987⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2966,-6380⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨7864,-15813⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2202 : IntegerCarry := ⟨1218777,87⟩

private theorem step2202 : IntegerCarry.advance stepPoint Base18.values 154 state2048 = state2202 := by
  decide +kernel

private theorem through2202 : IntegerCarry.advance stepPoint Base18.values 2202 beginState = state2202 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 154 beginState).trans
    (by rw [through2048,step2202])

theorem excluded881 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 881 = state2202.value :=
  excluded_of_chunks (rounds:=2202) (by decide) through2202 (by decide)

end term881

namespace term883

private def stepPoint : ℕ := point/883
private def beginState : IntegerCarry := ⟨cutAt point cap/883+1,0⟩

private def state256 : IntegerCarry := ⟨261,-241⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1232⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1940⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1615⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1321,-2569⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1829,-4045⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2974,-6396⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨7948,-15951⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2200 : IntegerCarry := ⟨1216016,72⟩

private theorem step2200 : IntegerCarry.advance stepPoint Base18.values 152 state2048 = state2200 := by
  decide +kernel

private theorem through2200 : IntegerCarry.advance stepPoint Base18.values 2200 beginState = state2200 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 152 beginState).trans
    (by rw [through2048,step2200])

theorem excluded883 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 883 = state2200.value :=
  excluded_of_chunks (rounds:=2200) (by decide) through2200 (by decide)

end term883

namespace term887

private def stepPoint : ℕ := point/887
private def beginState : IntegerCarry := ⟨cutAt point cap/887+1,0⟩

private def state256 : IntegerCarry := ⟨261,-285⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1279⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1984⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1675⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1322,-2596⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1835,-4219⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2997,-6401⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨8180,-15956⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2195 : IntegerCarry := ⟨1210532,43⟩

private theorem step2195 : IntegerCarry.advance stepPoint Base18.values 147 state2048 = state2195 := by
  decide +kernel

private theorem through2195 : IntegerCarry.advance stepPoint Base18.values 2195 beginState = state2195 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 147 beginState).trans
    (by rw [through2048,step2195])

theorem excluded887 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 887 = state2195.value :=
  excluded_of_chunks (rounds:=2195) (by decide) through2195 (by decide)

end term887

namespace term907

private def stepPoint : ℕ := point/907
private def beginState : IntegerCarry := ⟨cutAt point cap/907+1,0⟩

private def state256 : IntegerCarry := ⟨261,-146⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1099⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1813⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1607⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1328,-2404⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1862,-4337⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3116,-6266⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨9548,-18014⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2171 : IntegerCarry := ⟨1183839,181⟩

private theorem step2171 : IntegerCarry.advance stepPoint Base18.values 123 state2048 = state2171 := by
  decide +kernel

private theorem through2171 : IntegerCarry.advance stepPoint Base18.values 2171 beginState = state2171 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 123 beginState).trans
    (by rw [through2048,step2171])

theorem excluded907 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 907 = state2171.value :=
  excluded_of_chunks (rounds:=2171) (by decide) through2171 (by decide)

end term907

namespace term911

private def stepPoint : ℕ := point/911
private def beginState : IntegerCarry := ⟨cutAt point cap/911+1,0⟩

private def state256 : IntegerCarry := ⟨261,-282⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1218⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1943⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1762⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1329,-2526⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1868,-4466⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3144,-6471⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨9905,-19032⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2166 : IntegerCarry := ⟨1178641,48⟩

private theorem step2166 : IntegerCarry.advance stepPoint Base18.values 118 state2048 = state2166 := by
  decide +kernel

private theorem through2166 : IntegerCarry.advance stepPoint Base18.values 2166 beginState = state2166 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 118 beginState).trans
    (by rw [through2048,step2166])

theorem excluded911 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 911 = state2166.value :=
  excluded_of_chunks (rounds:=2166) (by decide) through2166 (by decide)

end term911

namespace term919

private def stepPoint : ℕ := point/919
private def beginState : IntegerCarry := ⟨cutAt point cap/919+1,0⟩

private def state256 : IntegerCarry := ⟨261,-328⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1232⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1981⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-1875⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1333,-2546⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1882,-4574⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3202,-6567⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨10720,-23146⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2156 : IntegerCarry := ⟨1168381,-6⟩

private theorem step2156 : IntegerCarry.advance stepPoint Base18.values 108 state2048 = state2156 := by
  decide +kernel

private theorem through2156 : IntegerCarry.advance stepPoint Base18.values 2156 beginState = state2156 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 108 beginState).trans
    (by rw [through2048,step2156])

theorem excluded919 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 919 = state2156.value :=
  excluded_of_chunks (rounds:=2156) (by decide) through2156 (by decide)

end term919

namespace term929

private def stepPoint : ℕ := point/929
private def beginState : IntegerCarry := ⟨cutAt point cap/929+1,0⟩

private def state256 : IntegerCarry := ⟨261,-485⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1315⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-2111⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2131⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1335,-2649⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1895,-4748⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3265,-6681⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨11794,-24338⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2145 : IntegerCarry := ⟨1155804,-149⟩

private theorem step2145 : IntegerCarry.advance stepPoint Base18.values 97 state2048 = state2145 := by
  decide +kernel

private theorem through2145 : IntegerCarry.advance stepPoint Base18.values 2145 beginState = state2145 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 97 beginState).trans
    (by rw [through2048,step2145])

theorem excluded929 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 929 = state2145.value :=
  excluded_of_chunks (rounds:=2145) (by decide) through2145 (by decide)

end term929

namespace term937

private def stepPoint : ℕ := point/937
private def beginState : IntegerCarry := ⟨cutAt point cap/937+1,0⟩

private def state256 : IntegerCarry := ⟨261,-502⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1243⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-2067⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2196⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1339,-2630⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1910,-4632⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3332,-6441⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨13022,-24335⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2135 : IntegerCarry := ⟨1145936,-117⟩

private theorem step2135 : IntegerCarry.advance stepPoint Base18.values 87 state2048 = state2135 := by
  decide +kernel

private theorem through2135 : IntegerCarry.advance stepPoint Base18.values 2135 beginState = state2135 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 87 beginState).trans
    (by rw [through2048,step2135])

theorem excluded937 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 937 = state2135.value :=
  excluded_of_chunks (rounds:=2135) (by decide) through2135 (by decide)

end term937

namespace term941

private def stepPoint : ℕ := point/941
private def beginState : IntegerCarry := ⟨cutAt point cap/941+1,0⟩

private def state256 : IntegerCarry := ⟨261,-467⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1204⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-2029⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2236⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1340,-2613⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1915,-4545⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3357,-6301⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨13585,-25787⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2131 : IntegerCarry := ⟨1141065,-109⟩

private theorem step2131 : IntegerCarry.advance stepPoint Base18.values 83 state2048 = state2131 := by
  decide +kernel

private theorem through2131 : IntegerCarry.advance stepPoint Base18.values 2131 beginState = state2131 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 83 beginState).trans
    (by rw [through2048,step2131])

theorem excluded941 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 941 = state2131.value :=
  excluded_of_chunks (rounds:=2131) (by decide) through2131 (by decide)

end term941

private def cacheWords : ℕ → ℤ
  | 857 => -121
  | 859 => -93
  | 863 => -142
  | 877 => 6
  | 881 => 87
  | 883 => 72
  | 887 => 43
  | 907 => 181
  | 911 => 48
  | 919 => -6
  | 929 => -149
  | 937 => -117
  | 941 => -109
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 857≤k) (hi : k≤946) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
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
  · exact term919.excluded919
  · exact ((by decide +kernel : ¬IsPrimePow 920) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 921) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 922) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 923) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 924) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 925) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 926) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 927) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 928) power).elim
  · exact term929.excluded929
  · exact ((by decide +kernel : ¬IsPrimePow 930) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 931) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 932) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 933) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 934) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 935) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 936) power).elim
  · exact term937.excluded937
  · exact ((by decide +kernel : ¬IsPrimePow 938) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 939) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 940) power).elim
  · exact term941.excluded941
  · exact ((by decide +kernel : ¬IsPrimePow 942) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 943) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 944) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 945) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 946) power).elim

private def cachedStep := cutSmallCached point cap 857 946 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=857) (last:=946)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small946 : PsiCarry := cutState% cachedStep, 90, small856

private theorem checked : walk cachedStep 90 small856 = small946 := by
  decide +kernel

theorem smallCorrect946 : SmallCorrect point cap small946 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 90 smallCorrect856
  rwa [checked] at exactState

#print axioms smallCorrect946

end OppermannP2.MobiusChebyshev.Anchor30.Cut
