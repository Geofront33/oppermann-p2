import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough946

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term947

private def stepPoint : ℕ := point/947
private def beginState : IntegerCarry := ⟨cutAt point cap/947+1,0⟩

private def state256 : IntegerCarry := ⟨261,-514⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1171⟩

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

private def state1024 : IntegerCarry := ⟨1029,-2317⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1342,-2612⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1926,-4379⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3405,-6179⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨14726,-29812⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2124 : IntegerCarry := ⟨1133836,-117⟩

private theorem step2124 : IntegerCarry.advance stepPoint Base18.values 76 state2048 = state2124 := by
  decide +kernel

private theorem through2124 : IntegerCarry.advance stepPoint Base18.values 2124 beginState = state2124 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 76 beginState).trans
    (by rw [through2048,step2124])

theorem excluded947 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 947 = state2124.value :=
  excluded_of_chunks (rounds:=2124) (by decide) through2124 (by decide)

end term947

namespace term953

private def stepPoint : ℕ := point/953
private def beginState : IntegerCarry := ⟨cutAt point cap/953+1,0⟩

private def state256 : IntegerCarry := ⟨261,-533⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1179⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-2014⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2394⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1345,-2638⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1936,-4237⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3457,-6197⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨16096,-34017⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2117 : IntegerCarry := ⟨1126697,-139⟩

private theorem step2117 : IntegerCarry.advance stepPoint Base18.values 69 state2048 = state2117 := by
  decide +kernel

private theorem through2117 : IntegerCarry.advance stepPoint Base18.values 2117 beginState = state2117 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 69 beginState).trans
    (by rw [through2048,step2117])

theorem excluded953 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 953 = state2117.value :=
  excluded_of_chunks (rounds:=2117) (by decide) through2117 (by decide)

end term953

namespace term961

private def stepPoint : ℕ := point/961
private def beginState : IntegerCarry := ⟨cutAt point cap/961+1,0⟩

private def state256 : IntegerCarry := ⟨261,-458⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1088⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1899⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2377⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1347,-2584⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1947,-3989⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3514,-6375⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨18022,-35939⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2109 : IntegerCarry := ⟨1117318,-57⟩

private theorem step2109 : IntegerCarry.advance stepPoint Base18.values 61 state2048 = state2109 := by
  decide +kernel

private theorem through2109 : IntegerCarry.advance stepPoint Base18.values 2109 beginState = state2109 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 61 beginState).trans
    (by rw [through2048,step2109])

theorem excluded961 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 961 = state2109.value :=
  excluded_of_chunks (rounds:=2109) (by decide) through2109 (by decide)

end term961

namespace term967

private def stepPoint : ℕ := point/967
private def beginState : IntegerCarry := ⟨cutAt point cap/967+1,0⟩

private def state256 : IntegerCarry := ⟨261,-461⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1051⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1821⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2370⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1350,-2547⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1959,-3803⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3571,-6567⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨20189,-38644⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2102 : IntegerCarry := ⟨1110385,-29⟩

private theorem step2102 : IntegerCarry.advance stepPoint Base18.values 54 state2048 = state2102 := by
  decide +kernel

private theorem through2102 : IntegerCarry.advance stepPoint Base18.values 2102 beginState = state2102 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 54 beginState).trans
    (by rw [through2048,step2102])

theorem excluded967 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 967 = state2102.value :=
  excluded_of_chunks (rounds:=2102) (by decide) through2102 (by decide)

end term967

namespace term971

private def stepPoint : ℕ := point/971
private def beginState : IntegerCarry := ⟨cutAt point cap/971+1,0⟩

private def state256 : IntegerCarry := ⟨261,-497⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1071⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1806⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2402⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1351,-2525⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1965,-3727⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3602,-6629⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨21683,-42410⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2098 : IntegerCarry := ⟨1105811,-41⟩

private theorem step2098 : IntegerCarry.advance stepPoint Base18.values 50 state2048 = state2098 := by
  decide +kernel

private theorem through2098 : IntegerCarry.advance stepPoint Base18.values 2098 beginState = state2098 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 50 beginState).trans
    (by rw [through2048,step2098])

theorem excluded971 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 971 = state2098.value :=
  excluded_of_chunks (rounds:=2098) (by decide) through2098 (by decide)

end term971

namespace term977

private def stepPoint : ℕ := point/977
private def beginState : IntegerCarry := ⟨cutAt point cap/977+1,0⟩

private def state256 : IntegerCarry := ⟨261,-520⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1086⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1784⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2480⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1354,-2541⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1977,-3639⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3664,-6844⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨24978,-51957⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2091 : IntegerCarry := ⟨1099020,-75⟩

private theorem step2091 : IntegerCarry.advance stepPoint Base18.values 43 state2048 = state2091 := by
  decide +kernel

private theorem through2091 : IntegerCarry.advance stepPoint Base18.values 2091 beginState = state2091 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 43 beginState).trans
    (by rw [through2048,step2091])

theorem excluded977 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 977 = state2091.value :=
  excluded_of_chunks (rounds:=2091) (by decide) through2091 (by decide)

end term977

namespace term983

private def stepPoint : ℕ := point/983
private def beginState : IntegerCarry := ⟨cutAt point cap/983+1,0⟩

private def state256 : IntegerCarry := ⟨261,-542⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-1069⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1696⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2488⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1356,-2490⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1987,-3497⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3716,-7283⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨28746,-55941⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2085 : IntegerCarry := ⟨1092312,-60⟩

private theorem step2085 : IntegerCarry.advance stepPoint Base18.values 37 state2048 = state2085 := by
  decide +kernel

private theorem through2085 : IntegerCarry.advance stepPoint Base18.values 2085 beginState = state2085 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 37 beginState).trans
    (by rw [through2048,step2085])

theorem excluded983 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 983 = state2085.value :=
  excluded_of_chunks (rounds:=2085) (by decide) through2085 (by decide)

end term983

namespace term991

private def stepPoint : ℕ := point/991
private def beginState : IntegerCarry := ⟨cutAt point cap/991+1,0⟩

private def state256 : IntegerCarry := ⟨261,-496⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-992⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1554⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2449⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1360,-2396⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2003,-3335⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3802,-8016⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨37362,-77820⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2076 : IntegerCarry := ⟨1083494,1⟩

private theorem step2076 : IntegerCarry.advance stepPoint Base18.values 28 state2048 = state2076 := by
  decide +kernel

private theorem through2076 : IntegerCarry.advance stepPoint Base18.values 2076 beginState = state2076 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 28 beginState).trans
    (by rw [through2048,step2076])

theorem excluded991 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 991 = state2076.value :=
  excluded_of_chunks (rounds:=2076) (by decide) through2076 (by decide)

end term991

namespace term997

private def stepPoint : ℕ := point/997
private def beginState : IntegerCarry := ⟨cutAt point cap/997+1,0⟩

private def state256 : IntegerCarry := ⟨261,-526⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-981⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1511⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2477⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1362,-2389⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2014,-3321⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3861,-8338⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨46825,-92446⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2070 : IntegerCarry := ⟨1076973,-3⟩

private theorem step2070 : IntegerCarry.advance stepPoint Base18.values 22 state2048 = state2070 := by
  decide +kernel

private theorem through2070 : IntegerCarry.advance stepPoint Base18.values 2070 beginState = state2070 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 22 beginState).trans
    (by rw [through2048,step2070])

theorem excluded997 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 997 = state2070.value :=
  excluded_of_chunks (rounds:=2070) (by decide) through2070 (by decide)

end term997

namespace term1009

private def stepPoint : ℕ := point/1009
private def beginState : IntegerCarry := ⟨cutAt point cap/1009+1,0⟩

private def state256 : IntegerCarry := ⟨261,-630⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-996⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1487⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2576⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1367,-2440⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2035,-3422⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3986,-8746⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨96743,-193083⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2058 : IntegerCarry := ⟨1064165,-59⟩

private theorem step2058 : IntegerCarry.advance stepPoint Base18.values 10 state2048 = state2058 := by
  decide +kernel

private theorem through2058 : IntegerCarry.advance stepPoint Base18.values 2058 beginState = state2058 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 10 beginState).trans
    (by rw [through2048,step2058])

theorem excluded1009 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1009 = state2058.value :=
  excluded_of_chunks (rounds:=2058) (by decide) through2058 (by decide)

end term1009

namespace term1013

private def stepPoint : ℕ := point/1013
private def beginState : IntegerCarry := ⟨cutAt point cap/1013+1,0⟩

private def state256 : IntegerCarry := ⟨261,-623⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-973⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1455⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2587⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1368,-2440⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2043,-3422⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4031,-8809⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨151424,-292797⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2054 : IntegerCarry := ⟨1059963,-45⟩

private theorem step2054 : IntegerCarry.advance stepPoint Base18.values 6 state2048 = state2054 := by
  decide +kernel

private theorem through2054 : IntegerCarry.advance stepPoint Base18.values 2054 beginState = state2054 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 6 beginState).trans
    (by rw [through2048,step2054])

theorem excluded1013 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1013 = state2054.value :=
  excluded_of_chunks (rounds:=2054) (by decide) through2054 (by decide)

end term1013

namespace term1019

private def stepPoint : ℕ := point/1019
private def beginState : IntegerCarry := ⟨cutAt point cap/1019+1,0⟩

private def state256 : IntegerCarry := ⟨261,-566⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-860⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1333⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2504⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1371,-2353⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2055,-3369⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4101,-8856⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨1053722,37⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

theorem excluded1019 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1019 = state2048.value :=
  excluded_of_chunks (rounds:=2048) (by decide) through2048 (by decide)

end term1019

namespace term1021

private def stepPoint : ℕ := point/1021
private def beginState : IntegerCarry := ⟨cutAt point cap/1021+1,0⟩

private def state256 : IntegerCarry := ⟨261,-533⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨517,-828⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨773,-1295⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2482⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1372,-2340⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2059,-3381⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4125,-8857⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2046 : IntegerCarry := ⟨1051658,56⟩

private theorem step2046 : IntegerCarry.advance stepPoint Base18.values 254 state1792 = state2046 := by
  decide +kernel

private theorem through2046 : IntegerCarry.advance stepPoint Base18.values 2046 beginState = state2046 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 254 beginState).trans
    (by rw [through1792,step2046])

theorem excluded1021 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1021 = state2046.value :=
  excluded_of_chunks (rounds:=2046) (by decide) through2046 (by decide)

end term1021

namespace term1024

private def stepPoint : ℕ := point/1024
private def beginState : IntegerCarry := ⟨cutAt point cap/1024+1,0⟩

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

theorem excluded1024 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1024 = state2044.value :=
  excluded_of_chunks (rounds:=2044) (by decide) through2044 (by decide)

end term1024

private def cacheWords : ℕ → ℤ
  | 947 => -117
  | 953 => -139
  | 961 => -57
  | 967 => -29
  | 971 => -41
  | 977 => -75
  | 983 => -60
  | 991 => 1
  | 997 => -3
  | 1009 => -59
  | 1013 => -45
  | 1019 => 37
  | 1021 => 56
  | 1024 => 66
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 947≤k) (hi : k≤1030) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term947.excluded947
  · exact ((by decide +kernel : ¬IsPrimePow 948) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 949) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 950) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 951) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 952) power).elim
  · exact term953.excluded953
  · exact ((by decide +kernel : ¬IsPrimePow 954) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 955) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 956) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 957) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 958) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 959) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 960) power).elim
  · exact term961.excluded961
  · exact ((by decide +kernel : ¬IsPrimePow 962) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 963) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 964) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 965) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 966) power).elim
  · exact term967.excluded967
  · exact ((by decide +kernel : ¬IsPrimePow 968) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 969) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 970) power).elim
  · exact term971.excluded971
  · exact ((by decide +kernel : ¬IsPrimePow 972) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 973) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 974) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 975) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 976) power).elim
  · exact term977.excluded977
  · exact ((by decide +kernel : ¬IsPrimePow 978) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 979) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 980) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 981) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 982) power).elim
  · exact term983.excluded983
  · exact ((by decide +kernel : ¬IsPrimePow 984) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 985) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 986) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 987) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 988) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 989) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 990) power).elim
  · exact term991.excluded991
  · exact ((by decide +kernel : ¬IsPrimePow 992) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 993) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 994) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 995) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 996) power).elim
  · exact term997.excluded997
  · exact ((by decide +kernel : ¬IsPrimePow 998) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 999) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1000) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1001) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1002) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1003) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1004) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1005) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1006) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1007) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1008) power).elim
  · exact term1009.excluded1009
  · exact ((by decide +kernel : ¬IsPrimePow 1010) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1011) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1012) power).elim
  · exact term1013.excluded1013
  · exact ((by decide +kernel : ¬IsPrimePow 1014) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1015) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1016) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1017) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1018) power).elim
  · exact term1019.excluded1019
  · exact ((by decide +kernel : ¬IsPrimePow 1020) power).elim
  · exact term1021.excluded1021
  · exact ((by decide +kernel : ¬IsPrimePow 1022) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1023) power).elim
  · exact term1024.excluded1024
  · exact ((by decide +kernel : ¬IsPrimePow 1025) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1026) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1027) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1028) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1029) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1030) power).elim

private def cachedStep := cutSmallCached point cap 947 1030 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=947) (last:=1030)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1030 : PsiCarry := cutState% cachedStep, 84, small946

private theorem checked : walk cachedStep 84 small946 = small1030 := by
  decide +kernel

theorem smallCorrect1030 : SmallCorrect point cap small1030 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 84 smallCorrect946
  rwa [checked] at exactState

#print axioms smallCorrect1030

end OppermannP2.MobiusChebyshev.Anchor30.Cut
