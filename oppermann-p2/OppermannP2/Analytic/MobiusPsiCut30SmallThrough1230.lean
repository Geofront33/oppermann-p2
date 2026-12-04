import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough1116

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1117

private def stepPoint : ℕ := point/1117
private def beginState : IntegerCarry := ⟨cutAt point cap/1117+1,0⟩

private def state256 : IntegerCarry := ⟨260,-845⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-895⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1304⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1031,-2239⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1420,-3078⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2284,-5204⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5826,-12515⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1956 : IntegerCarry := ⟨961273,-95⟩

private theorem step1956 : IntegerCarry.advance stepPoint Base18.values 164 state1792 = state1956 := by
  decide +kernel

private theorem through1956 : IntegerCarry.advance stepPoint Base18.values 1956 beginState = state1956 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 164 beginState).trans
    (by rw [through1792,step1956])

theorem excluded1117 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1117 = state1956.value :=
  excluded_of_chunks (rounds:=1956) (by decide) through1956 (by decide)

end term1117

namespace term1123

private def stepPoint : ℕ := point/1123
private def beginState : IntegerCarry := ⟨cutAt point cap/1123+1,0⟩

private def state256 : IntegerCarry := ⟨260,-782⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-811⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1229⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1031,-2124⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1423,-3087⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2299,-5077⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5976,-12299⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1951 : IntegerCarry := ⟨956137,-18⟩

private theorem step1951 : IntegerCarry.advance stepPoint Base18.values 159 state1792 = state1951 := by
  decide +kernel

private theorem through1951 : IntegerCarry.advance stepPoint Base18.values 1951 beginState = state1951 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 159 beginState).trans
    (by rw [through1792,step1951])

theorem excluded1123 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1123 = state1951.value :=
  excluded_of_chunks (rounds:=1951) (by decide) through1951 (by decide)

end term1123

namespace term1129

private def stepPoint : ℕ := point/1129
private def beginState : IntegerCarry := ⟨cutAt point cap/1129+1,0⟩

private def state256 : IntegerCarry := ⟨260,-799⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-825⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1237⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1031,-2100⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1426,-3197⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2315,-5073⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨6136,-12442⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1946 : IntegerCarry := ⟨951056,-32⟩

private theorem step1946 : IntegerCarry.advance stepPoint Base18.values 154 state1792 = state1946 := by
  decide +kernel

private theorem through1946 : IntegerCarry.advance stepPoint Base18.values 1946 beginState = state1946 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 154 beginState).trans
    (by rw [through1792,step1946])

theorem excluded1129 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1129 = state1946.value :=
  excluded_of_chunks (rounds:=1946) (by decide) through1946 (by decide)

end term1129

namespace term1151

private def stepPoint : ℕ := point/1151
private def beginState : IntegerCarry := ⟨cutAt point cap/1151+1,0⟩

private def state256 : IntegerCarry := ⟨260,-798⟩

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

private def state768 : IntegerCarry := ⟨772,-1237⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1032,-2064⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1440,-3508⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2380,-4947⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨6860,-13270⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1927 : IntegerCarry := ⟨932878,-33⟩

private theorem step1927 : IntegerCarry.advance stepPoint Base18.values 135 state1792 = state1927 := by
  decide +kernel

private theorem through1927 : IntegerCarry.advance stepPoint Base18.values 1927 beginState = state1927 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 135 beginState).trans
    (by rw [through1792,step1927])

theorem excluded1151 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1151 = state1927.value :=
  excluded_of_chunks (rounds:=1927) (by decide) through1927 (by decide)

end term1151

namespace term1153

private def stepPoint : ℕ := point/1153
private def beginState : IntegerCarry := ⟨cutAt point cap/1153+1,0⟩

private def state256 : IntegerCarry := ⟨260,-839⟩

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

private def state768 : IntegerCarry := ⟨772,-1288⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1032,-2111⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1440,-3571⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2382,-4998⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨6899,-13351⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1926 : IntegerCarry := ⟨931260,-85⟩

private theorem step1926 : IntegerCarry.advance stepPoint Base18.values 134 state1792 = state1926 := by
  decide +kernel

private theorem through1926 : IntegerCarry.advance stepPoint Base18.values 1926 beginState = state1926 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 134 beginState).trans
    (by rw [through1792,step1926])

theorem excluded1153 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1153 = state1926.value :=
  excluded_of_chunks (rounds:=1926) (by decide) through1926 (by decide)

end term1153

namespace term1163

private def stepPoint : ℕ := point/1163
private def beginState : IntegerCarry := ⟨cutAt point cap/1163+1,0⟩

private def state256 : IntegerCarry := ⟨260,-868⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-931⟩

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

private def state1024 : IntegerCarry := ⟨1033,-2106⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1448,-3616⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2417,-5090⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨7328,-14173⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1917 : IntegerCarry := ⟨923252,-100⟩

private theorem step1917 : IntegerCarry.advance stepPoint Base18.values 125 state1792 = state1917 := by
  decide +kernel

private theorem through1917 : IntegerCarry.advance stepPoint Base18.values 1917 beginState = state1917 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 125 beginState).trans
    (by rw [through1792,step1917])

theorem excluded1163 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1163 = state1917.value :=
  excluded_of_chunks (rounds:=1917) (by decide) through1917 (by decide)

end term1163

namespace term1171

private def stepPoint : ℕ := point/1171
private def beginState : IntegerCarry := ⟨cutAt point cap/1171+1,0⟩

private def state256 : IntegerCarry := ⟨260,-848⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-966⟩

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

private def state1024 : IntegerCarry := ⟨1033,-2103⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1451,-3611⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2439,-5163⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨7642,-14763⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1911 : IntegerCarry := ⟨916945,-107⟩

private theorem step1911 : IntegerCarry.advance stepPoint Base18.values 119 state1792 = state1911 := by
  decide +kernel

private theorem through1911 : IntegerCarry.advance stepPoint Base18.values 1911 beginState = state1911 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 119 beginState).trans
    (by rw [through1792,step1911])

theorem excluded1171 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1171 = state1911.value :=
  excluded_of_chunks (rounds:=1911) (by decide) through1911 (by decide)

end term1171

namespace term1181

private def stepPoint : ℕ := point/1181
private def beginState : IntegerCarry := ⟨cutAt point cap/1181+1,0⟩

private def state256 : IntegerCarry := ⟨260,-684⟩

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

private def state768 : IntegerCarry := ⟨772,-1255⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1034,-1947⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1458,-3493⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2471,-5064⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨8118,-17006⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1903 : IntegerCarry := ⟨909181,33⟩

private theorem step1903 : IntegerCarry.advance stepPoint Base18.values 111 state1792 = state1903 := by
  decide +kernel

private theorem through1903 : IntegerCarry.advance stepPoint Base18.values 1903 beginState = state1903 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 111 beginState).trans
    (by rw [through1792,step1903])

theorem excluded1181 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1181 = state1903.value :=
  excluded_of_chunks (rounds:=1903) (by decide) through1903 (by decide)

end term1181

namespace term1187

private def stepPoint : ℕ := point/1187
private def beginState : IntegerCarry := ⟨cutAt point cap/1187+1,0⟩

private def state256 : IntegerCarry := ⟨260,-733⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-958⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1353⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1034,-2022⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1462,-3625⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2492,-5148⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨8455,-18446⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1898 : IntegerCarry := ⟨904585,-65⟩

private theorem step1898 : IntegerCarry.advance stepPoint Base18.values 106 state1792 = state1898 := by
  decide +kernel

private theorem through1898 : IntegerCarry.advance stepPoint Base18.values 1898 beginState = state1898 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 106 beginState).trans
    (by rw [through1792,step1898])

theorem excluded1187 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1187 = state1898.value :=
  excluded_of_chunks (rounds:=1898) (by decide) through1898 (by decide)

end term1187

namespace term1193

private def stepPoint : ℕ := point/1193
private def beginState : IntegerCarry := ⟨cutAt point cap/1193+1,0⟩

private def state256 : IntegerCarry := ⟨260,-709⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-987⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1358⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1035,-1995⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1466,-3617⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2515,-5120⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨8824,-19156⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1893 : IntegerCarry := ⟨900036,-49⟩

private theorem step1893 : IntegerCarry.advance stepPoint Base18.values 101 state1792 = state1893 := by
  decide +kernel

private theorem through1893 : IntegerCarry.advance stepPoint Base18.values 1893 beginState = state1893 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 101 beginState).trans
    (by rw [through1792,step1893])

theorem excluded1193 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1193 = state1893.value :=
  excluded_of_chunks (rounds:=1893) (by decide) through1893 (by decide)

end term1193

namespace term1201

private def stepPoint : ℕ := point/1201
private def beginState : IntegerCarry := ⟨cutAt point cap/1201+1,0⟩

private def state256 : IntegerCarry := ⟨260,-623⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-937⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1313⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1035,-1936⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1471,-3556⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2540,-5039⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨9313,-18420⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1887 : IntegerCarry := ⟨894040,5⟩

private theorem step1887 : IntegerCarry.advance stepPoint Base18.values 95 state1792 = state1887 := by
  decide +kernel

private theorem through1887 : IntegerCarry.advance stepPoint Base18.values 1887 beginState = state1887 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 95 beginState).trans
    (by rw [through1792,step1887])

theorem excluded1201 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1201 = state1887.value :=
  excluded_of_chunks (rounds:=1887) (by decide) through1887 (by decide)

end term1201

namespace term1213

private def stepPoint : ℕ := point/1213
private def beginState : IntegerCarry := ⟨cutAt point cap/1213+1,0⟩

private def state256 : IntegerCarry := ⟨260,-574⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-967⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1332⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1037,-1926⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1481,-3447⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2589,-4819⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨10293,-19045⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1877 : IntegerCarry := ⟨885196,16⟩

private theorem step1877 : IntegerCarry.advance stepPoint Base18.values 85 state1792 = state1877 := by
  decide +kernel

private theorem through1877 : IntegerCarry.advance stepPoint Base18.values 1877 beginState = state1877 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 85 beginState).trans
    (by rw [through1792,step1877])

theorem excluded1213 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1213 = state1877.value :=
  excluded_of_chunks (rounds:=1877) (by decide) through1877 (by decide)

end term1213

namespace term1217

private def stepPoint : ℕ := point/1217
private def beginState : IntegerCarry := ⟨cutAt point cap/1217+1,0⟩

private def state256 : IntegerCarry := ⟨260,-540⟩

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

private def state768 : IntegerCarry := ⟨772,-1313⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1037,-1888⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1483,-3369⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2603,-4728⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨10630,-20312⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1874 : IntegerCarry := ⟨882286,45⟩

private theorem step1874 : IntegerCarry.advance stepPoint Base18.values 82 state1792 = state1874 := by
  decide +kernel

private theorem through1874 : IntegerCarry.advance stepPoint Base18.values 1874 beginState = state1874 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 82 beginState).trans
    (by rw [through1792,step1874])

theorem excluded1217 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1217 = state1874.value :=
  excluded_of_chunks (rounds:=1874) (by decide) through1874 (by decide)

end term1217

namespace term1223

private def stepPoint : ℕ := point/1223
private def beginState : IntegerCarry := ⟨cutAt point cap/1223+1,0⟩

private def state256 : IntegerCarry := ⟨260,-472⟩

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

private def state768 : IntegerCarry := ⟨772,-1314⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1038,-1856⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1489,-3245⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2629,-4621⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨11256,-22629⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1869 : IntegerCarry := ⟨877958,73⟩

private theorem step1869 : IntegerCarry.advance stepPoint Base18.values 77 state1792 = state1869 := by
  decide +kernel

private theorem through1869 : IntegerCarry.advance stepPoint Base18.values 1869 beginState = state1869 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 77 beginState).trans
    (by rw [through1792,step1869])

theorem excluded1223 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1223 = state1869.value :=
  excluded_of_chunks (rounds:=1869) (by decide) through1869 (by decide)

end term1223

namespace term1229

private def stepPoint : ℕ := point/1229
private def beginState : IntegerCarry := ⟨cutAt point cap/1229+1,0⟩

private def state256 : IntegerCarry := ⟨260,-526⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1029⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1400⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1038,-1895⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1491,-3209⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2648,-4633⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨11807,-24235⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1865 : IntegerCarry := ⟨873672,27⟩

private theorem step1865 : IntegerCarry.advance stepPoint Base18.values 73 state1792 = state1865 := by
  decide +kernel

private theorem through1865 : IntegerCarry.advance stepPoint Base18.values 1865 beginState = state1865 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 73 beginState).trans
    (by rw [through1792,step1865])

theorem excluded1229 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1229 = state1865.value :=
  excluded_of_chunks (rounds:=1865) (by decide) through1865 (by decide)

end term1229

private def cacheWords : ℕ → ℤ
  | 1117 => -95
  | 1123 => -18
  | 1129 => -32
  | 1151 => -33
  | 1153 => -85
  | 1163 => -100
  | 1171 => -107
  | 1181 => 33
  | 1187 => -65
  | 1193 => -49
  | 1201 => 5
  | 1213 => 16
  | 1217 => 45
  | 1223 => 73
  | 1229 => 27
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1117≤k) (hi : k≤1230) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1117.excluded1117
  · exact ((by decide +kernel : ¬IsPrimePow 1118) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1119) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1120) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1121) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1122) power).elim
  · exact term1123.excluded1123
  · exact ((by decide +kernel : ¬IsPrimePow 1124) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1125) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1126) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1127) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1128) power).elim
  · exact term1129.excluded1129
  · exact ((by decide +kernel : ¬IsPrimePow 1130) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1131) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1132) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1133) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1134) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1135) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1136) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1137) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1138) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1139) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1140) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1141) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1142) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1143) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1144) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1145) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1146) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1147) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1148) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1149) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1150) power).elim
  · exact term1151.excluded1151
  · exact ((by decide +kernel : ¬IsPrimePow 1152) power).elim
  · exact term1153.excluded1153
  · exact ((by decide +kernel : ¬IsPrimePow 1154) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1155) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1156) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1157) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1158) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1159) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1160) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1161) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1162) power).elim
  · exact term1163.excluded1163
  · exact ((by decide +kernel : ¬IsPrimePow 1164) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1165) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1166) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1167) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1168) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1169) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1170) power).elim
  · exact term1171.excluded1171
  · exact ((by decide +kernel : ¬IsPrimePow 1172) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1173) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1174) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1175) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1176) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1177) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1178) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1179) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1180) power).elim
  · exact term1181.excluded1181
  · exact ((by decide +kernel : ¬IsPrimePow 1182) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1183) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1184) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1185) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1186) power).elim
  · exact term1187.excluded1187
  · exact ((by decide +kernel : ¬IsPrimePow 1188) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1189) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1190) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1191) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1192) power).elim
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

private def cachedStep := cutSmallCached point cap 1117 1230 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1117) (last:=1230)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1230 : PsiCarry := cutState% cachedStep, 114, small1116

private theorem checked : walk cachedStep 114 small1116 = small1230 := by
  decide +kernel

theorem smallCorrect1230 : SmallCorrect point cap small1230 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 114 smallCorrect1116
  rwa [checked] at exactState

#print axioms smallCorrect1230

end OppermannP2.MobiusChebyshev.Anchor30.Cut
