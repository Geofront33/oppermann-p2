import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough3010

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term3011

private def stepPoint : ℕ := point/3011
private def beginState : IntegerCarry := ⟨cutAt point cap/3011+1,0⟩

private def state256 : IntegerCarry := ⟨258,-250⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-728⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨840,-1651⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2111,-4332⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1192 : IntegerCarry := ⟨356607,238⟩

private theorem step1192 : IntegerCarry.advance stepPoint Base18.values 168 state1024 = state1192 := by
  decide +kernel

private theorem through1192 : IntegerCarry.advance stepPoint Base18.values 1192 beginState = state1192 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 168 beginState).trans
    (by rw [through1024,step1192])

theorem excluded3011 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3011 = state1192.value :=
  excluded_of_chunks (rounds:=1192) (by decide) through1192 (by decide)

end term3011

namespace term3019

private def stepPoint : ℕ := point/3019
private def beginState : IntegerCarry := ⟨cutAt point cap/3019+1,0⟩

private def state256 : IntegerCarry := ⟨258,-231⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-735⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨841,-1643⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2130,-4334⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1190 : IntegerCarry := ⟨355662,251⟩

private theorem step1190 : IntegerCarry.advance stepPoint Base18.values 166 state1024 = state1190 := by
  decide +kernel

private theorem through1190 : IntegerCarry.advance stepPoint Base18.values 1190 beginState = state1190 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 166 beginState).trans
    (by rw [through1024,step1190])

theorem excluded3019 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3019 = state1190.value :=
  excluded_of_chunks (rounds:=1190) (by decide) through1190 (by decide)

end term3019

namespace term3023

private def stepPoint : ℕ := point/3023
private def beginState : IntegerCarry := ⟨cutAt point cap/3023+1,0⟩

private def state256 : IntegerCarry := ⟨258,-240⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-746⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨842,-1643⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2140,-4330⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1189 : IntegerCarry := ⟨355191,245⟩

private theorem step1189 : IntegerCarry.advance stepPoint Base18.values 165 state1024 = state1189 := by
  decide +kernel

private theorem through1189 : IntegerCarry.advance stepPoint Base18.values 1189 beginState = state1189 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 165 beginState).trans
    (by rw [through1024,step1189])

theorem excluded3023 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3023 = state1189.value :=
  excluded_of_chunks (rounds:=1189) (by decide) through1189 (by decide)

end term3023

namespace term3037

private def stepPoint : ℕ := point/3037
private def beginState : IntegerCarry := ⟨cutAt point cap/3037+1,0⟩

private def state256 : IntegerCarry := ⟨258,-271⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-799⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨842,-1681⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2156,-4373⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1187 : IntegerCarry := ⟨353554,197⟩

private theorem step1187 : IntegerCarry.advance stepPoint Base18.values 163 state1024 = state1187 := by
  decide +kernel

private theorem through1187 : IntegerCarry.advance stepPoint Base18.values 1187 beginState = state1187 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 163 beginState).trans
    (by rw [through1024,step1187])

theorem excluded3037 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3037 = state1187.value :=
  excluded_of_chunks (rounds:=1187) (by decide) through1187 (by decide)

end term3037

namespace term3041

private def stepPoint : ℕ := point/3041
private def beginState : IntegerCarry := ⟨cutAt point cap/3041+1,0⟩

private def state256 : IntegerCarry := ⟨258,-280⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-821⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨843,-1696⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2167,-4379⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1186 : IntegerCarry := ⟨353089,184⟩

private theorem step1186 : IntegerCarry.advance stepPoint Base18.values 162 state1024 = state1186 := by
  decide +kernel

private theorem through1186 : IntegerCarry.advance stepPoint Base18.values 1186 beginState = state1186 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 162 beginState).trans
    (by rw [through1024,step1186])

theorem excluded3041 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3041 = state1186.value :=
  excluded_of_chunks (rounds:=1186) (by decide) through1186 (by decide)

end term3041

namespace term3049

private def stepPoint : ℕ := point/3049
private def beginState : IntegerCarry := ⟨cutAt point cap/3049+1,0⟩

private def state256 : IntegerCarry := ⟨258,-238⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-790⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨845,-1637⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2188,-4298⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1184 : IntegerCarry := ⟨352162,226⟩

private theorem step1184 : IntegerCarry.advance stepPoint Base18.values 160 state1024 = state1184 := by
  decide +kernel

private theorem through1184 : IntegerCarry.advance stepPoint Base18.values 1184 beginState = state1184 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 160 beginState).trans
    (by rw [through1024,step1184])

theorem excluded3049 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3049 = state1184.value :=
  excluded_of_chunks (rounds:=1184) (by decide) through1184 (by decide)

end term3049

namespace term3061

private def stepPoint : ℕ := point/3061
private def beginState : IntegerCarry := ⟨cutAt point cap/3061+1,0⟩

private def state256 : IntegerCarry := ⟨258,-198⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-794⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨846,-1615⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2207,-4256⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1182 : IntegerCarry := ⟨350782,246⟩

private theorem step1182 : IntegerCarry.advance stepPoint Base18.values 158 state1024 = state1182 := by
  decide +kernel

private theorem through1182 : IntegerCarry.advance stepPoint Base18.values 1182 beginState = state1182 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 158 beginState).trans
    (by rw [through1024,step1182])

theorem excluded3061 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3061 = state1182.value :=
  excluded_of_chunks (rounds:=1182) (by decide) through1182 (by decide)

end term3061

namespace term3067

private def stepPoint : ℕ := point/3067
private def beginState : IntegerCarry := ⟨cutAt point cap/3067+1,0⟩

private def state256 : IntegerCarry := ⟨258,-226⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-824⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨846,-1631⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2216,-4289⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1181 : IntegerCarry := ⟨350096,222⟩

private theorem step1181 : IntegerCarry.advance stepPoint Base18.values 157 state1024 = state1181 := by
  decide +kernel

private theorem through1181 : IntegerCarry.advance stepPoint Base18.values 1181 beginState = state1181 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 157 beginState).trans
    (by rw [through1024,step1181])

theorem excluded3067 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3067 = state1181.value :=
  excluded_of_chunks (rounds:=1181) (by decide) through1181 (by decide)

end term3067

namespace term3079

private def stepPoint : ℕ := point/3079
private def beginState : IntegerCarry := ⟨cutAt point cap/3079+1,0⟩

private def state256 : IntegerCarry := ⟨258,-236⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-853⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨847,-1639⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2236,-4327⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1179 : IntegerCarry := ⟨348731,207⟩

private theorem step1179 : IntegerCarry.advance stepPoint Base18.values 155 state1024 = state1179 := by
  decide +kernel

private theorem through1179 : IntegerCarry.advance stepPoint Base18.values 1179 beginState = state1179 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 155 beginState).trans
    (by rw [through1024,step1179])

theorem excluded3079 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3079 = state1179.value :=
  excluded_of_chunks (rounds:=1179) (by decide) through1179 (by decide)

end term3079

namespace term3083

private def stepPoint : ℕ := point/3083
private def beginState : IntegerCarry := ⟨cutAt point cap/3083+1,0⟩

private def state256 : IntegerCarry := ⟨258,-228⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-869⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨848,-1641⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2247,-4334⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1178 : IntegerCarry := ⟨348279,208⟩

private theorem step1178 : IntegerCarry.advance stepPoint Base18.values 154 state1024 = state1178 := by
  decide +kernel

private theorem through1178 : IntegerCarry.advance stepPoint Base18.values 1178 beginState = state1178 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 154 beginState).trans
    (by rw [through1024,step1178])

theorem excluded3083 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3083 = state1178.value :=
  excluded_of_chunks (rounds:=1178) (by decide) through1178 (by decide)

end term3083

namespace term3089

private def stepPoint : ℕ := point/3089
private def beginState : IntegerCarry := ⟨cutAt point cap/3089+1,0⟩

private def state256 : IntegerCarry := ⟨258,-231⟩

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

private def state768 : IntegerCarry := ⟨848,-1645⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2258,-4361⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1177 : IntegerCarry := ⟨347602,205⟩

private theorem step1177 : IntegerCarry.advance stepPoint Base18.values 153 state1024 = state1177 := by
  decide +kernel

private theorem through1177 : IntegerCarry.advance stepPoint Base18.values 1177 beginState = state1177 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 153 beginState).trans
    (by rw [through1024,step1177])

theorem excluded3089 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3089 = state1177.value :=
  excluded_of_chunks (rounds:=1177) (by decide) through1177 (by decide)

end term3089

namespace term3109

private def stepPoint : ℕ := point/3109
private def beginState : IntegerCarry := ⟨cutAt point cap/3109+1,0⟩

private def state256 : IntegerCarry := ⟨258,-235⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-927⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨851,-1656⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2303,-4398⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1173 : IntegerCarry := ⟨345366,184⟩

private theorem step1173 : IntegerCarry.advance stepPoint Base18.values 149 state1024 = state1173 := by
  decide +kernel

private theorem through1173 : IntegerCarry.advance stepPoint Base18.values 1173 beginState = state1173 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 149 beginState).trans
    (by rw [through1024,step1173])

theorem excluded3109 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3109 = state1173.value :=
  excluded_of_chunks (rounds:=1173) (by decide) through1173 (by decide)

end term3109

namespace term3119

private def stepPoint : ℕ := point/3119
private def beginState : IntegerCarry := ⟨cutAt point cap/3119+1,0⟩

private def state256 : IntegerCarry := ⟨258,-234⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-920⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨853,-1636⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2327,-4351⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1171 : IntegerCarry := ⟨344259,200⟩

private theorem step1171 : IntegerCarry.advance stepPoint Base18.values 147 state1024 = state1171 := by
  decide +kernel

private theorem through1171 : IntegerCarry.advance stepPoint Base18.values 1171 beginState = state1171 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 147 beginState).trans
    (by rw [through1024,step1171])

theorem excluded3119 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3119 = state1171.value :=
  excluded_of_chunks (rounds:=1171) (by decide) through1171 (by decide)

end term3119

namespace term3121

private def stepPoint : ℕ := point/3121
private def beginState : IntegerCarry := ⟨cutAt point cap/3121+1,0⟩

private def state256 : IntegerCarry := ⟨258,-234⟩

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

private def state768 : IntegerCarry := ⟨852,-1640⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2325,-4355⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1171 : IntegerCarry := ⟨344038,190⟩

private theorem step1171 : IntegerCarry.advance stepPoint Base18.values 147 state1024 = state1171 := by
  decide +kernel

private theorem through1171 : IntegerCarry.advance stepPoint Base18.values 1171 beginState = state1171 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 147 beginState).trans
    (by rw [through1024,step1171])

theorem excluded3121 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3121 = state1171.value :=
  excluded_of_chunks (rounds:=1171) (by decide) through1171 (by decide)

end term3121

namespace term3125

private def stepPoint : ℕ := point/3125
private def beginState : IntegerCarry := ⟨cutAt point cap/3125+1,0⟩

private def state256 : IntegerCarry := ⟨258,-244⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-941⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨853,-1647⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2338,-4340⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1170 : IntegerCarry := ⟨343598,187⟩

private theorem step1170 : IntegerCarry.advance stepPoint Base18.values 146 state1024 = state1170 := by
  decide +kernel

private theorem through1170 : IntegerCarry.advance stepPoint Base18.values 1170 beginState = state1170 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 146 beginState).trans
    (by rw [through1024,step1170])

theorem excluded3125 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3125 = state1170.value :=
  excluded_of_chunks (rounds:=1170) (by decide) through1170 (by decide)

end term3125

namespace term3137

private def stepPoint : ℕ := point/3137
private def beginState : IntegerCarry := ⟨cutAt point cap/3137+1,0⟩

private def state256 : IntegerCarry := ⟨258,-226⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-949⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨854,-1626⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2361,-4298⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1168 : IntegerCarry := ⟨342284,197⟩

private theorem step1168 : IntegerCarry.advance stepPoint Base18.values 144 state1024 = state1168 := by
  decide +kernel

private theorem through1168 : IntegerCarry.advance stepPoint Base18.values 1168 beginState = state1168 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 144 beginState).trans
    (by rw [through1024,step1168])

theorem excluded3137 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3137 = state1168.value :=
  excluded_of_chunks (rounds:=1168) (by decide) through1168 (by decide)

end term3137

namespace term3163

private def stepPoint : ℕ := point/3163
private def beginState : IntegerCarry := ⟨cutAt point cap/3163+1,0⟩

private def state256 : IntegerCarry := ⟨258,-233⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1002⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨858,-1614⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2425,-4452⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1163 : IntegerCarry := ⟨339470,187⟩

private theorem step1163 : IntegerCarry.advance stepPoint Base18.values 139 state1024 = state1163 := by
  decide +kernel

private theorem through1163 : IntegerCarry.advance stepPoint Base18.values 1163 beginState = state1163 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 139 beginState).trans
    (by rw [through1024,step1163])

theorem excluded3163 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3163 = state1163.value :=
  excluded_of_chunks (rounds:=1163) (by decide) through1163 (by decide)

end term3163

namespace term3167

private def stepPoint : ℕ := point/3167
private def beginState : IntegerCarry := ⟨cutAt point cap/3167+1,0⟩

private def state256 : IntegerCarry := ⟨258,-213⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-974⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨859,-1577⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2440,-4497⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1162 : IntegerCarry := ⟨339041,210⟩

private theorem step1162 : IntegerCarry.advance stepPoint Base18.values 138 state1024 = state1162 := by
  decide +kernel

private theorem through1162 : IntegerCarry.advance stepPoint Base18.values 1162 beginState = state1162 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 138 beginState).trans
    (by rw [through1024,step1162])

theorem excluded3167 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3167 = state1162.value :=
  excluded_of_chunks (rounds:=1162) (by decide) through1162 (by decide)

end term3167

namespace term3169

private def stepPoint : ℕ := point/3169
private def beginState : IntegerCarry := ⟨cutAt point cap/3169+1,0⟩

private def state256 : IntegerCarry := ⟨258,-196⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-973⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨858,-1568⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2438,-4481⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1162 : IntegerCarry := ⟨338827,219⟩

private theorem step1162 : IntegerCarry.advance stepPoint Base18.values 138 state1024 = state1162 := by
  decide +kernel

private theorem through1162 : IntegerCarry.advance stepPoint Base18.values 1162 beginState = state1162 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 138 beginState).trans
    (by rw [through1024,step1162])

theorem excluded3169 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3169 = state1162.value :=
  excluded_of_chunks (rounds:=1162) (by decide) through1162 (by decide)

end term3169

namespace term3181

private def stepPoint : ℕ := point/3181
private def beginState : IntegerCarry := ⟨cutAt point cap/3181+1,0⟩

private def state256 : IntegerCarry := ⟨258,-227⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1018⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨862,-1596⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2482,-4605⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1159 : IntegerCarry := ⟨337549,187⟩

private theorem step1159 : IntegerCarry.advance stepPoint Base18.values 135 state1024 = state1159 := by
  decide +kernel

private theorem through1159 : IntegerCarry.advance stepPoint Base18.values 1159 beginState = state1159 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 135 beginState).trans
    (by rw [through1024,step1159])

theorem excluded3181 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3181 = state1159.value :=
  excluded_of_chunks (rounds:=1159) (by decide) through1159 (by decide)

end term3181

namespace term3187

private def stepPoint : ℕ := point/3187
private def beginState : IntegerCarry := ⟨cutAt point cap/3187+1,0⟩

private def state256 : IntegerCarry := ⟨258,-261⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1038⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨862,-1606⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2496,-4626⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1158 : IntegerCarry := ⟨336914,176⟩

private theorem step1158 : IntegerCarry.advance stepPoint Base18.values 134 state1024 = state1158 := by
  decide +kernel

private theorem through1158 : IntegerCarry.advance stepPoint Base18.values 1158 beginState = state1158 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 134 beginState).trans
    (by rw [through1024,step1158])

theorem excluded3187 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3187 = state1158.value :=
  excluded_of_chunks (rounds:=1158) (by decide) through1158 (by decide)

end term3187

namespace term3191

private def stepPoint : ℕ := point/3191
private def beginState : IntegerCarry := ⟨cutAt point cap/3191+1,0⟩

private def state256 : IntegerCarry := ⟨258,-234⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1041⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨861,-1606⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2493,-4628⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1158 : IntegerCarry := ⟨336491,166⟩

private theorem step1158 : IntegerCarry.advance stepPoint Base18.values 134 state1024 = state1158 := by
  decide +kernel

private theorem through1158 : IntegerCarry.advance stepPoint Base18.values 1158 beginState = state1158 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 134 beginState).trans
    (by rw [through1024,step1158])

theorem excluded3191 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3191 = state1158.value :=
  excluded_of_chunks (rounds:=1158) (by decide) through1158 (by decide)

end term3191

namespace term3203

private def stepPoint : ℕ := point/3203
private def beginState : IntegerCarry := ⟨cutAt point cap/3203+1,0⟩

private def state256 : IntegerCarry := ⟨258,-292⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1095⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨864,-1654⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2540,-4758⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1155 : IntegerCarry := ⟨335231,132⟩

private theorem step1155 : IntegerCarry.advance stepPoint Base18.values 131 state1024 = state1155 := by
  decide +kernel

private theorem through1155 : IntegerCarry.advance stepPoint Base18.values 1155 beginState = state1155 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 131 beginState).trans
    (by rw [through1024,step1155])

theorem excluded3203 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3203 = state1155.value :=
  excluded_of_chunks (rounds:=1155) (by decide) through1155 (by decide)

end term3203

namespace term3209

private def stepPoint : ℕ := point/3209
private def beginState : IntegerCarry := ⟨cutAt point cap/3209+1,0⟩

private def state256 : IntegerCarry := ⟨258,-297⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1098⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨865,-1658⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2555,-4813⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1154 : IntegerCarry := ⟨334604,125⟩

private theorem step1154 : IntegerCarry.advance stepPoint Base18.values 130 state1024 = state1154 := by
  decide +kernel

private theorem through1154 : IntegerCarry.advance stepPoint Base18.values 1154 beginState = state1154 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 130 beginState).trans
    (by rw [through1024,step1154])

theorem excluded3209 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3209 = state1154.value :=
  excluded_of_chunks (rounds:=1154) (by decide) through1154 (by decide)

end term3209

namespace term3217

private def stepPoint : ℕ := point/3217
private def beginState : IntegerCarry := ⟨cutAt point cap/3217+1,0⟩

private def state256 : IntegerCarry := ⟨258,-304⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1122⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨865,-1676⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2568,-4846⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1153 : IntegerCarry := ⟨333772,117⟩

private theorem step1153 : IntegerCarry.advance stepPoint Base18.values 129 state1024 = state1153 := by
  decide +kernel

private theorem through1153 : IntegerCarry.advance stepPoint Base18.values 1153 beginState = state1153 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 129 beginState).trans
    (by rw [through1024,step1153])

theorem excluded3217 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3217 = state1153.value :=
  excluded_of_chunks (rounds:=1153) (by decide) through1153 (by decide)

end term3217

private def cacheWords : ℕ → ℤ
  | 3011 => 238
  | 3019 => 251
  | 3023 => 245
  | 3037 => 197
  | 3041 => 184
  | 3049 => 226
  | 3061 => 246
  | 3067 => 222
  | 3079 => 207
  | 3083 => 208
  | 3089 => 205
  | 3109 => 184
  | 3119 => 200
  | 3121 => 190
  | 3125 => 187
  | 3137 => 197
  | 3163 => 187
  | 3167 => 210
  | 3169 => 219
  | 3181 => 187
  | 3187 => 176
  | 3191 => 166
  | 3203 => 132
  | 3209 => 125
  | 3217 => 117
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 3011≤k) (hi : k≤3220) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term3011.excluded3011
  · exact ((by decide +kernel : ¬IsPrimePow 3012) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3013) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3014) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3015) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3016) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3017) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3018) power).elim
  · exact term3019.excluded3019
  · exact ((by decide +kernel : ¬IsPrimePow 3020) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3021) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3022) power).elim
  · exact term3023.excluded3023
  · exact ((by decide +kernel : ¬IsPrimePow 3024) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3025) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3026) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3027) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3028) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3029) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3030) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3031) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3032) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3033) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3034) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3035) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3036) power).elim
  · exact term3037.excluded3037
  · exact ((by decide +kernel : ¬IsPrimePow 3038) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3039) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3040) power).elim
  · exact term3041.excluded3041
  · exact ((by decide +kernel : ¬IsPrimePow 3042) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3043) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3044) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3045) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3046) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3047) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3048) power).elim
  · exact term3049.excluded3049
  · exact ((by decide +kernel : ¬IsPrimePow 3050) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3051) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3052) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3053) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3054) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3055) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3056) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3057) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3058) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3059) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3060) power).elim
  · exact term3061.excluded3061
  · exact ((by decide +kernel : ¬IsPrimePow 3062) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3063) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3064) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3065) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3066) power).elim
  · exact term3067.excluded3067
  · exact ((by decide +kernel : ¬IsPrimePow 3068) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3069) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3070) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3071) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3072) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3073) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3074) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3075) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3076) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3077) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3078) power).elim
  · exact term3079.excluded3079
  · exact ((by decide +kernel : ¬IsPrimePow 3080) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3081) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3082) power).elim
  · exact term3083.excluded3083
  · exact ((by decide +kernel : ¬IsPrimePow 3084) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3085) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3086) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3087) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3088) power).elim
  · exact term3089.excluded3089
  · exact ((by decide +kernel : ¬IsPrimePow 3090) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3091) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3092) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3093) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3094) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3095) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3096) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3097) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3098) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3099) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3100) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3101) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3102) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3103) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3104) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3105) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3106) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3107) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3108) power).elim
  · exact term3109.excluded3109
  · exact ((by decide +kernel : ¬IsPrimePow 3110) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3111) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3112) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3113) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3114) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3115) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3116) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3117) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3118) power).elim
  · exact term3119.excluded3119
  · exact ((by decide +kernel : ¬IsPrimePow 3120) power).elim
  · exact term3121.excluded3121
  · exact ((by decide +kernel : ¬IsPrimePow 3122) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3123) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3124) power).elim
  · exact term3125.excluded3125
  · exact ((by decide +kernel : ¬IsPrimePow 3126) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3127) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3128) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3129) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3130) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3131) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3132) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3133) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3134) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3135) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3136) power).elim
  · exact term3137.excluded3137
  · exact ((by decide +kernel : ¬IsPrimePow 3138) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3139) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3140) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3141) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3142) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3143) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3144) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3145) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3146) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3147) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3148) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3149) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3150) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3151) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3152) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3153) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3154) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3155) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3156) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3157) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3158) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3159) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3160) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3161) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3162) power).elim
  · exact term3163.excluded3163
  · exact ((by decide +kernel : ¬IsPrimePow 3164) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3165) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3166) power).elim
  · exact term3167.excluded3167
  · exact ((by decide +kernel : ¬IsPrimePow 3168) power).elim
  · exact term3169.excluded3169
  · exact ((by decide +kernel : ¬IsPrimePow 3170) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3171) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3172) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3173) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3174) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3175) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3176) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3177) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3178) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3179) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3180) power).elim
  · exact term3181.excluded3181
  · exact ((by decide +kernel : ¬IsPrimePow 3182) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3183) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3184) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3185) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3186) power).elim
  · exact term3187.excluded3187
  · exact ((by decide +kernel : ¬IsPrimePow 3188) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3189) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3190) power).elim
  · exact term3191.excluded3191
  · exact ((by decide +kernel : ¬IsPrimePow 3192) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3193) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3194) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3195) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3196) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3197) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3198) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3199) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3200) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3201) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3202) power).elim
  · exact term3203.excluded3203
  · exact ((by decide +kernel : ¬IsPrimePow 3204) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3205) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3206) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3207) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3208) power).elim
  · exact term3209.excluded3209
  · exact ((by decide +kernel : ¬IsPrimePow 3210) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3211) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3212) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3213) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3214) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3215) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3216) power).elim
  · exact term3217.excluded3217
  · exact ((by decide +kernel : ¬IsPrimePow 3218) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3219) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3220) power).elim

private def cachedStep := cutSmallCached point cap 3011 3220 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=3011) (last:=3220)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small3220 : PsiCarry := cutState% cachedStep, 210, small3010

private theorem checked : walk cachedStep 210 small3010 = small3220 := by
  decide +kernel

theorem smallCorrect3220 : SmallCorrect point cap small3220 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 210 smallCorrect3010
  rwa [checked] at exactState

#print axioms smallCorrect3220

end OppermannP2.MobiusChebyshev.Anchor30.Cut
