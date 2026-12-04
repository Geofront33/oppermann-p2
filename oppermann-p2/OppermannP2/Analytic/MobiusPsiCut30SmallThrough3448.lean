import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough3220

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term3221

private def stepPoint : ℕ := point/3221
private def beginState : IntegerCarry := ⟨cutAt point cap/3221+1,0⟩

private def state256 : IntegerCarry := ⟨258,-307⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1124⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨866,-1683⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2585,-4870⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1152 : IntegerCarry := ⟨333357,110⟩

private theorem step1152 : IntegerCarry.advance stepPoint Base18.values 128 state1024 = state1152 := by
  decide +kernel

private theorem through1152 : IntegerCarry.advance stepPoint Base18.values 1152 beginState = state1152 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 128 beginState).trans
    (by rw [through1024,step1152])

theorem excluded3221 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3221 = state1152.value :=
  excluded_of_chunks (rounds:=1152) (by decide) through1152 (by decide)

end term3221

namespace term3229

private def stepPoint : ℕ := point/3229
private def beginState : IntegerCarry := ⟨cutAt point cap/3229+1,0⟩

private def state256 : IntegerCarry := ⟨258,-280⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1109⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨866,-1657⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2598,-4870⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1151 : IntegerCarry := ⟨332531,133⟩

private theorem step1151 : IntegerCarry.advance stepPoint Base18.values 127 state1024 = state1151 := by
  decide +kernel

private theorem through1151 : IntegerCarry.advance stepPoint Base18.values 1151 beginState = state1151 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 127 beginState).trans
    (by rw [through1024,step1151])

theorem excluded3229 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3229 = state1151.value :=
  excluded_of_chunks (rounds:=1151) (by decide) through1151 (by decide)

end term3229

namespace term3251

private def stepPoint : ℕ := point/3251
private def beginState : IntegerCarry := ⟨cutAt point cap/3251+1,0⟩

private def state256 : IntegerCarry := ⟨258,-305⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1158⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨870,-1708⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2664,-4982⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1147 : IntegerCarry := ⟨330281,95⟩

private theorem step1147 : IntegerCarry.advance stepPoint Base18.values 123 state1024 = state1147 := by
  decide +kernel

private theorem through1147 : IntegerCarry.advance stepPoint Base18.values 1147 beginState = state1147 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 123 beginState).trans
    (by rw [through1024,step1147])

theorem excluded3251 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3251 = state1147.value :=
  excluded_of_chunks (rounds:=1147) (by decide) through1147 (by decide)

end term3251

namespace term3253

private def stepPoint : ℕ := point/3253
private def beginState : IntegerCarry := ⟨cutAt point cap/3253+1,0⟩

private def state256 : IntegerCarry := ⟨258,-316⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1154⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨869,-1701⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2662,-4980⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1147 : IntegerCarry := ⟨330078,93⟩

private theorem step1147 : IntegerCarry.advance stepPoint Base18.values 123 state1024 = state1147 := by
  decide +kernel

private theorem through1147 : IntegerCarry.advance stepPoint Base18.values 1147 beginState = state1147 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 123 beginState).trans
    (by rw [through1024,step1147])

theorem excluded3253 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3253 = state1147.value :=
  excluded_of_chunks (rounds:=1147) (by decide) through1147 (by decide)

end term3253

namespace term3257

private def stepPoint : ℕ := point/3257
private def beginState : IntegerCarry := ⟨cutAt point cap/3257+1,0⟩

private def state256 : IntegerCarry := ⟨258,-340⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1182⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨870,-1730⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2681,-5017⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1146 : IntegerCarry := ⟨329673,72⟩

private theorem step1146 : IntegerCarry.advance stepPoint Base18.values 122 state1024 = state1146 := by
  decide +kernel

private theorem through1146 : IntegerCarry.advance stepPoint Base18.values 1146 beginState = state1146 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 122 beginState).trans
    (by rw [through1024,step1146])

theorem excluded3257 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3257 = state1146.value :=
  excluded_of_chunks (rounds:=1146) (by decide) through1146 (by decide)

end term3257

namespace term3259

private def stepPoint : ℕ := point/3259
private def beginState : IntegerCarry := ⟨cutAt point cap/3259+1,0⟩

private def state256 : IntegerCarry := ⟨258,-326⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1170⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨872,-1726⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2701,-5052⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1145 : IntegerCarry := ⟨329470,77⟩

private theorem step1145 : IntegerCarry.advance stepPoint Base18.values 121 state1024 = state1145 := by
  decide +kernel

private theorem through1145 : IntegerCarry.advance stepPoint Base18.values 1145 beginState = state1145 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 121 beginState).trans
    (by rw [through1024,step1145])

theorem excluded3259 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3259 = state1145.value :=
  excluded_of_chunks (rounds:=1145) (by decide) through1145 (by decide)

end term3259

namespace term3271

private def stepPoint : ℕ := point/3271
private def beginState : IntegerCarry := ⟨cutAt point cap/3271+1,0⟩

private def state256 : IntegerCarry := ⟨258,-312⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1147⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨874,-1714⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2736,-5152⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1143 : IntegerCarry := ⟨328262,93⟩

private theorem step1143 : IntegerCarry.advance stepPoint Base18.values 119 state1024 = state1143 := by
  decide +kernel

private theorem through1143 : IntegerCarry.advance stepPoint Base18.values 1143 beginState = state1143 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 119 beginState).trans
    (by rw [through1024,step1143])

theorem excluded3271 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3271 = state1143.value :=
  excluded_of_chunks (rounds:=1143) (by decide) through1143 (by decide)

end term3271

namespace term3299

private def stepPoint : ℕ := point/3299
private def beginState : IntegerCarry := ⟨cutAt point cap/3299+1,0⟩

private def state256 : IntegerCarry := ⟨258,-339⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1180⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨875,-1750⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2806,-5530⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1139 : IntegerCarry := ⟨325475,69⟩

private theorem step1139 : IntegerCarry.advance stepPoint Base18.values 115 state1024 = state1139 := by
  decide +kernel

private theorem through1139 : IntegerCarry.advance stepPoint Base18.values 1139 beginState = state1139 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 115 beginState).trans
    (by rw [through1024,step1139])

theorem excluded3299 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3299 = state1139.value :=
  excluded_of_chunks (rounds:=1139) (by decide) through1139 (by decide)

end term3299

namespace term3301

private def stepPoint : ℕ := point/3301
private def beginState : IntegerCarry := ⟨cutAt point cap/3301+1,0⟩

private def state256 : IntegerCarry := ⟨258,-314⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1143⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨877,-1720⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2829,-5631⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1138 : IntegerCarry := ⟨325278,87⟩

private theorem step1138 : IntegerCarry.advance stepPoint Base18.values 114 state1024 = state1138 := by
  decide +kernel

private theorem through1138 : IntegerCarry.advance stepPoint Base18.values 1138 beginState = state1138 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 114 beginState).trans
    (by rw [through1024,step1138])

theorem excluded3301 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3301 = state1138.value :=
  excluded_of_chunks (rounds:=1138) (by decide) through1138 (by decide)

end term3301

namespace term3307

private def stepPoint : ℕ := point/3307
private def beginState : IntegerCarry := ⟨cutAt point cap/3307+1,0⟩

private def state256 : IntegerCarry := ⟨258,-342⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1173⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨878,-1747⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2849,-5790⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1137 : IntegerCarry := ⟨324688,68⟩

private theorem step1137 : IntegerCarry.advance stepPoint Base18.values 113 state1024 = state1137 := by
  decide +kernel

private theorem through1137 : IntegerCarry.advance stepPoint Base18.values 1137 beginState = state1137 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 113 beginState).trans
    (by rw [through1024,step1137])

theorem excluded3307 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3307 = state1137.value :=
  excluded_of_chunks (rounds:=1137) (by decide) through1137 (by decide)

end term3307

namespace term3313

private def stepPoint : ℕ := point/3313
private def beginState : IntegerCarry := ⟨cutAt point cap/3313+1,0⟩

private def state256 : IntegerCarry := ⟨258,-379⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1222⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨879,-1795⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2869,-5955⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1136 : IntegerCarry := ⟨324100,17⟩

private theorem step1136 : IntegerCarry.advance stepPoint Base18.values 112 state1024 = state1136 := by
  decide +kernel

private theorem through1136 : IntegerCarry.advance stepPoint Base18.values 1136 beginState = state1136 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 112 beginState).trans
    (by rw [through1024,step1136])

theorem excluded3313 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3313 = state1136.value :=
  excluded_of_chunks (rounds:=1136) (by decide) through1136 (by decide)

end term3313

namespace term3319

private def stepPoint : ℕ := point/3319
private def beginState : IntegerCarry := ⟨cutAt point cap/3319+1,0⟩

private def state256 : IntegerCarry := ⟨258,-393⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1224⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨880,-1794⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2889,-6045⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1135 : IntegerCarry := ⟨323514,19⟩

private theorem step1135 : IntegerCarry.advance stepPoint Base18.values 111 state1024 = state1135 := by
  decide +kernel

private theorem through1135 : IntegerCarry.advance stepPoint Base18.values 1135 beginState = state1135 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 111 beginState).trans
    (by rw [through1024,step1135])

theorem excluded3319 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3319 = state1135.value :=
  excluded_of_chunks (rounds:=1135) (by decide) through1135 (by decide)

end term3319

namespace term3323

private def stepPoint : ℕ := point/3323
private def beginState : IntegerCarry := ⟨cutAt point cap/3323+1,0⟩

private def state256 : IntegerCarry := ⟨258,-366⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1216⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨881,-1791⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2912,-6133⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1134 : IntegerCarry := ⟨323125,28⟩

private theorem step1134 : IntegerCarry.advance stepPoint Base18.values 110 state1024 = state1134 := by
  decide +kernel

private theorem through1134 : IntegerCarry.advance stepPoint Base18.values 1134 beginState = state1134 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 110 beginState).trans
    (by rw [through1024,step1134])

theorem excluded3323 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3323 = state1134.value :=
  excluded_of_chunks (rounds:=1134) (by decide) through1134 (by decide)

end term3323

namespace term3329

private def stepPoint : ℕ := point/3329
private def beginState : IntegerCarry := ⟨cutAt point cap/3329+1,0⟩

private def state256 : IntegerCarry := ⟨258,-394⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1234⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨882,-1804⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2933,-6276⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1133 : IntegerCarry := ⟨322542,6⟩

private theorem step1133 : IntegerCarry.advance stepPoint Base18.values 109 state1024 = state1133 := by
  decide +kernel

private theorem through1133 : IntegerCarry.advance stepPoint Base18.values 1133 beginState = state1133 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 109 beginState).trans
    (by rw [through1024,step1133])

theorem excluded3329 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3329 = state1133.value :=
  excluded_of_chunks (rounds:=1133) (by decide) through1133 (by decide)

end term3329

namespace term3331

private def stepPoint : ℕ := point/3331
private def beginState : IntegerCarry := ⟨cutAt point cap/3331+1,0⟩

private def state256 : IntegerCarry := ⟨258,-404⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1247⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨881,-1817⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2931,-6283⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1133 : IntegerCarry := ⟨322349,-5⟩

private theorem step1133 : IntegerCarry.advance stepPoint Base18.values 109 state1024 = state1133 := by
  decide +kernel

private theorem through1133 : IntegerCarry.advance stepPoint Base18.values 1133 beginState = state1133 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 109 beginState).trans
    (by rw [through1024,step1133])

theorem excluded3331 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3331 = state1133.value :=
  excluded_of_chunks (rounds:=1133) (by decide) through1133 (by decide)

end term3331

namespace term3343

private def stepPoint : ℕ := point/3343
private def beginState : IntegerCarry := ⟨cutAt point cap/3343+1,0⟩

private def state256 : IntegerCarry := ⟨258,-433⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1278⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨883,-1836⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2974,-6476⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1131 : IntegerCarry := ⟨321192,-35⟩

private theorem step1131 : IntegerCarry.advance stepPoint Base18.values 107 state1024 = state1131 := by
  decide +kernel

private theorem through1131 : IntegerCarry.advance stepPoint Base18.values 1131 beginState = state1131 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 107 beginState).trans
    (by rw [through1024,step1131])

theorem excluded3343 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3343 = state1131.value :=
  excluded_of_chunks (rounds:=1131) (by decide) through1131 (by decide)

end term3343

namespace term3347

private def stepPoint : ℕ := point/3347
private def beginState : IntegerCarry := ⟨cutAt point cap/3347+1,0⟩

private def state256 : IntegerCarry := ⟨258,-427⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1274⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨884,-1828⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2999,-6546⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1130 : IntegerCarry := ⟨320808,-26⟩

private theorem step1130 : IntegerCarry.advance stepPoint Base18.values 106 state1024 = state1130 := by
  decide +kernel

private theorem through1130 : IntegerCarry.advance stepPoint Base18.values 1130 beginState = state1130 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 106 beginState).trans
    (by rw [through1024,step1130])

theorem excluded3347 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3347 = state1130.value :=
  excluded_of_chunks (rounds:=1130) (by decide) through1130 (by decide)

end term3347

namespace term3359

private def stepPoint : ℕ := point/3359
private def beginState : IntegerCarry := ⟨cutAt point cap/3359+1,0⟩

private def state256 : IntegerCarry := ⟨258,-474⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1321⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨886,-1878⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3045,-6721⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1128 : IntegerCarry := ⟨319662,-83⟩

private theorem step1128 : IntegerCarry.advance stepPoint Base18.values 104 state1024 = state1128 := by
  decide +kernel

private theorem through1128 : IntegerCarry.advance stepPoint Base18.values 1128 beginState = state1128 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 104 beginState).trans
    (by rw [through1024,step1128])

theorem excluded3359 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3359 = state1128.value :=
  excluded_of_chunks (rounds:=1128) (by decide) through1128 (by decide)

end term3359

namespace term3361

private def stepPoint : ℕ := point/3361
private def beginState : IntegerCarry := ⟨cutAt point cap/3361+1,0⟩

private def state256 : IntegerCarry := ⟨258,-498⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1333⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨885,-1881⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3043,-6722⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1128 : IntegerCarry := ⟨319471,-89⟩

private theorem step1128 : IntegerCarry.advance stepPoint Base18.values 104 state1024 = state1128 := by
  decide +kernel

private theorem through1128 : IntegerCarry.advance stepPoint Base18.values 1128 beginState = state1128 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 104 beginState).trans
    (by rw [through1024,step1128])

theorem excluded3361 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3361 = state1128.value :=
  excluded_of_chunks (rounds:=1128) (by decide) through1128 (by decide)

end term3361

namespace term3371

private def stepPoint : ℕ := point/3371
private def beginState : IntegerCarry := ⟨cutAt point cap/3371+1,0⟩

private def state256 : IntegerCarry := ⟨258,-486⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1335⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨888,-1881⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3093,-6821⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1126 : IntegerCarry := ⟨318524,-85⟩

private theorem step1126 : IntegerCarry.advance stepPoint Base18.values 102 state1024 = state1126 := by
  decide +kernel

private theorem through1126 : IntegerCarry.advance stepPoint Base18.values 1126 beginState = state1126 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 102 beginState).trans
    (by rw [through1024,step1126])

theorem excluded3371 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3371 = state1126.value :=
  excluded_of_chunks (rounds:=1126) (by decide) through1126 (by decide)

end term3371

namespace term3373

private def stepPoint : ℕ := point/3373
private def beginState : IntegerCarry := ⟨cutAt point cap/3373+1,0⟩

private def state256 : IntegerCarry := ⟨258,-482⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1327⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨887,-1867⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3091,-6799⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1126 : IntegerCarry := ⟨318335,-72⟩

private theorem step1126 : IntegerCarry.advance stepPoint Base18.values 102 state1024 = state1126 := by
  decide +kernel

private theorem through1126 : IntegerCarry.advance stepPoint Base18.values 1126 beginState = state1126 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 102 beginState).trans
    (by rw [through1024,step1126])

theorem excluded3373 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3373 = state1126.value :=
  excluded_of_chunks (rounds:=1126) (by decide) through1126 (by decide)

end term3373

namespace term3389

private def stepPoint : ℕ := point/3389
private def beginState : IntegerCarry := ⟨cutAt point cap/3389+1,0⟩

private def state256 : IntegerCarry := ⟨258,-517⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1363⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨890,-1899⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3169,-6805⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1123 : IntegerCarry := ⟨316832,-112⟩

private theorem step1123 : IntegerCarry.advance stepPoint Base18.values 99 state1024 = state1123 := by
  decide +kernel

private theorem through1123 : IntegerCarry.advance stepPoint Base18.values 1123 beginState = state1123 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 99 beginState).trans
    (by rw [through1024,step1123])

theorem excluded3389 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3389 = state1123.value :=
  excluded_of_chunks (rounds:=1123) (by decide) through1123 (by decide)

end term3389

namespace term3391

private def stepPoint : ℕ := point/3391
private def beginState : IntegerCarry := ⟨cutAt point cap/3391+1,0⟩

private def state256 : IntegerCarry := ⟨258,-528⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1375⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨890,-1908⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3167,-6810⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1123 : IntegerCarry := ⟨316645,-117⟩

private theorem step1123 : IntegerCarry.advance stepPoint Base18.values 99 state1024 = state1123 := by
  decide +kernel

private theorem through1123 : IntegerCarry.advance stepPoint Base18.values 1123 beginState = state1123 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 99 beginState).trans
    (by rw [through1024,step1123])

theorem excluded3391 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3391 = state1123.value :=
  excluded_of_chunks (rounds:=1123) (by decide) through1123 (by decide)

end term3391

namespace term3407

private def stepPoint : ℕ := point/3407
private def beginState : IntegerCarry := ⟨cutAt point cap/3407+1,0⟩

private def state256 : IntegerCarry := ⟨258,-564⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1411⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨893,-1934⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3250,-6717⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1120 : IntegerCarry := ⟨315158,-156⟩

private theorem step1120 : IntegerCarry.advance stepPoint Base18.values 96 state1024 = state1120 := by
  decide +kernel

private theorem through1120 : IntegerCarry.advance stepPoint Base18.values 1120 beginState = state1120 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 96 beginState).trans
    (by rw [through1024,step1120])

theorem excluded3407 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3407 = state1120.value :=
  excluded_of_chunks (rounds:=1120) (by decide) through1120 (by decide)

end term3407

namespace term3413

private def stepPoint : ℕ := point/3413
private def beginState : IntegerCarry := ⟨cutAt point cap/3413+1,0⟩

private def state256 : IntegerCarry := ⟨258,-539⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1380⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨894,-1912⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3278,-6612⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1119 : IntegerCarry := ⟨314604,-127⟩

private theorem step1119 : IntegerCarry.advance stepPoint Base18.values 95 state1024 = state1119 := by
  decide +kernel

private theorem through1119 : IntegerCarry.advance stepPoint Base18.values 1119 beginState = state1119 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 95 beginState).trans
    (by rw [through1024,step1119])

theorem excluded3413 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3413 = state1119.value :=
  excluded_of_chunks (rounds:=1119) (by decide) through1119 (by decide)

end term3413

namespace term3433

private def stepPoint : ℕ := point/3433
private def beginState : IntegerCarry := ⟨cutAt point cap/3433+1,0⟩

private def state256 : IntegerCarry := ⟨258,-530⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1372⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨897,-1890⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3364,-6469⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1116 : IntegerCarry := ⟨312771,-130⟩

private theorem step1116 : IntegerCarry.advance stepPoint Base18.values 92 state1024 = state1116 := by
  decide +kernel

private theorem through1116 : IntegerCarry.advance stepPoint Base18.values 1116 beginState = state1116 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 92 beginState).trans
    (by rw [through1024,step1116])

theorem excluded3433 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3433 = state1116.value :=
  excluded_of_chunks (rounds:=1116) (by decide) through1116 (by decide)

end term3433

private def cacheWords : ℕ → ℤ
  | 3221 => 110
  | 3229 => 133
  | 3251 => 95
  | 3253 => 93
  | 3257 => 72
  | 3259 => 77
  | 3271 => 93
  | 3299 => 69
  | 3301 => 87
  | 3307 => 68
  | 3313 => 17
  | 3319 => 19
  | 3323 => 28
  | 3329 => 6
  | 3331 => -5
  | 3343 => -35
  | 3347 => -26
  | 3359 => -83
  | 3361 => -89
  | 3371 => -85
  | 3373 => -72
  | 3389 => -112
  | 3391 => -117
  | 3407 => -156
  | 3413 => -127
  | 3433 => -130
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 3221≤k) (hi : k≤3448) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term3221.excluded3221
  · exact ((by decide +kernel : ¬IsPrimePow 3222) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3223) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3224) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3225) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3226) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3227) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3228) power).elim
  · exact term3229.excluded3229
  · exact ((by decide +kernel : ¬IsPrimePow 3230) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3231) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3232) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3233) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3234) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3235) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3236) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3237) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3238) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3239) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3240) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3241) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3242) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3243) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3244) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3245) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3246) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3247) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3248) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3249) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3250) power).elim
  · exact term3251.excluded3251
  · exact ((by decide +kernel : ¬IsPrimePow 3252) power).elim
  · exact term3253.excluded3253
  · exact ((by decide +kernel : ¬IsPrimePow 3254) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3255) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3256) power).elim
  · exact term3257.excluded3257
  · exact ((by decide +kernel : ¬IsPrimePow 3258) power).elim
  · exact term3259.excluded3259
  · exact ((by decide +kernel : ¬IsPrimePow 3260) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3261) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3262) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3263) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3264) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3265) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3266) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3267) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3268) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3269) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3270) power).elim
  · exact term3271.excluded3271
  · exact ((by decide +kernel : ¬IsPrimePow 3272) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3273) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3274) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3275) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3276) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3277) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3278) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3279) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3280) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3281) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3282) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3283) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3284) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3285) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3286) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3287) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3288) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3289) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3290) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3291) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3292) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3293) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3294) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3295) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3296) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3297) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3298) power).elim
  · exact term3299.excluded3299
  · exact ((by decide +kernel : ¬IsPrimePow 3300) power).elim
  · exact term3301.excluded3301
  · exact ((by decide +kernel : ¬IsPrimePow 3302) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3303) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3304) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3305) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3306) power).elim
  · exact term3307.excluded3307
  · exact ((by decide +kernel : ¬IsPrimePow 3308) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3309) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3310) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3311) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3312) power).elim
  · exact term3313.excluded3313
  · exact ((by decide +kernel : ¬IsPrimePow 3314) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3315) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3316) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3317) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3318) power).elim
  · exact term3319.excluded3319
  · exact ((by decide +kernel : ¬IsPrimePow 3320) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3321) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3322) power).elim
  · exact term3323.excluded3323
  · exact ((by decide +kernel : ¬IsPrimePow 3324) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3325) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3326) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3327) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3328) power).elim
  · exact term3329.excluded3329
  · exact ((by decide +kernel : ¬IsPrimePow 3330) power).elim
  · exact term3331.excluded3331
  · exact ((by decide +kernel : ¬IsPrimePow 3332) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3333) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3334) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3335) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3336) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3337) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3338) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3339) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3340) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3341) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3342) power).elim
  · exact term3343.excluded3343
  · exact ((by decide +kernel : ¬IsPrimePow 3344) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3345) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3346) power).elim
  · exact term3347.excluded3347
  · exact ((by decide +kernel : ¬IsPrimePow 3348) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3349) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3350) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3351) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3352) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3353) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3354) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3355) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3356) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3357) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3358) power).elim
  · exact term3359.excluded3359
  · exact ((by decide +kernel : ¬IsPrimePow 3360) power).elim
  · exact term3361.excluded3361
  · exact ((by decide +kernel : ¬IsPrimePow 3362) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3363) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3364) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3365) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3366) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3367) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3368) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3369) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3370) power).elim
  · exact term3371.excluded3371
  · exact ((by decide +kernel : ¬IsPrimePow 3372) power).elim
  · exact term3373.excluded3373
  · exact ((by decide +kernel : ¬IsPrimePow 3374) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3375) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3376) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3377) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3378) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3379) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3380) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3381) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3382) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3383) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3384) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3385) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3386) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3387) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3388) power).elim
  · exact term3389.excluded3389
  · exact ((by decide +kernel : ¬IsPrimePow 3390) power).elim
  · exact term3391.excluded3391
  · exact ((by decide +kernel : ¬IsPrimePow 3392) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3393) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3394) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3395) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3396) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3397) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3398) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3399) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3400) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3401) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3402) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3403) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3404) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3405) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3406) power).elim
  · exact term3407.excluded3407
  · exact ((by decide +kernel : ¬IsPrimePow 3408) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3409) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3410) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3411) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3412) power).elim
  · exact term3413.excluded3413
  · exact ((by decide +kernel : ¬IsPrimePow 3414) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3415) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3416) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3417) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3418) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3419) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3420) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3421) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3422) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3423) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3424) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3425) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3426) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3427) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3428) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3429) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3430) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3431) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3432) power).elim
  · exact term3433.excluded3433
  · exact ((by decide +kernel : ¬IsPrimePow 3434) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3435) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3436) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3437) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3438) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3439) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3440) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3441) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3442) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3443) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3444) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3445) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3446) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3447) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3448) power).elim

private def cachedStep := cutSmallCached point cap 3221 3448 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=3221) (last:=3448)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small3448 : PsiCarry := cutState% cachedStep, 228, small3220

private theorem checked : walk cachedStep 228 small3220 = small3448 := by
  decide +kernel

theorem smallCorrect3448 : SmallCorrect point cap small3448 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 228 smallCorrect3220
  rwa [checked] at exactState

#print axioms smallCorrect3448

end OppermannP2.MobiusChebyshev.Anchor30.Cut
