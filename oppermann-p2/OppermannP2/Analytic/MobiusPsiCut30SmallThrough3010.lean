import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough2802

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term2803

private def stepPoint : ℕ := point/2803
private def beginState : IntegerCarry := ⟨cutAt point cap/2803+1,0⟩

private def state256 : IntegerCarry := ⟨258,-670⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-935⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨819,-1627⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1807,-3102⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1235 : IntegerCarry := ⟨383069,-16⟩

private theorem step1235 : IntegerCarry.advance stepPoint Base18.values 211 state1024 = state1235 := by
  decide +kernel

private theorem through1235 : IntegerCarry.advance stepPoint Base18.values 1235 beginState = state1235 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 211 beginState).trans
    (by rw [through1024,step1235])

theorem excluded2803 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2803 = state1235.value :=
  excluded_of_chunks (rounds:=1235) (by decide) through1235 (by decide)

end term2803

namespace term2809

private def stepPoint : ℕ := point/2809
private def beginState : IntegerCarry := ⟨cutAt point cap/2809+1,0⟩

private def state256 : IntegerCarry := ⟨258,-698⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-959⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨819,-1656⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1812,-3142⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1234 : IntegerCarry := ⟨382251,-40⟩

private theorem step1234 : IntegerCarry.advance stepPoint Base18.values 210 state1024 = state1234 := by
  decide +kernel

private theorem through1234 : IntegerCarry.advance stepPoint Base18.values 1234 beginState = state1234 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 210 beginState).trans
    (by rw [through1024,step1234])

theorem excluded2809 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2809 = state1234.value :=
  excluded_of_chunks (rounds:=1234) (by decide) through1234 (by decide)

end term2809

namespace term2819

private def stepPoint : ℕ := point/2819
private def beginState : IntegerCarry := ⟨cutAt point cap/2819+1,0⟩

private def state256 : IntegerCarry := ⟨258,-663⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-948⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨820,-1667⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1823,-3141⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1232 : IntegerCarry := ⟨380895,-30⟩

private theorem step1232 : IntegerCarry.advance stepPoint Base18.values 208 state1024 = state1232 := by
  decide +kernel

private theorem through1232 : IntegerCarry.advance stepPoint Base18.values 1232 beginState = state1232 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 208 beginState).trans
    (by rw [through1024,step1232])

theorem excluded2819 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2819 = state1232.value :=
  excluded_of_chunks (rounds:=1232) (by decide) through1232 (by decide)

end term2819

namespace term2833

private def stepPoint : ℕ := point/2833
private def beginState : IntegerCarry := ⟨cutAt point cap/2833+1,0⟩

private def state256 : IntegerCarry := ⟨258,-653⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-933⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨821,-1668⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1840,-3187⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1229 : IntegerCarry := ⟨379013,-12⟩

private theorem step1229 : IntegerCarry.advance stepPoint Base18.values 205 state1024 = state1229 := by
  decide +kernel

private theorem through1229 : IntegerCarry.advance stepPoint Base18.values 1229 beginState = state1229 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 205 beginState).trans
    (by rw [through1024,step1229])

theorem excluded2833 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2833 = state1229.value :=
  excluded_of_chunks (rounds:=1229) (by decide) through1229 (by decide)

end term2833

namespace term2837

private def stepPoint : ℕ := point/2837
private def beginState : IntegerCarry := ⟨cutAt point cap/2837+1,0⟩

private def state256 : IntegerCarry := ⟨258,-650⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-936⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨821,-1672⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1847,-3226⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1228 : IntegerCarry := ⟨378478,-16⟩

private theorem step1228 : IntegerCarry.advance stepPoint Base18.values 204 state1024 = state1228 := by
  decide +kernel

private theorem through1228 : IntegerCarry.advance stepPoint Base18.values 1228 beginState = state1228 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 204 beginState).trans
    (by rw [through1024,step1228])

theorem excluded2837 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2837 = state1228.value :=
  excluded_of_chunks (rounds:=1228) (by decide) through1228 (by decide)

end term2837

namespace term2843

private def stepPoint : ℕ := point/2843
private def beginState : IntegerCarry := ⟨cutAt point cap/2843+1,0⟩

private def state256 : IntegerCarry := ⟨258,-627⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-915⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨822,-1665⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1852,-3248⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1227 : IntegerCarry := ⟨377680,-3⟩

private theorem step1227 : IntegerCarry.advance stepPoint Base18.values 203 state1024 = state1227 := by
  decide +kernel

private theorem through1227 : IntegerCarry.advance stepPoint Base18.values 1227 beginState = state1227 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 203 beginState).trans
    (by rw [through1024,step1227])

theorem excluded2843 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2843 = state1227.value :=
  excluded_of_chunks (rounds:=1227) (by decide) through1227 (by decide)

end term2843

namespace term2851

private def stepPoint : ℕ := point/2851
private def beginState : IntegerCarry := ⟨cutAt point cap/2851+1,0⟩

private def state256 : IntegerCarry := ⟨258,-632⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-923⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨823,-1686⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1865,-3335⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1225 : IntegerCarry := ⟨376620,2⟩

private theorem step1225 : IntegerCarry.advance stepPoint Base18.values 201 state1024 = state1225 := by
  decide +kernel

private theorem through1225 : IntegerCarry.advance stepPoint Base18.values 1225 beginState = state1225 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 201 beginState).trans
    (by rw [through1024,step1225])

theorem excluded2851 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2851 = state1225.value :=
  excluded_of_chunks (rounds:=1225) (by decide) through1225 (by decide)

end term2851

namespace term2857

private def stepPoint : ℕ := point/2857
private def beginState : IntegerCarry := ⟨cutAt point cap/2857+1,0⟩

private def state256 : IntegerCarry := ⟨258,-637⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-925⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨823,-1693⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1870,-3396⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1224 : IntegerCarry := ⟨375829,-2⟩

private theorem step1224 : IntegerCarry.advance stepPoint Base18.values 200 state1024 = state1224 := by
  decide +kernel

private theorem through1224 : IntegerCarry.advance stepPoint Base18.values 1224 beginState = state1224 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 200 beginState).trans
    (by rw [through1024,step1224])

theorem excluded2857 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2857 = state1224.value :=
  excluded_of_chunks (rounds:=1224) (by decide) through1224 (by decide)

end term2857

namespace term2861

private def stepPoint : ℕ := point/2861
private def beginState : IntegerCarry := ⟨cutAt point cap/2861+1,0⟩

private def state256 : IntegerCarry := ⟨258,-635⟩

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

private def state768 : IntegerCarry := ⟨824,-1715⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1877,-3475⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1223 : IntegerCarry := ⟨375303,-10⟩

private theorem step1223 : IntegerCarry.advance stepPoint Base18.values 199 state1024 = state1223 := by
  decide +kernel

private theorem through1223 : IntegerCarry.advance stepPoint Base18.values 1223 beginState = state1223 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 199 beginState).trans
    (by rw [through1024,step1223])

theorem excluded2861 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2861 = state1223.value :=
  excluded_of_chunks (rounds:=1223) (by decide) through1223 (by decide)

end term2861

namespace term2879

private def stepPoint : ℕ := point/2879
private def beginState : IntegerCarry := ⟨cutAt point cap/2879+1,0⟩

private def state256 : IntegerCarry := ⟨258,-631⟩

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

private def state768 : IntegerCarry := ⟨826,-1734⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1903,-3721⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1219 : IntegerCarry := ⟨372957,-6⟩

private theorem step1219 : IntegerCarry.advance stepPoint Base18.values 195 state1024 = state1219 := by
  decide +kernel

private theorem through1219 : IntegerCarry.advance stepPoint Base18.values 1219 beginState = state1219 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 195 beginState).trans
    (by rw [through1024,step1219])

theorem excluded2879 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2879 = state1219.value :=
  excluded_of_chunks (rounds:=1219) (by decide) through1219 (by decide)

end term2879

namespace term2887

private def stepPoint : ℕ := point/2887
private def beginState : IntegerCarry := ⟨cutAt point cap/2887+1,0⟩

private def state256 : IntegerCarry := ⟨258,-622⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-934⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨827,-1747⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1918,-3820⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1217 : IntegerCarry := ⟨371924,-14⟩

private theorem step1217 : IntegerCarry.advance stepPoint Base18.values 193 state1024 = state1217 := by
  decide +kernel

private theorem through1217 : IntegerCarry.advance stepPoint Base18.values 1217 beginState = state1217 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 193 beginState).trans
    (by rw [through1024,step1217])

theorem excluded2887 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2887 = state1217.value :=
  excluded_of_chunks (rounds:=1217) (by decide) through1217 (by decide)

end term2887

namespace term2897

private def stepPoint : ℕ := point/2897
private def beginState : IntegerCarry := ⟨cutAt point cap/2897+1,0⟩

private def state256 : IntegerCarry := ⟨258,-541⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-861⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨828,-1698⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1931,-3839⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1215 : IntegerCarry := ⟨370640,70⟩

private theorem step1215 : IntegerCarry.advance stepPoint Base18.values 191 state1024 = state1215 := by
  decide +kernel

private theorem through1215 : IntegerCarry.advance stepPoint Base18.values 1215 beginState = state1215 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 191 beginState).trans
    (by rw [through1024,step1215])

theorem excluded2897 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2897 = state1215.value :=
  excluded_of_chunks (rounds:=1215) (by decide) through1215 (by decide)

end term2897

namespace term2903

private def stepPoint : ℕ := point/2903
private def beginState : IntegerCarry := ⟨cutAt point cap/2903+1,0⟩

private def state256 : IntegerCarry := ⟨258,-507⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-839⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨828,-1688⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1937,-3867⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1214 : IntegerCarry := ⟨369874,81⟩

private theorem step1214 : IntegerCarry.advance stepPoint Base18.values 190 state1024 = state1214 := by
  decide +kernel

private theorem through1214 : IntegerCarry.advance stepPoint Base18.values 1214 beginState = state1214 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 190 beginState).trans
    (by rw [through1024,step1214])

theorem excluded2903 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2903 = state1214.value :=
  excluded_of_chunks (rounds:=1214) (by decide) through1214 (by decide)

end term2903

namespace term2909

private def stepPoint : ℕ := point/2909
private def beginState : IntegerCarry := ⟨cutAt point cap/2909+1,0⟩

private def state256 : IntegerCarry := ⟨258,-474⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-810⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨828,-1663⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1943,-3864⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1213 : IntegerCarry := ⟨369111,112⟩

private theorem step1213 : IntegerCarry.advance stepPoint Base18.values 189 state1024 = state1213 := by
  decide +kernel

private theorem through1213 : IntegerCarry.advance stepPoint Base18.values 1213 beginState = state1213 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 189 beginState).trans
    (by rw [through1024,step1213])

theorem excluded2909 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2909 = state1213.value :=
  excluded_of_chunks (rounds:=1213) (by decide) through1213 (by decide)

end term2909

namespace term2917

private def stepPoint : ℕ := point/2917
private def beginState : IntegerCarry := ⟨cutAt point cap/2917+1,0⟩

private def state256 : IntegerCarry := ⟨258,-463⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-810⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨830,-1689⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1958,-3915⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1211 : IntegerCarry := ⟨368098,114⟩

private theorem step1211 : IntegerCarry.advance stepPoint Base18.values 187 state1024 = state1211 := by
  decide +kernel

private theorem through1211 : IntegerCarry.advance stepPoint Base18.values 1211 beginState = state1211 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 187 beginState).trans
    (by rw [through1024,step1211])

theorem excluded2917 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2917 = state1211.value :=
  excluded_of_chunks (rounds:=1211) (by decide) through1211 (by decide)

end term2917

namespace term2927

private def stepPoint : ℕ := point/2927
private def beginState : IntegerCarry := ⟨cutAt point cap/2927+1,0⟩

private def state256 : IntegerCarry := ⟨258,-435⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-802⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨830,-1694⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1973,-3960⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1209 : IntegerCarry := ⟨366841,124⟩

private theorem step1209 : IntegerCarry.advance stepPoint Base18.values 185 state1024 = state1209 := by
  decide +kernel

private theorem through1209 : IntegerCarry.advance stepPoint Base18.values 1209 beginState = state1209 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 185 beginState).trans
    (by rw [through1024,step1209])

theorem excluded2927 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2927 = state1209.value :=
  excluded_of_chunks (rounds:=1209) (by decide) through1209 (by decide)

end term2927

namespace term2939

private def stepPoint : ℕ := point/2939
private def beginState : IntegerCarry := ⟨cutAt point cap/2939+1,0⟩

private def state256 : IntegerCarry := ⟨258,-449⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-836⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨833,-1764⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1997,-4090⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1206 : IntegerCarry := ⟨365343,102⟩

private theorem step1206 : IntegerCarry.advance stepPoint Base18.values 182 state1024 = state1206 := by
  decide +kernel

private theorem through1206 : IntegerCarry.advance stepPoint Base18.values 1206 beginState = state1206 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 182 beginState).trans
    (by rw [through1024,step1206])

theorem excluded2939 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2939 = state1206.value :=
  excluded_of_chunks (rounds:=1206) (by decide) through1206 (by decide)

end term2939

namespace term2953

private def stepPoint : ℕ := point/2953
private def beginState : IntegerCarry := ⟨cutAt point cap/2953+1,0⟩

private def state256 : IntegerCarry := ⟨258,-425⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-817⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨833,-1757⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2009,-4139⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1204 : IntegerCarry := ⟨363611,128⟩

private theorem step1204 : IntegerCarry.advance stepPoint Base18.values 180 state1024 = state1204 := by
  decide +kernel

private theorem through1204 : IntegerCarry.advance stepPoint Base18.values 1204 beginState = state1204 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 180 beginState).trans
    (by rw [through1024,step1204])

theorem excluded2953 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2953 = state1204.value :=
  excluded_of_chunks (rounds:=1204) (by decide) through1204 (by decide)

end term2953

namespace term2957

private def stepPoint : ℕ := point/2957
private def beginState : IntegerCarry := ⟨cutAt point cap/2957+1,0⟩

private def state256 : IntegerCarry := ⟨258,-384⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-797⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨833,-1740⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2018,-4159⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1203 : IntegerCarry := ⟨363119,140⟩

private theorem step1203 : IntegerCarry.advance stepPoint Base18.values 179 state1024 = state1203 := by
  decide +kernel

private theorem through1203 : IntegerCarry.advance stepPoint Base18.values 1203 beginState = state1203 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 179 beginState).trans
    (by rw [through1024,step1203])

theorem excluded2957 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2957 = state1203.value :=
  excluded_of_chunks (rounds:=1203) (by decide) through1203 (by decide)

end term2957

namespace term2963

private def stepPoint : ℕ := point/2963
private def beginState : IntegerCarry := ⟨cutAt point cap/2963+1,0⟩

private def state256 : IntegerCarry := ⟨258,-370⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-769⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨835,-1717⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2036,-4171⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1201 : IntegerCarry := ⟨362384,177⟩

private theorem step1201 : IntegerCarry.advance stepPoint Base18.values 177 state1024 = state1201 := by
  decide +kernel

private theorem through1201 : IntegerCarry.advance stepPoint Base18.values 1201 beginState = state1201 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 177 beginState).trans
    (by rw [through1024,step1201])

theorem excluded2963 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2963 = state1201.value :=
  excluded_of_chunks (rounds:=1201) (by decide) through1201 (by decide)

end term2963

namespace term2969

private def stepPoint : ℕ := point/2969
private def beginState : IntegerCarry := ⟨cutAt point cap/2969+1,0⟩

private def state256 : IntegerCarry := ⟨258,-352⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-767⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨836,-1722⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2044,-4203⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1200 : IntegerCarry := ⟨361652,173⟩

private theorem step1200 : IntegerCarry.advance stepPoint Base18.values 176 state1024 = state1200 := by
  decide +kernel

private theorem through1200 : IntegerCarry.advance stepPoint Base18.values 1200 beginState = state1200 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 176 beginState).trans
    (by rw [through1024,step1200])

theorem excluded2969 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2969 = state1200.value :=
  excluded_of_chunks (rounds:=1200) (by decide) through1200 (by decide)

end term2969

namespace term2971

private def stepPoint : ℕ := point/2971
private def beginState : IntegerCarry := ⟨cutAt point cap/2971+1,0⟩

private def state256 : IntegerCarry := ⟨258,-366⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-796⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨835,-1743⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2042,-4215⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1200 : IntegerCarry := ⟨361408,153⟩

private theorem step1200 : IntegerCarry.advance stepPoint Base18.values 176 state1024 = state1200 := by
  decide +kernel

private theorem through1200 : IntegerCarry.advance stepPoint Base18.values 1200 beginState = state1200 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 176 beginState).trans
    (by rw [through1024,step1200])

theorem excluded2971 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2971 = state1200.value :=
  excluded_of_chunks (rounds:=1200) (by decide) through1200 (by decide)

end term2971

namespace term2999

private def stepPoint : ℕ := point/2999
private def beginState : IntegerCarry := ⟨cutAt point cap/2999+1,0⟩

private def state256 : IntegerCarry := ⟨258,-290⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-756⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨839,-1699⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2094,-4348⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1194 : IntegerCarry := ⟨358034,202⟩

private theorem step1194 : IntegerCarry.advance stepPoint Base18.values 170 state1024 = state1194 := by
  decide +kernel

private theorem through1194 : IntegerCarry.advance stepPoint Base18.values 1194 beginState = state1194 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 170 beginState).trans
    (by rw [through1024,step1194])

theorem excluded2999 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2999 = state1194.value :=
  excluded_of_chunks (rounds:=1194) (by decide) through1194 (by decide)

end term2999

namespace term3001

private def stepPoint : ℕ := point/3001
private def beginState : IntegerCarry := ⟨cutAt point cap/3001+1,0⟩

private def state256 : IntegerCarry := ⟨258,-281⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-747⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨838,-1685⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2093,-4335⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1194 : IntegerCarry := ⟨357795,215⟩

private theorem step1194 : IntegerCarry.advance stepPoint Base18.values 170 state1024 = state1194 := by
  decide +kernel

private theorem through1194 : IntegerCarry.advance stepPoint Base18.values 1194 beginState = state1194 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 170 beginState).trans
    (by rw [through1024,step1194])

theorem excluded3001 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3001 = state1194.value :=
  excluded_of_chunks (rounds:=1194) (by decide) through1194 (by decide)

end term3001

private def cacheWords : ℕ → ℤ
  | 2803 => -16
  | 2809 => -40
  | 2819 => -30
  | 2833 => -12
  | 2837 => -16
  | 2843 => -3
  | 2851 => 2
  | 2857 => -2
  | 2861 => -10
  | 2879 => -6
  | 2887 => -14
  | 2897 => 70
  | 2903 => 81
  | 2909 => 112
  | 2917 => 114
  | 2927 => 124
  | 2939 => 102
  | 2953 => 128
  | 2957 => 140
  | 2963 => 177
  | 2969 => 173
  | 2971 => 153
  | 2999 => 202
  | 3001 => 215
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 2803≤k) (hi : k≤3010) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term2803.excluded2803
  · exact ((by decide +kernel : ¬IsPrimePow 2804) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2805) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2806) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2807) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2808) power).elim
  · exact term2809.excluded2809
  · exact ((by decide +kernel : ¬IsPrimePow 2810) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2811) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2812) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2813) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2814) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2815) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2816) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2817) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2818) power).elim
  · exact term2819.excluded2819
  · exact ((by decide +kernel : ¬IsPrimePow 2820) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2821) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2822) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2823) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2824) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2825) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2826) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2827) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2828) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2829) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2830) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2831) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2832) power).elim
  · exact term2833.excluded2833
  · exact ((by decide +kernel : ¬IsPrimePow 2834) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2835) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2836) power).elim
  · exact term2837.excluded2837
  · exact ((by decide +kernel : ¬IsPrimePow 2838) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2839) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2840) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2841) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2842) power).elim
  · exact term2843.excluded2843
  · exact ((by decide +kernel : ¬IsPrimePow 2844) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2845) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2846) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2847) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2848) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2849) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2850) power).elim
  · exact term2851.excluded2851
  · exact ((by decide +kernel : ¬IsPrimePow 2852) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2853) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2854) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2855) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2856) power).elim
  · exact term2857.excluded2857
  · exact ((by decide +kernel : ¬IsPrimePow 2858) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2859) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2860) power).elim
  · exact term2861.excluded2861
  · exact ((by decide +kernel : ¬IsPrimePow 2862) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2863) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2864) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2865) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2866) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2867) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2868) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2869) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2870) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2871) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2872) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2873) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2874) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2875) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2876) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2877) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2878) power).elim
  · exact term2879.excluded2879
  · exact ((by decide +kernel : ¬IsPrimePow 2880) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2881) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2882) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2883) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2884) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2885) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2886) power).elim
  · exact term2887.excluded2887
  · exact ((by decide +kernel : ¬IsPrimePow 2888) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2889) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2890) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2891) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2892) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2893) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2894) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2895) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2896) power).elim
  · exact term2897.excluded2897
  · exact ((by decide +kernel : ¬IsPrimePow 2898) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2899) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2900) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2901) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2902) power).elim
  · exact term2903.excluded2903
  · exact ((by decide +kernel : ¬IsPrimePow 2904) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2905) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2906) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2907) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2908) power).elim
  · exact term2909.excluded2909
  · exact ((by decide +kernel : ¬IsPrimePow 2910) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2911) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2912) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2913) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2914) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2915) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2916) power).elim
  · exact term2917.excluded2917
  · exact ((by decide +kernel : ¬IsPrimePow 2918) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2919) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2920) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2921) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2922) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2923) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2924) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2925) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2926) power).elim
  · exact term2927.excluded2927
  · exact ((by decide +kernel : ¬IsPrimePow 2928) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2929) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2930) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2931) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2932) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2933) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2934) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2935) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2936) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2937) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2938) power).elim
  · exact term2939.excluded2939
  · exact ((by decide +kernel : ¬IsPrimePow 2940) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2941) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2942) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2943) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2944) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2945) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2946) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2947) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2948) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2949) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2950) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2951) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2952) power).elim
  · exact term2953.excluded2953
  · exact ((by decide +kernel : ¬IsPrimePow 2954) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2955) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2956) power).elim
  · exact term2957.excluded2957
  · exact ((by decide +kernel : ¬IsPrimePow 2958) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2959) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2960) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2961) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2962) power).elim
  · exact term2963.excluded2963
  · exact ((by decide +kernel : ¬IsPrimePow 2964) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2965) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2966) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2967) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2968) power).elim
  · exact term2969.excluded2969
  · exact ((by decide +kernel : ¬IsPrimePow 2970) power).elim
  · exact term2971.excluded2971
  · exact ((by decide +kernel : ¬IsPrimePow 2972) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2973) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2974) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2975) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2976) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2977) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2978) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2979) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2980) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2981) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2982) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2983) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2984) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2985) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2986) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2987) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2988) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2989) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2990) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2991) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2992) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2993) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2994) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2995) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2996) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2997) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2998) power).elim
  · exact term2999.excluded2999
  · exact ((by decide +kernel : ¬IsPrimePow 3000) power).elim
  · exact term3001.excluded3001
  · exact ((by decide +kernel : ¬IsPrimePow 3002) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3003) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3004) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3005) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3006) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3007) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3008) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3009) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3010) power).elim

private def cachedStep := cutSmallCached point cap 2803 3010 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=2803) (last:=3010)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small3010 : PsiCarry := cutState% cachedStep, 208, small2802

private theorem checked : walk cachedStep 208 small2802 = small3010 := by
  decide +kernel

theorem smallCorrect3010 : SmallCorrect point cap small3010 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 208 smallCorrect2802
  rwa [checked] at exactState

#print axioms smallCorrect3010

end OppermannP2.MobiusChebyshev.Anchor30.Cut
