import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough1030

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1031

private def stepPoint : ℕ := point/1031
private def beginState : IntegerCarry := ⟨cutAt point cap/1031+1,0⟩

private def state256 : IntegerCarry := ⟨260,-516⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-749⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1172⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1028,-2404⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1374,-2308⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2075,-3454⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4234,-8939⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2037 : IntegerCarry := ⟨1041457,120⟩

private theorem step2037 : IntegerCarry.advance stepPoint Base18.values 245 state1792 = state2037 := by
  decide +kernel

private theorem through2037 : IntegerCarry.advance stepPoint Base18.values 2037 beginState = state2037 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 245 beginState).trans
    (by rw [through1792,step2037])

theorem excluded1031 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1031 = state2037.value :=
  excluded_of_chunks (rounds:=2037) (by decide) through2037 (by decide)

end term1031

namespace term1033

private def stepPoint : ℕ := point/1033
private def beginState : IntegerCarry := ⟨cutAt point cap/1033+1,0⟩

private def state256 : IntegerCarry := ⟨260,-498⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-753⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1171⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1028,-2405⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1375,-2311⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2079,-3493⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4261,-8991⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2035 : IntegerCarry := ⟨1039441,117⟩

private theorem step2035 : IntegerCarry.advance stepPoint Base18.values 243 state1792 = state2035 := by
  decide +kernel

private theorem through2035 : IntegerCarry.advance stepPoint Base18.values 2035 beginState = state2035 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 243 beginState).trans
    (by rw [through1792,step2035])

theorem excluded1033 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1033 = state2035.value :=
  excluded_of_chunks (rounds:=2035) (by decide) through2035 (by decide)

end term1033

namespace term1039

private def stepPoint : ℕ := point/1039
private def beginState : IntegerCarry := ⟨cutAt point cap/1039+1,0⟩

private def state256 : IntegerCarry := ⟨260,-525⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-725⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1147⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1028,-2373⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1378,-2324⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2092,-3604⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4343,-9082⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2029 : IntegerCarry := ⟨1033438,115⟩

private theorem step2029 : IntegerCarry.advance stepPoint Base18.values 237 state1792 = state2029 := by
  decide +kernel

private theorem through2029 : IntegerCarry.advance stepPoint Base18.values 2029 beginState = state2029 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 237 beginState).trans
    (by rw [through1792,step2029])

theorem excluded1039 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1039 = state2029.value :=
  excluded_of_chunks (rounds:=2029) (by decide) through2029 (by decide)

end term1039

namespace term1049

private def stepPoint : ℕ := point/1049
private def beginState : IntegerCarry := ⟨cutAt point cap/1049+1,0⟩

private def state256 : IntegerCarry := ⟨260,-538⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-679⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1134⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1028,-2332⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1384,-2359⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2115,-3749⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4490,-8884⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2019 : IntegerCarry := ⟨1023587,129⟩

private theorem step2019 : IntegerCarry.advance stepPoint Base18.values 227 state1792 = state2019 := by
  decide +kernel

private theorem through2019 : IntegerCarry.advance stepPoint Base18.values 2019 beginState = state2019 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 227 beginState).trans
    (by rw [through1792,step2019])

theorem excluded1049 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1049 = state2019.value :=
  excluded_of_chunks (rounds:=2019) (by decide) through2019 (by decide)

end term1049

namespace term1051

private def stepPoint : ℕ := point/1051
private def beginState : IntegerCarry := ⟨cutAt point cap/1051+1,0⟩

private def state256 : IntegerCarry := ⟨260,-557⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-693⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1142⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1028,-2340⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1385,-2368⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2120,-3793⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4521,-8744⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2017 : IntegerCarry := ⟨1021639,115⟩

private theorem step2017 : IntegerCarry.advance stepPoint Base18.values 225 state1792 = state2017 := by
  decide +kernel

private theorem through2017 : IntegerCarry.advance stepPoint Base18.values 2017 beginState = state2017 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 225 beginState).trans
    (by rw [through1792,step2017])

theorem excluded1051 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1051 = state2017.value :=
  excluded_of_chunks (rounds:=2017) (by decide) through2017 (by decide)

end term1051

namespace term1061

private def stepPoint : ℕ := point/1061
private def beginState : IntegerCarry := ⟨cutAt point cap/1061+1,0⟩

private def state256 : IntegerCarry := ⟨260,-608⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-696⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1188⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2344⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1391,-2431⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2145,-4062⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4686,-8041⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2007 : IntegerCarry := ⟨1012010,72⟩

private theorem step2007 : IntegerCarry.advance stepPoint Base18.values 215 state1792 = state2007 := by
  decide +kernel

private theorem through2007 : IntegerCarry.advance stepPoint Base18.values 2007 beginState = state2007 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 215 beginState).trans
    (by rw [through1792,step2007])

theorem excluded1061 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1061 = state2007.value :=
  excluded_of_chunks (rounds:=2007) (by decide) through2007 (by decide)

end term1061

namespace term1063

private def stepPoint : ℕ := point/1063
private def beginState : IntegerCarry := ⟨cutAt point cap/1063+1,0⟩

private def state256 : IntegerCarry := ⟨260,-614⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-706⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1193⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1028,-2332⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1390,-2422⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2145,-4067⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4699,-8000⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2006 : IntegerCarry := ⟨1010106,76⟩

private theorem step2006 : IntegerCarry.advance stepPoint Base18.values 214 state1792 = state2006 := by
  decide +kernel

private theorem through2006 : IntegerCarry.advance stepPoint Base18.values 2006 beginState = state2006 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 214 beginState).trans
    (by rw [through1792,step2006])

theorem excluded1063 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1063 = state2006.value :=
  excluded_of_chunks (rounds:=2006) (by decide) through2006 (by decide)

end term1063

namespace term1069

private def stepPoint : ℕ := point/1069
private def beginState : IntegerCarry := ⟨cutAt point cap/1069+1,0⟩

private def state256 : IntegerCarry := ⟨260,-682⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-760⟩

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

private def state1024 : IntegerCarry := ⟨1029,-2373⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1394,-2494⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2161,-4302⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨4806,-8204⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2000 : IntegerCarry := ⟨1004436,5⟩

private theorem step2000 : IntegerCarry.advance stepPoint Base18.values 208 state1792 = state2000 := by
  decide +kernel

private theorem through2000 : IntegerCarry.advance stepPoint Base18.values 2000 beginState = state2000 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 208 beginState).trans
    (by rw [through1792,step2000])

theorem excluded1069 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1069 = state2000.value :=
  excluded_of_chunks (rounds:=2000) (by decide) through2000 (by decide)

end term1069

namespace term1087

private def stepPoint : ℕ := point/1087
private def beginState : IntegerCarry := ⟨cutAt point cap/1087+1,0⟩

private def state256 : IntegerCarry := ⟨260,-838⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-871⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1344⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2405⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1404,-2709⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2205,-4799⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5145,-10523⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1983 : IntegerCarry := ⟨987803,-121⟩

private theorem step1983 : IntegerCarry.advance stepPoint Base18.values 191 state1792 = state1983 := by
  decide +kernel

private theorem through1983 : IntegerCarry.advance stepPoint Base18.values 1983 beginState = state1983 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 191 beginState).trans
    (by rw [through1792,step1983])

theorem excluded1087 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1087 = state1983.value :=
  excluded_of_chunks (rounds:=1983) (by decide) through1983 (by decide)

end term1087

namespace term1091

private def stepPoint : ℕ := point/1091
private def beginState : IntegerCarry := ⟨cutAt point cap/1091+1,0⟩

private def state256 : IntegerCarry := ⟨260,-778⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-832⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1292⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2332⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1404,-2667⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2212,-4840⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5208,-10757⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1980 : IntegerCarry := ⟨984182,-66⟩

private theorem step1980 : IntegerCarry.advance stepPoint Base18.values 188 state1792 = state1980 := by
  decide +kernel

private theorem through1980 : IntegerCarry.advance stepPoint Base18.values 1980 beginState = state1980 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 188 beginState).trans
    (by rw [through1792,step1980])

theorem excluded1091 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1091 = state1980.value :=
  excluded_of_chunks (rounds:=1980) (by decide) through1980 (by decide)

end term1091

namespace term1093

private def stepPoint : ℕ := point/1093
private def beginState : IntegerCarry := ⟨cutAt point cap/1093+1,0⟩

private def state256 : IntegerCarry := ⟨260,-797⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-830⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1279⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1029,-2312⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1406,-2671⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2218,-4912⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5254,-10894⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1978 : IntegerCarry := ⟨982381,-54⟩

private theorem step1978 : IntegerCarry.advance stepPoint Base18.values 186 state1792 = state1978 := by
  decide +kernel

private theorem through1978 : IntegerCarry.advance stepPoint Base18.values 1978 beginState = state1978 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 186 beginState).trans
    (by rw [through1792,step1978])

theorem excluded1093 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1093 = state1978.value :=
  excluded_of_chunks (rounds:=1978) (by decide) through1978 (by decide)

end term1093

namespace term1097

private def stepPoint : ℕ := point/1097
private def beginState : IntegerCarry := ⟨cutAt point cap/1097+1,0⟩

private def state256 : IntegerCarry := ⟨260,-744⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-775⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1221⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1030,-2245⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1409,-2663⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2230,-4987⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5349,-11235⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1974 : IntegerCarry := ⟨978799,-7⟩

private theorem step1974 : IntegerCarry.advance stepPoint Base18.values 182 state1792 = state1974 := by
  decide +kernel

private theorem through1974 : IntegerCarry.advance stepPoint Base18.values 1974 beginState = state1974 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 182 beginState).trans
    (by rw [through1792,step1974])

theorem excluded1097 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1097 = state1974.value :=
  excluded_of_chunks (rounds:=1974) (by decide) through1974 (by decide)

end term1097

namespace term1103

private def stepPoint : ℕ := point/1103
private def beginState : IntegerCarry := ⟨cutAt point cap/1103+1,0⟩

private def state256 : IntegerCarry := ⟨260,-662⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-714⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1141⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1030,-2153⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1411,-2664⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2244,-5036⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5469,-11612⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1969 : IntegerCarry := ⟨973475,60⟩

private theorem step1969 : IntegerCarry.advance stepPoint Base18.values 177 state1792 = state1969 := by
  decide +kernel

private theorem through1969 : IntegerCarry.advance stepPoint Base18.values 1969 beginState = state1969 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 177 beginState).trans
    (by rw [through1792,step1969])

theorem excluded1103 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1103 = state1969.value :=
  excluded_of_chunks (rounds:=1969) (by decide) through1969 (by decide)

end term1103

namespace term1109

private def stepPoint : ℕ := point/1109
private def beginState : IntegerCarry := ⟨cutAt point cap/1109+1,0⟩

private def state256 : IntegerCarry := ⟨260,-829⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-873⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1275⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1031,-2258⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1416,-2917⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2263,-5221⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨5630,-12321⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state1963 : IntegerCarry := ⟨968208,-78⟩

private theorem step1963 : IntegerCarry.advance stepPoint Base18.values 171 state1792 = state1963 := by
  decide +kernel

private theorem through1963 : IntegerCarry.advance stepPoint Base18.values 1963 beginState = state1963 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 171 beginState).trans
    (by rw [through1792,step1963])

theorem excluded1109 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1109 = state1963.value :=
  excluded_of_chunks (rounds:=1963) (by decide) through1963 (by decide)

end term1109

private def cacheWords : ℕ → ℤ
  | 1031 => 120
  | 1033 => 117
  | 1039 => 115
  | 1049 => 129
  | 1051 => 115
  | 1061 => 72
  | 1063 => 76
  | 1069 => 5
  | 1087 => -121
  | 1091 => -66
  | 1093 => -54
  | 1097 => -7
  | 1103 => 60
  | 1109 => -78
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1031≤k) (hi : k≤1116) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1031.excluded1031
  · exact ((by decide +kernel : ¬IsPrimePow 1032) power).elim
  · exact term1033.excluded1033
  · exact ((by decide +kernel : ¬IsPrimePow 1034) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1035) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1036) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1037) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1038) power).elim
  · exact term1039.excluded1039
  · exact ((by decide +kernel : ¬IsPrimePow 1040) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1041) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1042) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1043) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1044) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1045) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1046) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1047) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1048) power).elim
  · exact term1049.excluded1049
  · exact ((by decide +kernel : ¬IsPrimePow 1050) power).elim
  · exact term1051.excluded1051
  · exact ((by decide +kernel : ¬IsPrimePow 1052) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1053) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1054) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1055) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1056) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1057) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1058) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1059) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1060) power).elim
  · exact term1061.excluded1061
  · exact ((by decide +kernel : ¬IsPrimePow 1062) power).elim
  · exact term1063.excluded1063
  · exact ((by decide +kernel : ¬IsPrimePow 1064) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1065) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1066) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1067) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1068) power).elim
  · exact term1069.excluded1069
  · exact ((by decide +kernel : ¬IsPrimePow 1070) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1071) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1072) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1073) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1074) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1075) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1076) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1077) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1078) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1079) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1080) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1081) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1082) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1083) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1084) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1085) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1086) power).elim
  · exact term1087.excluded1087
  · exact ((by decide +kernel : ¬IsPrimePow 1088) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1089) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1090) power).elim
  · exact term1091.excluded1091
  · exact ((by decide +kernel : ¬IsPrimePow 1092) power).elim
  · exact term1093.excluded1093
  · exact ((by decide +kernel : ¬IsPrimePow 1094) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1095) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1096) power).elim
  · exact term1097.excluded1097
  · exact ((by decide +kernel : ¬IsPrimePow 1098) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1099) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1100) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1101) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1102) power).elim
  · exact term1103.excluded1103
  · exact ((by decide +kernel : ¬IsPrimePow 1104) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1105) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1106) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1107) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1108) power).elim
  · exact term1109.excluded1109
  · exact ((by decide +kernel : ¬IsPrimePow 1110) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1111) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1112) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1113) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1114) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1115) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1116) power).elim

private def cachedStep := cutSmallCached point cap 1031 1116 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1031) (last:=1116)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1116 : PsiCarry := cutState% cachedStep, 86, small1030

private theorem checked : walk cachedStep 86 small1030 = small1116 := by
  decide +kernel

theorem smallCorrect1116 : SmallCorrect point cap small1116 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 86 smallCorrect1030
  rwa [checked] at exactState

#print axioms smallCorrect1116

end OppermannP2.MobiusChebyshev.Anchor30.Cut
