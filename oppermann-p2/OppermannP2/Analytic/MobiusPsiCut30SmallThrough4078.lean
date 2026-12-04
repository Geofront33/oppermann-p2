import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough3850

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term3851

private def stepPoint : ℕ := point/3851
private def beginState : IntegerCarry := ⟨cutAt point cap/3851+1,0⟩

private def state256 : IntegerCarry := ⟨258,-603⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-879⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨972,-2028⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨8995,-18500⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1054 : IntegerCarry := ⟨278822,-13⟩

private theorem step1054 : IntegerCarry.advance stepPoint Base18.values 30 state1024 = state1054 := by
  decide +kernel

private theorem through1054 : IntegerCarry.advance stepPoint Base18.values 1054 beginState = state1054 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 30 beginState).trans
    (by rw [through1024,step1054])

theorem excluded3851 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3851 = state1054.value :=
  excluded_of_chunks (rounds:=1054) (by decide) through1054 (by decide)

end term3851

namespace term3853

private def stepPoint : ℕ := point/3853
private def beginState : IntegerCarry := ⟨cutAt point cap/3853+1,0⟩

private def state256 : IntegerCarry := ⟨258,-587⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-867⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨975,-2044⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨9290,-19383⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1053 : IntegerCarry := ⟨278677,-7⟩

private theorem step1053 : IntegerCarry.advance stepPoint Base18.values 29 state1024 = state1053 := by
  decide +kernel

private theorem through1053 : IntegerCarry.advance stepPoint Base18.values 1053 beginState = state1053 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 29 beginState).trans
    (by rw [through1024,step1053])

theorem excluded3853 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3853 = state1053.value :=
  excluded_of_chunks (rounds:=1053) (by decide) through1053 (by decide)

end term3853

namespace term3863

private def stepPoint : ℕ := point/3863
private def beginState : IntegerCarry := ⟨cutAt point cap/3863+1,0⟩

private def state256 : IntegerCarry := ⟨258,-587⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-847⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨976,-2051⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨9585,-19958⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1052 : IntegerCarry := ⟨277956,4⟩

private theorem step1052 : IntegerCarry.advance stepPoint Base18.values 28 state1024 = state1052 := by
  decide +kernel

private theorem through1052 : IntegerCarry.advance stepPoint Base18.values 1052 beginState = state1052 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 28 beginState).trans
    (by rw [through1024,step1052])

theorem excluded3863 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3863 = state1052.value :=
  excluded_of_chunks (rounds:=1052) (by decide) through1052 (by decide)

end term3863

namespace term3877

private def stepPoint : ℕ := point/3877
private def beginState : IntegerCarry := ⟨cutAt point cap/3877+1,0⟩

private def state256 : IntegerCarry := ⟨258,-578⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-837⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨979,-2076⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨10258,-20582⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1050 : IntegerCarry := ⟨276952,17⟩

private theorem step1050 : IntegerCarry.advance stepPoint Base18.values 26 state1024 = state1050 := by
  decide +kernel

private theorem through1050 : IntegerCarry.advance stepPoint Base18.values 1050 beginState = state1050 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 26 beginState).trans
    (by rw [through1024,step1050])

theorem excluded3877 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3877 = state1050.value :=
  excluded_of_chunks (rounds:=1050) (by decide) through1050 (by decide)

end term3877

namespace term3881

private def stepPoint : ℕ := point/3881
private def beginState : IntegerCarry := ⟨cutAt point cap/3881+1,0⟩

private def state256 : IntegerCarry := ⟨258,-585⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-841⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨982,-2096⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨10642,-20961⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1049 : IntegerCarry := ⟨276667,11⟩

private theorem step1049 : IntegerCarry.advance stepPoint Base18.values 25 state1024 = state1049 := by
  decide +kernel

private theorem through1049 : IntegerCarry.advance stepPoint Base18.values 1049 beginState = state1049 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 25 beginState).trans
    (by rw [through1024,step1049])

theorem excluded3881 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3881 = state1049.value :=
  excluded_of_chunks (rounds:=1049) (by decide) through1049 (by decide)

end term3881

namespace term3889

private def stepPoint : ℕ := point/3889
private def beginState : IntegerCarry := ⟨cutAt point cap/3889+1,0⟩

private def state256 : IntegerCarry := ⟨258,-578⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-831⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨983,-2097⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨11044,-21757⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1048 : IntegerCarry := ⟨276098,20⟩

private theorem step1048 : IntegerCarry.advance stepPoint Base18.values 24 state1024 = state1048 := by
  decide +kernel

private theorem through1048 : IntegerCarry.advance stepPoint Base18.values 1048 beginState = state1048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 24 beginState).trans
    (by rw [through1024,step1048])

theorem excluded3889 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3889 = state1048.value :=
  excluded_of_chunks (rounds:=1048) (by decide) through1048 (by decide)

end term3889

namespace term3907

private def stepPoint : ℕ := point/3907
private def beginState : IntegerCarry := ⟨cutAt point cap/3907+1,0⟩

private def state256 : IntegerCarry := ⟨258,-627⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-865⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨986,-2146⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨11949,-23611⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1046 : IntegerCarry := ⟨274826,-22⟩

private theorem step1046 : IntegerCarry.advance stepPoint Base18.values 22 state1024 = state1046 := by
  decide +kernel

private theorem through1046 : IntegerCarry.advance stepPoint Base18.values 1046 beginState = state1046 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 22 beginState).trans
    (by rw [through1024,step1046])

theorem excluded3907 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3907 = state1046.value :=
  excluded_of_chunks (rounds:=1046) (by decide) through1046 (by decide)

end term3907

namespace term3911

private def stepPoint : ℕ := point/3911
private def beginState : IntegerCarry := ⟨cutAt point cap/3911+1,0⟩

private def state256 : IntegerCarry := ⟨258,-615⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-857⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨988,-2150⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨12480,-24118⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1045 : IntegerCarry := ⟨274545,-8⟩

private theorem step1045 : IntegerCarry.advance stepPoint Base18.values 21 state1024 = state1045 := by
  decide +kernel

private theorem through1045 : IntegerCarry.advance stepPoint Base18.values 1045 beginState = state1045 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 21 beginState).trans
    (by rw [through1024,step1045])

theorem excluded3911 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3911 = state1045.value :=
  excluded_of_chunks (rounds:=1045) (by decide) through1045 (by decide)

end term3911

namespace term3917

private def stepPoint : ℕ := point/3917
private def beginState : IntegerCarry := ⟨cutAt point cap/3917+1,0⟩

private def state256 : IntegerCarry := ⟨258,-592⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-830⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨987,-2114⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨12461,-24055⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1045 : IntegerCarry := ⟨274124,18⟩

private theorem step1045 : IntegerCarry.advance stepPoint Base18.values 21 state1024 = state1045 := by
  decide +kernel

private theorem through1045 : IntegerCarry.advance stepPoint Base18.values 1045 beginState = state1045 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 21 beginState).trans
    (by rw [through1024,step1045])

theorem excluded3917 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3917 = state1045.value :=
  excluded_of_chunks (rounds:=1045) (by decide) through1045 (by decide)

end term3917

namespace term3919

private def stepPoint : ℕ := point/3919
private def beginState : IntegerCarry := ⟨cutAt point cap/3919+1,0⟩

private def state256 : IntegerCarry := ⟨258,-610⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-843⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨990,-2144⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨13047,-25243⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1044 : IntegerCarry := ⟨273984,2⟩

private theorem step1044 : IntegerCarry.advance stepPoint Base18.values 20 state1024 = state1044 := by
  decide +kernel

private theorem through1044 : IntegerCarry.advance stepPoint Base18.values 1044 beginState = state1044 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 20 beginState).trans
    (by rw [through1024,step1044])

theorem excluded3919 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3919 = state1044.value :=
  excluded_of_chunks (rounds:=1044) (by decide) through1044 (by decide)

end term3919

namespace term3923

private def stepPoint : ℕ := point/3923
private def beginState : IntegerCarry := ⟨cutAt point cap/3923+1,0⟩

private def state256 : IntegerCarry := ⟨258,-580⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-823⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨989,-2124⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨13034,-25202⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1044 : IntegerCarry := ⟨273705,17⟩

private theorem step1044 : IntegerCarry.advance stepPoint Base18.values 20 state1024 = state1044 := by
  decide +kernel

private theorem through1044 : IntegerCarry.advance stepPoint Base18.values 1044 beginState = state1044 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 20 beginState).trans
    (by rw [through1024,step1044])

theorem excluded3923 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3923 = state1044.value :=
  excluded_of_chunks (rounds:=1044) (by decide) through1044 (by decide)

end term3923

namespace term3929

private def stepPoint : ℕ := point/3929
private def beginState : IntegerCarry := ⟨cutAt point cap/3929+1,0⟩

private def state256 : IntegerCarry := ⟨258,-568⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-803⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨991,-2112⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨13665,-27092⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1043 : IntegerCarry := ⟨273287,41⟩

private theorem step1043 : IntegerCarry.advance stepPoint Base18.values 19 state1024 = state1043 := by
  decide +kernel

private theorem through1043 : IntegerCarry.advance stepPoint Base18.values 1043 beginState = state1043 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 19 beginState).trans
    (by rw [through1024,step1043])

theorem excluded3929 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3929 = state1043.value :=
  excluded_of_chunks (rounds:=1043) (by decide) through1043 (by decide)

end term3929

namespace term3931

private def stepPoint : ℕ := point/3931
private def beginState : IntegerCarry := ⟨cutAt point cap/3931+1,0⟩

private def state256 : IntegerCarry := ⟨258,-574⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-805⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨990,-2109⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨13658,-27079⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1043 : IntegerCarry := ⟨273148,39⟩

private theorem step1043 : IntegerCarry.advance stepPoint Base18.values 19 state1024 = state1043 := by
  decide +kernel

private theorem through1043 : IntegerCarry.advance stepPoint Base18.values 1043 beginState = state1043 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 19 beginState).trans
    (by rw [through1024,step1043])

theorem excluded3931 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3931 = state1043.value :=
  excluded_of_chunks (rounds:=1043) (by decide) through1043 (by decide)

end term3931

namespace term3943

private def stepPoint : ℕ := point/3943
private def beginState : IntegerCarry := ⟨cutAt point cap/3943+1,0⟩

private def state256 : IntegerCarry := ⟨258,-563⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-795⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨994,-2118⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨15129,-30734⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1041 : IntegerCarry := ⟨272316,45⟩

private theorem step1041 : IntegerCarry.advance stepPoint Base18.values 17 state1024 = state1041 := by
  decide +kernel

private theorem through1041 : IntegerCarry.advance stepPoint Base18.values 1041 beginState = state1041 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 17 beginState).trans
    (by rw [through1024,step1041])

theorem excluded3943 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3943 = state1041.value :=
  excluded_of_chunks (rounds:=1041) (by decide) through1041 (by decide)

end term3943

namespace term3947

private def stepPoint : ℕ := point/3947
private def beginState : IntegerCarry := ⟨cutAt point cap/3947+1,0⟩

private def state256 : IntegerCarry := ⟨258,-556⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-795⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨993,-2116⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨15114,-30699⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1041 : IntegerCarry := ⟨272040,49⟩

private theorem step1041 : IntegerCarry.advance stepPoint Base18.values 17 state1024 = state1041 := by
  decide +kernel

private theorem through1041 : IntegerCarry.advance stepPoint Base18.values 1041 beginState = state1041 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 17 beginState).trans
    (by rw [through1024,step1041])

theorem excluded3947 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3947 = state1041.value :=
  excluded_of_chunks (rounds:=1041) (by decide) through1041 (by decide)

end term3947

namespace term3967

private def stepPoint : ℕ := point/3967
private def beginState : IntegerCarry := ⟨cutAt point cap/3967+1,0⟩

private def state256 : IntegerCarry := ⟨258,-567⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-787⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨999,-2125⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨18045,-34426⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1038 : IntegerCarry := ⟨270669,59⟩

private theorem step1038 : IntegerCarry.advance stepPoint Base18.values 14 state1024 = state1038 := by
  decide +kernel

private theorem through1038 : IntegerCarry.advance stepPoint Base18.values 1038 beginState = state1038 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 14 beginState).trans
    (by rw [through1024,step1038])

theorem excluded3967 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3967 = state1038.value :=
  excluded_of_chunks (rounds:=1038) (by decide) through1038 (by decide)

end term3967

namespace term3989

private def stepPoint : ℕ := point/3989
private def beginState : IntegerCarry := ⟨cutAt point cap/3989+1,0⟩

private def state256 : IntegerCarry := ⟨258,-575⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-804⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1005,-2147⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨22432,-44706⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1035 : IntegerCarry := ⟨269176,40⟩

private theorem step1035 : IntegerCarry.advance stepPoint Base18.values 11 state1024 = state1035 := by
  decide +kernel

private theorem through1035 : IntegerCarry.advance stepPoint Base18.values 1035 beginState = state1035 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 11 beginState).trans
    (by rw [through1024,step1035])

theorem excluded3989 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3989 = state1035.value :=
  excluded_of_chunks (rounds:=1035) (by decide) through1035 (by decide)

end term3989

namespace term4001

private def stepPoint : ℕ := point/4001
private def beginState : IntegerCarry := ⟨cutAt point cap/4001+1,0⟩

private def state256 : IntegerCarry := ⟨258,-579⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-805⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1006,-2148⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨24398,-48635⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1034 : IntegerCarry := ⟨268369,43⟩

private theorem step1034 : IntegerCarry.advance stepPoint Base18.values 10 state1024 = state1034 := by
  decide +kernel

private theorem through1034 : IntegerCarry.advance stepPoint Base18.values 1034 beginState = state1034 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 10 beginState).trans
    (by rw [through1024,step1034])

theorem excluded4001 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4001 = state1034.value :=
  excluded_of_chunks (rounds:=1034) (by decide) through1034 (by decide)

end term4001

namespace term4003

private def stepPoint : ℕ := point/4003
private def beginState : IntegerCarry := ⟨cutAt point cap/4003+1,0⟩

private def state256 : IntegerCarry := ⟨258,-576⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-804⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1009,-2149⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨26824,-51043⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1033 : IntegerCarry := ⟨268235,49⟩

private theorem step1033 : IntegerCarry.advance stepPoint Base18.values 9 state1024 = state1033 := by
  decide +kernel

private theorem through1033 : IntegerCarry.advance stepPoint Base18.values 1033 beginState = state1033 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 9 beginState).trans
    (by rw [through1024,step1033])

theorem excluded4003 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4003 = state1033.value :=
  excluded_of_chunks (rounds:=1033) (by decide) through1033 (by decide)

end term4003

namespace term4007

private def stepPoint : ℕ := point/4007
private def beginState : IntegerCarry := ⟨cutAt point cap/4007+1,0⟩

private def state256 : IntegerCarry := ⟨258,-563⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-786⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1008,-2135⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨26797,-50978⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1033 : IntegerCarry := ⟨267967,63⟩

private theorem step1033 : IntegerCarry.advance stepPoint Base18.values 9 state1024 = state1033 := by
  decide +kernel

private theorem through1033 : IntegerCarry.advance stepPoint Base18.values 1033 beginState = state1033 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 9 beginState).trans
    (by rw [through1024,step1033])

theorem excluded4007 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4007 = state1033.value :=
  excluded_of_chunks (rounds:=1033) (by decide) through1033 (by decide)

end term4007

namespace term4013

private def stepPoint : ℕ := point/4013
private def beginState : IntegerCarry := ⟨cutAt point cap/4013+1,0⟩

private def state256 : IntegerCarry := ⟨258,-600⟩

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

private def state768 : IntegerCarry := ⟨1010,-2176⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨29730,-56892⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1032 : IntegerCarry := ⟨267566,19⟩

private theorem step1032 : IntegerCarry.advance stepPoint Base18.values 8 state1024 = state1032 := by
  decide +kernel

private theorem through1032 : IntegerCarry.advance stepPoint Base18.values 1032 beginState = state1032 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 8 beginState).trans
    (by rw [through1024,step1032])

theorem excluded4013 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4013 = state1032.value :=
  excluded_of_chunks (rounds:=1032) (by decide) through1032 (by decide)

end term4013

namespace term4019

private def stepPoint : ℕ := point/4019
private def beginState : IntegerCarry := ⟨cutAt point cap/4019+1,0⟩

private def state256 : IntegerCarry := ⟨258,-633⟩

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

private def state768 : IntegerCarry := ⟨1012,-2202⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨33396,-64251⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1031 : IntegerCarry := ⟨267167,-5⟩

private theorem step1031 : IntegerCarry.advance stepPoint Base18.values 7 state1024 = state1031 := by
  decide +kernel

private theorem through1031 : IntegerCarry.advance stepPoint Base18.values 1031 beginState = state1031 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 7 beginState).trans
    (by rw [through1024,step1031])

theorem excluded4019 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4019 = state1031.value :=
  excluded_of_chunks (rounds:=1031) (by decide) through1031 (by decide)

end term4019

namespace term4021

private def stepPoint : ℕ := point/4021
private def beginState : IntegerCarry := ⟨cutAt point cap/4021+1,0⟩

private def state256 : IntegerCarry := ⟨258,-629⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-847⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1012,-2191⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨33380,-64212⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1031 : IntegerCarry := ⟨267034,4⟩

private theorem step1031 : IntegerCarry.advance stepPoint Base18.values 7 state1024 = state1031 := by
  decide +kernel

private theorem through1031 : IntegerCarry.advance stepPoint Base18.values 1031 beginState = state1031 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 7 beginState).trans
    (by rw [through1024,step1031])

theorem excluded4021 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4021 = state1031.value :=
  excluded_of_chunks (rounds:=1031) (by decide) through1031 (by decide)

end term4021

namespace term4027

private def stepPoint : ℕ := point/4027
private def beginState : IntegerCarry := ⟨cutAt point cap/4027+1,0⟩

private def state256 : IntegerCarry := ⟨258,-639⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-860⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1014,-2217⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨38091,-73660⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1030 : IntegerCarry := ⟨266636,-18⟩

private theorem step1030 : IntegerCarry.advance stepPoint Base18.values 6 state1024 = state1030 := by
  decide +kernel

private theorem through1030 : IntegerCarry.advance stepPoint Base18.values 1030 beginState = state1030 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 6 beginState).trans
    (by rw [through1024,step1030])

theorem excluded4027 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4027 = state1030.value :=
  excluded_of_chunks (rounds:=1030) (by decide) through1030 (by decide)

end term4027

namespace term4049

private def stepPoint : ℕ := point/4049
private def beginState : IntegerCarry := ⟨cutAt point cap/4049+1,0⟩

private def state256 : IntegerCarry := ⟨258,-640⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-849⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1020,-2208⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨66297,-110492⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1027 : IntegerCarry := ⟨265187,2⟩

private theorem step1027 : IntegerCarry.advance stepPoint Base18.values 3 state1024 = state1027 := by
  decide +kernel

private theorem through1027 : IntegerCarry.advance stepPoint Base18.values 1027 beginState = state1027 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 3 beginState).trans
    (by rw [through1024,step1027])

theorem excluded4049 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4049 = state1027.value :=
  excluded_of_chunks (rounds:=1027) (by decide) through1027 (by decide)

end term4049

namespace term4051

private def stepPoint : ℕ := point/4051
private def beginState : IntegerCarry := ⟨cutAt point cap/4051+1,0⟩

private def state256 : IntegerCarry := ⟨258,-650⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-847⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1020,-2211⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨66264,-110445⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1027 : IntegerCarry := ⟨265056,-5⟩

private theorem step1027 : IntegerCarry.advance stepPoint Base18.values 3 state1024 = state1027 := by
  decide +kernel

private theorem through1027 : IntegerCarry.advance stepPoint Base18.values 1027 beginState = state1027 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 3 beginState).trans
    (by rw [through1024,step1027])

theorem excluded4051 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4051 = state1027.value :=
  excluded_of_chunks (rounds:=1027) (by decide) through1027 (by decide)

end term4051

namespace term4057

private def stepPoint : ℕ := point/4057
private def beginState : IntegerCarry := ⟨cutAt point cap/4057+1,0⟩

private def state256 : IntegerCarry := ⟨258,-629⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-855⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1022,-2225⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨88222,-132341⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1026 : IntegerCarry := ⟨264664,-9⟩

private theorem step1026 : IntegerCarry.advance stepPoint Base18.values 2 state1024 = state1026 := by
  decide +kernel

private theorem through1026 : IntegerCarry.advance stepPoint Base18.values 1026 beginState = state1026 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 2 beginState).trans
    (by rw [through1024,step1026])

theorem excluded4057 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4057 = state1026.value :=
  excluded_of_chunks (rounds:=1026) (by decide) through1026 (by decide)

end term4057

namespace term4073

private def stepPoint : ℕ := point/4073
private def beginState : IntegerCarry := ⟨cutAt point cap/4073+1,0⟩

private def state256 : IntegerCarry := ⟨258,-663⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-879⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1026,-2250⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨263625,-27⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

theorem excluded4073 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 4073 = state1024.value :=
  excluded_of_chunks (rounds:=1024) (by decide) through1024 (by decide)

end term4073

private def cacheWords : ℕ → ℤ
  | 3851 => -13
  | 3853 => -7
  | 3863 => 4
  | 3877 => 17
  | 3881 => 11
  | 3889 => 20
  | 3907 => -22
  | 3911 => -8
  | 3917 => 18
  | 3919 => 2
  | 3923 => 17
  | 3929 => 41
  | 3931 => 39
  | 3943 => 45
  | 3947 => 49
  | 3967 => 59
  | 3989 => 40
  | 4001 => 43
  | 4003 => 49
  | 4007 => 63
  | 4013 => 19
  | 4019 => -5
  | 4021 => 4
  | 4027 => -18
  | 4049 => 2
  | 4051 => -5
  | 4057 => -9
  | 4073 => -27
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 3851≤k) (hi : k≤4078) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term3851.excluded3851
  · exact ((by decide +kernel : ¬IsPrimePow 3852) power).elim
  · exact term3853.excluded3853
  · exact ((by decide +kernel : ¬IsPrimePow 3854) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3855) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3856) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3857) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3858) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3859) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3860) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3861) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3862) power).elim
  · exact term3863.excluded3863
  · exact ((by decide +kernel : ¬IsPrimePow 3864) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3865) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3866) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3867) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3868) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3869) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3870) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3871) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3872) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3873) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3874) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3875) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3876) power).elim
  · exact term3877.excluded3877
  · exact ((by decide +kernel : ¬IsPrimePow 3878) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3879) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3880) power).elim
  · exact term3881.excluded3881
  · exact ((by decide +kernel : ¬IsPrimePow 3882) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3883) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3884) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3885) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3886) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3887) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3888) power).elim
  · exact term3889.excluded3889
  · exact ((by decide +kernel : ¬IsPrimePow 3890) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3891) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3892) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3893) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3894) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3895) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3896) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3897) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3898) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3899) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3900) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3901) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3902) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3903) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3904) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3905) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3906) power).elim
  · exact term3907.excluded3907
  · exact ((by decide +kernel : ¬IsPrimePow 3908) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3909) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3910) power).elim
  · exact term3911.excluded3911
  · exact ((by decide +kernel : ¬IsPrimePow 3912) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3913) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3914) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3915) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3916) power).elim
  · exact term3917.excluded3917
  · exact ((by decide +kernel : ¬IsPrimePow 3918) power).elim
  · exact term3919.excluded3919
  · exact ((by decide +kernel : ¬IsPrimePow 3920) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3921) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3922) power).elim
  · exact term3923.excluded3923
  · exact ((by decide +kernel : ¬IsPrimePow 3924) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3925) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3926) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3927) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3928) power).elim
  · exact term3929.excluded3929
  · exact ((by decide +kernel : ¬IsPrimePow 3930) power).elim
  · exact term3931.excluded3931
  · exact ((by decide +kernel : ¬IsPrimePow 3932) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3933) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3934) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3935) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3936) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3937) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3938) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3939) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3940) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3941) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3942) power).elim
  · exact term3943.excluded3943
  · exact ((by decide +kernel : ¬IsPrimePow 3944) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3945) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3946) power).elim
  · exact term3947.excluded3947
  · exact ((by decide +kernel : ¬IsPrimePow 3948) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3949) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3950) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3951) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3952) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3953) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3954) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3955) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3956) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3957) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3958) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3959) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3960) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3961) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3962) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3963) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3964) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3965) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3966) power).elim
  · exact term3967.excluded3967
  · exact ((by decide +kernel : ¬IsPrimePow 3968) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3969) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3970) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3971) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3972) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3973) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3974) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3975) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3976) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3977) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3978) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3979) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3980) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3981) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3982) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3983) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3984) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3985) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3986) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3987) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3988) power).elim
  · exact term3989.excluded3989
  · exact ((by decide +kernel : ¬IsPrimePow 3990) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3991) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3992) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3993) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3994) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3995) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3996) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3997) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3998) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3999) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4000) power).elim
  · exact term4001.excluded4001
  · exact ((by decide +kernel : ¬IsPrimePow 4002) power).elim
  · exact term4003.excluded4003
  · exact ((by decide +kernel : ¬IsPrimePow 4004) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4005) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4006) power).elim
  · exact term4007.excluded4007
  · exact ((by decide +kernel : ¬IsPrimePow 4008) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4009) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4010) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4011) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4012) power).elim
  · exact term4013.excluded4013
  · exact ((by decide +kernel : ¬IsPrimePow 4014) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4015) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4016) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4017) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4018) power).elim
  · exact term4019.excluded4019
  · exact ((by decide +kernel : ¬IsPrimePow 4020) power).elim
  · exact term4021.excluded4021
  · exact ((by decide +kernel : ¬IsPrimePow 4022) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4023) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4024) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4025) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4026) power).elim
  · exact term4027.excluded4027
  · exact ((by decide +kernel : ¬IsPrimePow 4028) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4029) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4030) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4031) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4032) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4033) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4034) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4035) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4036) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4037) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4038) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4039) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4040) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4041) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4042) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4043) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4044) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4045) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4046) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4047) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4048) power).elim
  · exact term4049.excluded4049
  · exact ((by decide +kernel : ¬IsPrimePow 4050) power).elim
  · exact term4051.excluded4051
  · exact ((by decide +kernel : ¬IsPrimePow 4052) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4053) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4054) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4055) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4056) power).elim
  · exact term4057.excluded4057
  · exact ((by decide +kernel : ¬IsPrimePow 4058) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4059) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4060) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4061) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4062) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4063) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4064) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4065) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4066) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4067) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4068) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4069) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4070) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4071) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4072) power).elim
  · exact term4073.excluded4073
  · exact ((by decide +kernel : ¬IsPrimePow 4074) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4075) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4076) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4077) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 4078) power).elim

private def cachedStep := cutSmallCached point cap 3851 4078 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=3851) (last:=4078)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small4078 : PsiCarry := cutState% cachedStep, 228, small3850

private theorem checked : walk cachedStep 228 small3850 = small4078 := by
  decide +kernel

theorem smallCorrect4078 : SmallCorrect point cap small4078 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 228 smallCorrect3850
  rwa [checked] at exactState

#print axioms smallCorrect4078

end OppermannP2.MobiusChebyshev.Anchor30.Cut
