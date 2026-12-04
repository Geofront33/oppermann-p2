import OppermannP2.Analytic.MobiusPsiCut29Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut29SmallThrough1888

namespace OppermannP2.MobiusChebyshev.Anchor29.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1889

private def stepPoint : ℕ := point/1889
private def beginState : IntegerCarry := ⟨cutAt point cap/1889+1,0⟩

private def state256 : IntegerCarry := ⟨258,-652⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1007⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨957,-1903⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6932,-14449⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1064 : IntegerCarry := ⟨284210,-101⟩

private theorem step1064 : IntegerCarry.advance stepPoint Base18.values 40 state1024 = state1064 := by
  decide +kernel

private theorem through1064 : IntegerCarry.advance stepPoint Base18.values 1064 beginState = state1064 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 40 beginState).trans
    (by rw [through1024,step1064])

theorem excluded1889 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1889 = state1064.value :=
  excluded_of_chunks (rounds:=1064) (by decide) through1064 (by decide)

end term1889

namespace term1901

private def stepPoint : ℕ := point/1901
private def beginState : IntegerCarry := ⟨cutAt point cap/1901+1,0⟩

private def state256 : IntegerCarry := ⟨258,-602⟩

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

private def state768 : IntegerCarry := ⟨964,-1934⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨7633,-14893⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1060 : IntegerCarry := ⟨282415,-42⟩

private theorem step1060 : IntegerCarry.advance stepPoint Base18.values 36 state1024 = state1060 := by
  decide +kernel

private theorem through1060 : IntegerCarry.advance stepPoint Base18.values 1060 beginState = state1060 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 36 beginState).trans
    (by rw [through1024,step1060])

theorem excluded1901 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1901 = state1060.value :=
  excluded_of_chunks (rounds:=1060) (by decide) through1060 (by decide)

end term1901

namespace term1907

private def stepPoint : ℕ := point/1907
private def beginState : IntegerCarry := ⟨cutAt point cap/1907+1,0⟩

private def state256 : IntegerCarry := ⟨258,-600⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-924⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨965,-1956⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨7821,-15064⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1059 : IntegerCarry := ⟨281527,-50⟩

private theorem step1059 : IntegerCarry.advance stepPoint Base18.values 35 state1024 = state1059 := by
  decide +kernel

private theorem through1059 : IntegerCarry.advance stepPoint Base18.values 1059 beginState = state1059 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 35 beginState).trans
    (by rw [through1024,step1059])

theorem excluded1907 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1907 = state1059.value :=
  excluded_of_chunks (rounds:=1059) (by decide) through1059 (by decide)

end term1907

namespace term1913

private def stepPoint : ℕ := point/1913
private def beginState : IntegerCarry := ⟨cutAt point cap/1913+1,0⟩

private def state256 : IntegerCarry := ⟨258,-597⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-904⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨968,-1981⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨8255,-15688⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1057 : IntegerCarry := ⟨280644,-26⟩

private theorem step1057 : IntegerCarry.advance stepPoint Base18.values 33 state1024 = state1057 := by
  decide +kernel

private theorem through1057 : IntegerCarry.advance stepPoint Base18.values 1057 beginState = state1057 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 33 beginState).trans
    (by rw [through1024,step1057])

theorem excluded1913 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1913 = state1057.value :=
  excluded_of_chunks (rounds:=1057) (by decide) through1057 (by decide)

end term1913

namespace term1931

private def stepPoint : ℕ := point/1931
private def beginState : IntegerCarry := ⟨cutAt point cap/1931+1,0⟩

private def state256 : IntegerCarry := ⟨258,-582⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-846⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨976,-2052⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨9588,-19962⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1052 : IntegerCarry := ⟨278028,7⟩

private theorem step1052 : IntegerCarry.advance stepPoint Base18.values 28 state1024 = state1052 := by
  decide +kernel

private theorem through1052 : IntegerCarry.advance stepPoint Base18.values 1052 beginState = state1052 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 28 beginState).trans
    (by rw [through1024,step1052])

theorem excluded1931 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1931 = state1052.value :=
  excluded_of_chunks (rounds:=1052) (by decide) through1052 (by decide)

end term1931

namespace term1933

private def stepPoint : ℕ := point/1933
private def beginState : IntegerCarry := ⟨cutAt point cap/1933+1,0⟩

private def state256 : IntegerCarry := ⟨258,-574⟩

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

private def state768 : IntegerCarry := ⟨975,-2043⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨9578,-19942⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1052 : IntegerCarry := ⟨277740,6⟩

private theorem step1052 : IntegerCarry.advance stepPoint Base18.values 28 state1024 = state1052 := by
  decide +kernel

private theorem through1052 : IntegerCarry.advance stepPoint Base18.values 1052 beginState = state1052 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 28 beginState).trans
    (by rw [through1024,step1052])

theorem excluded1933 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1933 = state1052.value :=
  excluded_of_chunks (rounds:=1052) (by decide) through1052 (by decide)

end term1933

namespace term1949

private def stepPoint : ℕ := point/1949
private def beginState : IntegerCarry := ⟨cutAt point cap/1949+1,0⟩

private def state256 : IntegerCarry := ⟨258,-602⟩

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

private def state768 : IntegerCarry := ⟨984,-2124⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨11478,-22648⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1047 : IntegerCarry := ⟨275460,-2⟩

private theorem step1047 : IntegerCarry.advance stepPoint Base18.values 23 state1024 = state1047 := by
  decide +kernel

private theorem through1047 : IntegerCarry.advance stepPoint Base18.values 1047 beginState = state1047 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 23 beginState).trans
    (by rw [through1024,step1047])

theorem excluded1949 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1949 = state1047.value :=
  excluded_of_chunks (rounds:=1047) (by decide) through1047 (by decide)

end term1949

namespace term1951

private def stepPoint : ℕ := point/1951
private def beginState : IntegerCarry := ⟨cutAt point cap/1951+1,0⟩

private def state256 : IntegerCarry := ⟨258,-612⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-850⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨983,-2122⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨11466,-22624⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1047 : IntegerCarry := ⟨275178,-2⟩

private theorem step1047 : IntegerCarry.advance stepPoint Base18.values 23 state1024 = state1047 := by
  decide +kernel

private theorem through1047 : IntegerCarry.advance stepPoint Base18.values 1047 beginState = state1047 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 23 beginState).trans
    (by rw [through1024,step1047])

theorem excluded1951 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1951 = state1047.value :=
  excluded_of_chunks (rounds:=1047) (by decide) through1047 (by decide)

end term1951

namespace term1973

private def stepPoint : ℕ := point/1973
private def beginState : IntegerCarry := ⟨cutAt point cap/1973+1,0⟩

private def state256 : IntegerCarry := ⟨258,-564⟩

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

private def state768 : IntegerCarry := ⟨994,-2117⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨15118,-30713⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1041 : IntegerCarry := ⟨272109,43⟩

private theorem step1041 : IntegerCarry.advance stepPoint Base18.values 17 state1024 = state1041 := by
  decide +kernel

private theorem through1041 : IntegerCarry.advance stepPoint Base18.values 1041 beginState = state1041 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 17 beginState).trans
    (by rw [through1024,step1041])

theorem excluded1973 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1973 = state1041.value :=
  excluded_of_chunks (rounds:=1041) (by decide) through1041 (by decide)

end term1973

namespace term1979

private def stepPoint : ℕ := point/1979
private def beginState : IntegerCarry := ⟨cutAt point cap/1979+1,0⟩

private def state256 : IntegerCarry := ⟨258,-557⟩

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

private def state768 : IntegerCarry := ⟨998,-2124⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨16956,-33373⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1039 : IntegerCarry := ⟨271284,61⟩

private theorem step1039 : IntegerCarry.advance stepPoint Base18.values 15 state1024 = state1039 := by
  decide +kernel

private theorem through1039 : IntegerCarry.advance stepPoint Base18.values 1039 beginState = state1039 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 15 beginState).trans
    (by rw [through1024,step1039])

theorem excluded1979 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1979 = state1039.value :=
  excluded_of_chunks (rounds:=1039) (by decide) through1039 (by decide)

end term1979

namespace term1987

private def stepPoint : ℕ := point/1987
private def beginState : IntegerCarry := ⟨cutAt point cap/1987+1,0⟩

private def state256 : IntegerCarry := ⟨258,-550⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-780⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1001,-2128⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨19300,-36937⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1037 : IntegerCarry := ⟨270192,62⟩

private theorem step1037 : IntegerCarry.advance stepPoint Base18.values 13 state1024 = state1037 := by
  decide +kernel

private theorem through1037 : IntegerCarry.advance stepPoint Base18.values 1037 beginState = state1037 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 13 beginState).trans
    (by rw [through1024,step1037])

theorem excluded1987 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1987 = state1037.value :=
  excluded_of_chunks (rounds:=1037) (by decide) through1037 (by decide)

end term1987

namespace term1993

private def stepPoint : ℕ := point/1993
private def beginState : IntegerCarry := ⟨cutAt point cap/1993+1,0⟩

private def state256 : IntegerCarry := ⟨258,-569⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-792⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1002,-2141⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨20722,-41279⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1036 : IntegerCarry := ⟨269379,48⟩

private theorem step1036 : IntegerCarry.advance stepPoint Base18.values 12 state1024 = state1036 := by
  decide +kernel

private theorem through1036 : IntegerCarry.advance stepPoint Base18.values 1036 beginState = state1036 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 12 beginState).trans
    (by rw [through1024,step1036])

theorem excluded1993 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1993 = state1036.value :=
  excluded_of_chunks (rounds:=1036) (by decide) through1036 (by decide)

end term1993

namespace term1997

private def stepPoint : ℕ := point/1997
private def beginState : IntegerCarry := ⟨cutAt point cap/1997+1,0⟩

private def state256 : IntegerCarry := ⟨258,-603⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-825⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1007,-2170⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨24440,-48739⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1034 : IntegerCarry := ⟨268839,24⟩

private theorem step1034 : IntegerCarry.advance stepPoint Base18.values 10 state1024 = state1034 := by
  decide +kernel

private theorem through1034 : IntegerCarry.advance stepPoint Base18.values 1034 beginState = state1034 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 10 beginState).trans
    (by rw [through1024,step1034])

theorem excluded1997 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1997 = state1034.value :=
  excluded_of_chunks (rounds:=1034) (by decide) through1034 (by decide)

end term1997

namespace term1999

private def stepPoint : ℕ := point/1999
private def beginState : IntegerCarry := ⟨cutAt point cap/1999+1,0⟩

private def state256 : IntegerCarry := ⟨258,-588⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-816⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1006,-2164⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨24416,-48683⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1034 : IntegerCarry := ⟨268570,31⟩

private theorem step1034 : IntegerCarry.advance stepPoint Base18.values 10 state1024 = state1034 := by
  decide +kernel

private theorem through1034 : IntegerCarry.advance stepPoint Base18.values 1034 beginState = state1034 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 10 beginState).trans
    (by rw [through1024,step1034])

theorem excluded1999 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1999 = state1034.value :=
  excluded_of_chunks (rounds:=1034) (by decide) through1034 (by decide)

end term1999

namespace term2003

private def stepPoint : ℕ := point/2003
private def beginState : IntegerCarry := ⟨cutAt point cap/2003+1,0⟩

private def state256 : IntegerCarry := ⟨258,-559⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-791⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1008,-2137⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨26804,-50997⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1033 : IntegerCarry := ⟨268034,58⟩

private theorem step1033 : IntegerCarry.advance stepPoint Base18.values 9 state1024 = state1033 := by
  decide +kernel

private theorem through1033 : IntegerCarry.advance stepPoint Base18.values 1033 beginState = state1033 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 9 beginState).trans
    (by rw [through1024,step1033])

theorem excluded2003 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2003 = state1033.value :=
  excluded_of_chunks (rounds:=1033) (by decide) through1033 (by decide)

end term2003

namespace term2011

private def stepPoint : ℕ := point/2011
private def beginState : IntegerCarry := ⟨cutAt point cap/2011+1,0⟩

private def state256 : IntegerCarry := ⟨258,-630⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-844⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1012,-2204⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨33371,-64199⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1031 : IntegerCarry := ⟨266968,-1⟩

private theorem step1031 : IntegerCarry.advance stepPoint Base18.values 7 state1024 = state1031 := by
  decide +kernel

private theorem through1031 : IntegerCarry.advance stepPoint Base18.values 1031 beginState = state1031 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 7 beginState).trans
    (by rw [through1024,step1031])

theorem excluded2011 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2011 = state1031.value :=
  excluded_of_chunks (rounds:=1031) (by decide) through1031 (by decide)

end term2011

namespace term2017

private def stepPoint : ℕ := point/2017
private def beginState : IntegerCarry := ⟨cutAt point cap/2017+1,0⟩

private def state256 : IntegerCarry := ⟨258,-643⟩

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

private def state768 : IntegerCarry := ⟨1016,-2208⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨44363,-79855⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1029 : IntegerCarry := ⟨266173,-3⟩

private theorem step1029 : IntegerCarry.advance stepPoint Base18.values 5 state1024 = state1029 := by
  decide +kernel

private theorem through1029 : IntegerCarry.advance stepPoint Base18.values 1029 beginState = state1029 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 5 beginState).trans
    (by rw [through1024,step1029])

theorem excluded2017 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2017 = state1029.value :=
  excluded_of_chunks (rounds:=1029) (by decide) through1029 (by decide)

end term2017

namespace term2027

private def stepPoint : ℕ := point/2027
private def beginState : IntegerCarry := ⟨cutAt point cap/2027+1,0⟩

private def state256 : IntegerCarry := ⟨258,-636⟩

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

private def state768 : IntegerCarry := ⟨1019,-2211⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨66215,-110363⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1027 : IntegerCarry := ⟨264860,-5⟩

private theorem step1027 : IntegerCarry.advance stepPoint Base18.values 3 state1024 = state1027 := by
  decide +kernel

private theorem through1027 : IntegerCarry.advance stepPoint Base18.values 1027 beginState = state1027 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 3 beginState).trans
    (by rw [through1024,step1027])

theorem excluded2027 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2027 = state1027.value :=
  excluded_of_chunks (rounds:=1027) (by decide) through1027 (by decide)

end term2027

namespace term2029

private def stepPoint : ℕ := point/2029
private def beginState : IntegerCarry := ⟨cutAt point cap/2029+1,0⟩

private def state256 : IntegerCarry := ⟨258,-634⟩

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

private def state768 : IntegerCarry := ⟨1022,-2224⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨88200,-132311⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1026 : IntegerCarry := ⟨264599,-12⟩

private theorem step1026 : IntegerCarry.advance stepPoint Base18.values 2 state1024 = state1026 := by
  decide +kernel

private theorem through1026 : IntegerCarry.advance stepPoint Base18.values 1026 beginState = state1026 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 2 beginState).trans
    (by rw [through1024,step1026])

theorem excluded2029 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2029 = state1026.value :=
  excluded_of_chunks (rounds:=1026) (by decide) through1026 (by decide)

end term2029

namespace term2039

private def stepPoint : ℕ := point/2039
private def beginState : IntegerCarry := ⟨cutAt point cap/2039+1,0⟩

private def state256 : IntegerCarry := ⟨258,-676⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-893⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1025,-2261⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨263302,-35⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

theorem excluded2039 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2039 = state1024.value :=
  excluded_of_chunks (rounds:=1024) (by decide) through1024 (by decide)

end term2039

private def cacheWords : ℕ → ℤ
  | 1889 => -101
  | 1901 => -42
  | 1907 => -50
  | 1913 => -26
  | 1931 => 7
  | 1933 => 6
  | 1949 => -2
  | 1951 => -2
  | 1973 => 43
  | 1979 => 61
  | 1987 => 62
  | 1993 => 48
  | 1997 => 24
  | 1999 => 31
  | 2003 => 58
  | 2011 => -1
  | 2017 => -3
  | 2027 => -5
  | 2029 => -12
  | 2039 => -35
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1889≤k) (hi : k≤2047) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1889.excluded1889
  · exact ((by decide +kernel : ¬IsPrimePow 1890) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1891) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1892) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1893) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1894) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1895) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1896) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1897) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1898) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1899) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1900) power).elim
  · exact term1901.excluded1901
  · exact ((by decide +kernel : ¬IsPrimePow 1902) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1903) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1904) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1905) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1906) power).elim
  · exact term1907.excluded1907
  · exact ((by decide +kernel : ¬IsPrimePow 1908) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1909) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1910) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1911) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1912) power).elim
  · exact term1913.excluded1913
  · exact ((by decide +kernel : ¬IsPrimePow 1914) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1915) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1916) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1917) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1918) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1919) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1920) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1921) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1922) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1923) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1924) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1925) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1926) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1927) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1928) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1929) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1930) power).elim
  · exact term1931.excluded1931
  · exact ((by decide +kernel : ¬IsPrimePow 1932) power).elim
  · exact term1933.excluded1933
  · exact ((by decide +kernel : ¬IsPrimePow 1934) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1935) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1936) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1937) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1938) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1939) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1940) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1941) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1942) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1943) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1944) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1945) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1946) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1947) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1948) power).elim
  · exact term1949.excluded1949
  · exact ((by decide +kernel : ¬IsPrimePow 1950) power).elim
  · exact term1951.excluded1951
  · exact ((by decide +kernel : ¬IsPrimePow 1952) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1953) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1954) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1955) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1956) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1957) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1958) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1959) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1960) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1961) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1962) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1963) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1964) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1965) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1966) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1967) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1968) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1969) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1970) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1971) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1972) power).elim
  · exact term1973.excluded1973
  · exact ((by decide +kernel : ¬IsPrimePow 1974) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1975) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1976) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1977) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1978) power).elim
  · exact term1979.excluded1979
  · exact ((by decide +kernel : ¬IsPrimePow 1980) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1981) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1982) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1983) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1984) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1985) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1986) power).elim
  · exact term1987.excluded1987
  · exact ((by decide +kernel : ¬IsPrimePow 1988) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1989) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1990) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1991) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1992) power).elim
  · exact term1993.excluded1993
  · exact ((by decide +kernel : ¬IsPrimePow 1994) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1995) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1996) power).elim
  · exact term1997.excluded1997
  · exact ((by decide +kernel : ¬IsPrimePow 1998) power).elim
  · exact term1999.excluded1999
  · exact ((by decide +kernel : ¬IsPrimePow 2000) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2001) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2002) power).elim
  · exact term2003.excluded2003
  · exact ((by decide +kernel : ¬IsPrimePow 2004) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2005) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2006) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2007) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2008) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2009) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2010) power).elim
  · exact term2011.excluded2011
  · exact ((by decide +kernel : ¬IsPrimePow 2012) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2013) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2014) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2015) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2016) power).elim
  · exact term2017.excluded2017
  · exact ((by decide +kernel : ¬IsPrimePow 2018) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2019) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2020) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2021) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2022) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2023) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2024) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2025) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2026) power).elim
  · exact term2027.excluded2027
  · exact ((by decide +kernel : ¬IsPrimePow 2028) power).elim
  · exact term2029.excluded2029
  · exact ((by decide +kernel : ¬IsPrimePow 2030) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2031) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2032) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2033) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2034) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2035) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2036) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2037) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2038) power).elim
  · exact term2039.excluded2039
  · exact ((by decide +kernel : ¬IsPrimePow 2040) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2041) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2042) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2043) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2044) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2045) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2046) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 2047) power).elim

private def cachedStep := cutSmallCached point cap 1889 2047 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1889) (last:=2047)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small2047 : PsiCarry := cutState% cachedStep, 159, small1888

private theorem checked : walk cachedStep 159 small1888 = small2047 := by
  decide +kernel

theorem smallCorrect2047 : SmallCorrect point cap small2047 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 159 smallCorrect1888
  rwa [checked] at exactState

#print axioms smallCorrect2047

end OppermannP2.MobiusChebyshev.Anchor29.Cut
