import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough3630

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term3631

private def stepPoint : ℕ := point/3631
private def beginState : IntegerCarry := ⟨cutAt point cap/3631+1,0⟩

private def state256 : IntegerCarry := ⟨258,-602⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1208⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨930,-1825⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4770,-9652⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1085 : IntegerCarry := ⟨295716,-159⟩

private theorem step1085 : IntegerCarry.advance stepPoint Base18.values 61 state1024 = state1085 := by
  decide +kernel

private theorem through1085 : IntegerCarry.advance stepPoint Base18.values 1085 beginState = state1085 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 61 beginState).trans
    (by rw [through1024,step1085])

theorem excluded3631 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3631 = state1085.value :=
  excluded_of_chunks (rounds:=1085) (by decide) through1085 (by decide)

end term3631

namespace term3637

private def stepPoint : ℕ := point/3637
private def beginState : IntegerCarry := ⟨cutAt point cap/3637+1,0⟩

private def state256 : IntegerCarry := ⟨258,-588⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1175⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨932,-1816⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4840,-9775⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1084 : IntegerCarry := ⟨295228,-139⟩

private theorem step1084 : IntegerCarry.advance stepPoint Base18.values 60 state1024 = state1084 := by
  decide +kernel

private theorem through1084 : IntegerCarry.advance stepPoint Base18.values 1084 beginState = state1084 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 60 beginState).trans
    (by rw [through1024,step1084])

theorem excluded3637 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3637 = state1084.value :=
  excluded_of_chunks (rounds:=1084) (by decide) through1084 (by decide)

end term3637

namespace term3643

private def stepPoint : ℕ := point/3643
private def beginState : IntegerCarry := ⟨cutAt point cap/3643+1,0⟩

private def state256 : IntegerCarry := ⟨258,-588⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1175⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨933,-1826⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨4913,-9845⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1083 : IntegerCarry := ⟨294742,-142⟩

private theorem step1083 : IntegerCarry.advance stepPoint Base18.values 59 state1024 = state1083 := by
  decide +kernel

private theorem through1083 : IntegerCarry.advance stepPoint Base18.values 1083 beginState = state1083 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 59 beginState).trans
    (by rw [through1024,step1083])

theorem excluded3643 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3643 = state1083.value :=
  excluded_of_chunks (rounds:=1083) (by decide) through1083 (by decide)

end term3643

namespace term3659

private def stepPoint : ℕ := point/3659
private def beginState : IntegerCarry := ⟨cutAt point cap/3659+1,0⟩

private def state256 : IntegerCarry := ⟨258,-563⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1118⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨935,-1795⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5060,-9839⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1081 : IntegerCarry := ⟨293453,-98⟩

private theorem step1081 : IntegerCarry.advance stepPoint Base18.values 57 state1024 = state1081 := by
  decide +kernel

private theorem through1081 : IntegerCarry.advance stepPoint Base18.values 1081 beginState = state1081 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 57 beginState).trans
    (by rw [through1024,step1081])

theorem excluded3659 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3659 = state1081.value :=
  excluded_of_chunks (rounds:=1081) (by decide) through1081 (by decide)

end term3659

namespace term3671

private def stepPoint : ℕ := point/3671
private def beginState : IntegerCarry := ⟨cutAt point cap/3671+1,0⟩

private def state256 : IntegerCarry := ⟨258,-567⟩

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

private def state768 : IntegerCarry := ⟨938,-1817⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5224,-10084⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1079 : IntegerCarry := ⟨292494,-101⟩

private theorem step1079 : IntegerCarry.advance stepPoint Base18.values 55 state1024 = state1079 := by
  decide +kernel

private theorem through1079 : IntegerCarry.advance stepPoint Base18.values 1079 beginState = state1079 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 55 beginState).trans
    (by rw [through1024,step1079])

theorem excluded3671 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3671 = state1079.value :=
  excluded_of_chunks (rounds:=1079) (by decide) through1079 (by decide)

end term3671

namespace term3673

private def stepPoint : ℕ := point/3673
private def beginState : IntegerCarry := ⟨cutAt point cap/3673+1,0⟩

private def state256 : IntegerCarry := ⟨258,-576⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1115⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨937,-1825⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5221,-10090⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1079 : IntegerCarry := ⟨292334,-113⟩

private theorem step1079 : IntegerCarry.advance stepPoint Base18.values 55 state1024 = state1079 := by
  decide +kernel

private theorem through1079 : IntegerCarry.advance stepPoint Base18.values 1079 beginState = state1079 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 55 beginState).trans
    (by rw [through1024,step1079])

theorem excluded3673 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3673 = state1079.value :=
  excluded_of_chunks (rounds:=1079) (by decide) through1079 (by decide)

end term3673

namespace term3677

private def stepPoint : ℕ := point/3677
private def beginState : IntegerCarry := ⟨cutAt point cap/3677+1,0⟩

private def state256 : IntegerCarry := ⟨258,-568⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1103⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨939,-1817⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5310,-10257⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1078 : IntegerCarry := ⟨292016,-102⟩

private theorem step1078 : IntegerCarry.advance stepPoint Base18.values 54 state1024 = state1078 := by
  decide +kernel

private theorem through1078 : IntegerCarry.advance stepPoint Base18.values 1078 beginState = state1078 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 54 beginState).trans
    (by rw [through1024,step1078])

theorem excluded3677 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3677 = state1078.value :=
  excluded_of_chunks (rounds:=1078) (by decide) through1078 (by decide)

end term3677

namespace term3691

private def stepPoint : ℕ := point/3691
private def beginState : IntegerCarry := ⟨cutAt point cap/3691+1,0⟩

private def state256 : IntegerCarry := ⟨258,-579⟩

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

private def state768 : IntegerCarry := ⟨942,-1817⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5489,-10805⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1076 : IntegerCarry := ⟨290909,-91⟩

private theorem step1076 : IntegerCarry.advance stepPoint Base18.values 52 state1024 = state1076 := by
  decide +kernel

private theorem through1076 : IntegerCarry.advance stepPoint Base18.values 1076 beginState = state1076 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 52 beginState).trans
    (by rw [through1024,step1076])

theorem excluded3691 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3691 = state1076.value :=
  excluded_of_chunks (rounds:=1076) (by decide) through1076 (by decide)

end term3691

namespace term3697

private def stepPoint : ℕ := point/3697
private def beginState : IntegerCarry := ⟨cutAt point cap/3697+1,0⟩

private def state256 : IntegerCarry := ⟨258,-580⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1076⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨943,-1818⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5586,-11008⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1075 : IntegerCarry := ⟨290436,-99⟩

private theorem step1075 : IntegerCarry.advance stepPoint Base18.values 51 state1024 = state1075 := by
  decide +kernel

private theorem through1075 : IntegerCarry.advance stepPoint Base18.values 1075 beginState = state1075 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 51 beginState).trans
    (by rw [through1024,step1075])

theorem excluded3697 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3697 = state1075.value :=
  excluded_of_chunks (rounds:=1075) (by decide) through1075 (by decide)

end term3697

namespace term3701

private def stepPoint : ℕ := point/3701
private def beginState : IntegerCarry := ⟨cutAt point cap/3701+1,0⟩

private def state256 : IntegerCarry := ⟨258,-587⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1070⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨942,-1815⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5580,-10986⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1075 : IntegerCarry := ⟨290123,-89⟩

private theorem step1075 : IntegerCarry.advance stepPoint Base18.values 51 state1024 = state1075 := by
  decide +kernel

private theorem through1075 : IntegerCarry.advance stepPoint Base18.values 1075 beginState = state1075 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 51 beginState).trans
    (by rw [through1024,step1075])

theorem excluded3701 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3701 = state1075.value :=
  excluded_of_chunks (rounds:=1075) (by decide) through1075 (by decide)

end term3701

namespace term3709

private def stepPoint : ℕ := point/3709
private def beginState : IntegerCarry := ⟨cutAt point cap/3709+1,0⟩

private def state256 : IntegerCarry := ⟨258,-613⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1085⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨943,-1839⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5677,-11206⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1074 : IntegerCarry := ⟨289497,-113⟩

private theorem step1074 : IntegerCarry.advance stepPoint Base18.values 50 state1024 = state1074 := by
  decide +kernel

private theorem through1074 : IntegerCarry.advance stepPoint Base18.values 1074 beginState = state1074 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 50 beginState).trans
    (by rw [through1024,step1074])

theorem excluded3709 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3709 = state1074.value :=
  excluded_of_chunks (rounds:=1074) (by decide) through1074 (by decide)

end term3709

namespace term3719

private def stepPoint : ℕ := point/3719
private def beginState : IntegerCarry := ⟨cutAt point cap/3719+1,0⟩

private def state256 : IntegerCarry := ⟨258,-620⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1076⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨947,-1844⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5893,-11874⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1072 : IntegerCarry := ⟨288718,-118⟩

private theorem step1072 : IntegerCarry.advance stepPoint Base18.values 48 state1024 = state1072 := by
  decide +kernel

private theorem through1072 : IntegerCarry.advance stepPoint Base18.values 1072 beginState = state1072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 48 beginState).trans
    (by rw [through1024,step1072])

theorem excluded3719 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3719 = state1072.value :=
  excluded_of_chunks (rounds:=1072) (by decide) through1072 (by decide)

end term3719

namespace term3721

private def stepPoint : ℕ := point/3721
private def beginState : IntegerCarry := ⟨cutAt point cap/3721+1,0⟩

private def state256 : IntegerCarry := ⟨258,-598⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1057⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨947,-1821⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨5890,-11843⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1072 : IntegerCarry := ⟨288563,-92⟩

private theorem step1072 : IntegerCarry.advance stepPoint Base18.values 48 state1024 = state1072 := by
  decide +kernel

private theorem through1072 : IntegerCarry.advance stepPoint Base18.values 1072 beginState = state1072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 48 beginState).trans
    (by rw [through1024,step1072])

theorem excluded3721 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3721 = state1072.value :=
  excluded_of_chunks (rounds:=1072) (by decide) through1072 (by decide)

end term3721

namespace term3727

private def stepPoint : ℕ := point/3727
private def beginState : IntegerCarry := ⟨cutAt point cap/3727+1,0⟩

private def state256 : IntegerCarry := ⟨258,-626⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1063⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨948,-1841⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6003,-12215⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1071 : IntegerCarry := ⟨288099,-115⟩

private theorem step1071 : IntegerCarry.advance stepPoint Base18.values 47 state1024 = state1071 := by
  decide +kernel

private theorem through1071 : IntegerCarry.advance stepPoint Base18.values 1071 beginState = state1071 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 47 beginState).trans
    (by rw [through1024,step1071])

theorem excluded3727 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3727 = state1071.value :=
  excluded_of_chunks (rounds:=1071) (by decide) through1071 (by decide)

end term3727

namespace term3733

private def stepPoint : ℕ := point/3733
private def beginState : IntegerCarry := ⟨cutAt point cap/3733+1,0⟩

private def state256 : IntegerCarry := ⟨258,-600⟩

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

private def state768 : IntegerCarry := ⟨950,-1822⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6120,-12551⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1070 : IntegerCarry := ⟨287636,-90⟩

private theorem step1070 : IntegerCarry.advance stepPoint Base18.values 46 state1024 = state1070 := by
  decide +kernel

private theorem through1070 : IntegerCarry.advance stepPoint Base18.values 1070 beginState = state1070 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 46 beginState).trans
    (by rw [through1024,step1070])

theorem excluded3733 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3733 = state1070.value :=
  excluded_of_chunks (rounds:=1070) (by decide) through1070 (by decide)

end term3733

namespace term3739

private def stepPoint : ℕ := point/3739
private def beginState : IntegerCarry := ⟨cutAt point cap/3739+1,0⟩

private def state256 : IntegerCarry := ⟨258,-597⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1024⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨951,-1823⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6243,-12789⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1069 : IntegerCarry := ⟨287174,-83⟩

private theorem step1069 : IntegerCarry.advance stepPoint Base18.values 45 state1024 = state1069 := by
  decide +kernel

private theorem through1069 : IntegerCarry.advance stepPoint Base18.values 1069 beginState = state1069 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 45 beginState).trans
    (by rw [through1024,step1069])

theorem excluded3739 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3739 = state1069.value :=
  excluded_of_chunks (rounds:=1069) (by decide) through1069 (by decide)

end term3739

namespace term3761

private def stepPoint : ℕ := point/3761
private def beginState : IntegerCarry := ⟨cutAt point cap/3761+1,0⟩

private def state256 : IntegerCarry := ⟨258,-600⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1003⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨955,-1848⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6640,-14008⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1066 : IntegerCarry := ⟨285494,-78⟩

private theorem step1066 : IntegerCarry.advance stepPoint Base18.values 42 state1024 = state1066 := by
  decide +kernel

private theorem through1066 : IntegerCarry.advance stepPoint Base18.values 1066 beginState = state1066 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 42 beginState).trans
    (by rw [through1024,step1066])

theorem excluded3761 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3761 = state1066.value :=
  excluded_of_chunks (rounds:=1066) (by decide) through1066 (by decide)

end term3761

namespace term3767

private def stepPoint : ℕ := point/3767
private def beginState : IntegerCarry := ⟨cutAt point cap/3767+1,0⟩

private def state256 : IntegerCarry := ⟨258,-622⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-994⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨957,-1873⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6787,-14302⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1065 : IntegerCarry := ⟨285039,-77⟩

private theorem step1065 : IntegerCarry.advance stepPoint Base18.values 41 state1024 = state1065 := by
  decide +kernel

private theorem through1065 : IntegerCarry.advance stepPoint Base18.values 1065 beginState = state1065 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 41 beginState).trans
    (by rw [through1024,step1065])

theorem excluded3767 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3767 = state1065.value :=
  excluded_of_chunks (rounds:=1065) (by decide) through1065 (by decide)

end term3767

namespace term3769

private def stepPoint : ℕ := point/3769
private def beginState : IntegerCarry := ⟨cutAt point cap/3769+1,0⟩

private def state256 : IntegerCarry := ⟨258,-618⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-990⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨956,-1855⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6784,-14290⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1065 : IntegerCarry := ⟨284888,-72⟩

private theorem step1065 : IntegerCarry.advance stepPoint Base18.values 41 state1024 = state1065 := by
  decide +kernel

private theorem through1065 : IntegerCarry.advance stepPoint Base18.values 1065 beginState = state1065 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 41 beginState).trans
    (by rw [through1024,step1065])

theorem excluded3769 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3769 = state1065.value :=
  excluded_of_chunks (rounds:=1065) (by decide) through1065 (by decide)

end term3769

namespace term3779

private def stepPoint : ℕ := point/3779
private def beginState : IntegerCarry := ⟨cutAt point cap/3779+1,0⟩

private def state256 : IntegerCarry := ⟨258,-654⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-1013⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨957,-1909⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨6931,-14448⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1064 : IntegerCarry := ⟨284134,-102⟩

private theorem step1064 : IntegerCarry.advance stepPoint Base18.values 40 state1024 = state1064 := by
  decide +kernel

private theorem through1064 : IntegerCarry.advance stepPoint Base18.values 1064 beginState = state1064 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 40 beginState).trans
    (by rw [through1024,step1064])

theorem excluded3779 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3779 = state1064.value :=
  excluded_of_chunks (rounds:=1064) (by decide) through1064 (by decide)

end term3779

namespace term3793

private def stepPoint : ℕ := point/3793
private def beginState : IntegerCarry := ⟨cutAt point cap/3793+1,0⟩

private def state256 : IntegerCarry := ⟨258,-604⟩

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

private def state768 : IntegerCarry := ⟨960,-1885⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨7259,-14336⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1062 : IntegerCarry := ⟨283086,-45⟩

private theorem step1062 : IntegerCarry.advance stepPoint Base18.values 38 state1024 = state1062 := by
  decide +kernel

private theorem through1062 : IntegerCarry.advance stepPoint Base18.values 1062 beginState = state1062 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 38 beginState).trans
    (by rw [through1024,step1062])

theorem excluded3793 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3793 = state1062.value :=
  excluded_of_chunks (rounds:=1062) (by decide) through1062 (by decide)

end term3793

namespace term3797

private def stepPoint : ℕ := point/3797
private def beginState : IntegerCarry := ⟨cutAt point cap/3797+1,0⟩

private def state256 : IntegerCarry := ⟨258,-614⟩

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

private def state768 : IntegerCarry := ⟨962,-1923⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨7442,-14522⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1061 : IntegerCarry := ⟨282787,-56⟩

private theorem step1061 : IntegerCarry.advance stepPoint Base18.values 37 state1024 = state1061 := by
  decide +kernel

private theorem through1061 : IntegerCarry.advance stepPoint Base18.values 1061 beginState = state1061 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 37 beginState).trans
    (by rw [through1024,step1061])

theorem excluded3797 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3797 = state1061.value :=
  excluded_of_chunks (rounds:=1061) (by decide) through1061 (by decide)

end term3797

namespace term3803

private def stepPoint : ℕ := point/3803
private def beginState : IntegerCarry := ⟨cutAt point cap/3803+1,0⟩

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

private def state768 : IntegerCarry := ⟨964,-1931⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨7631,-14883⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1060 : IntegerCarry := ⟨282341,-39⟩

private theorem step1060 : IntegerCarry.advance stepPoint Base18.values 36 state1024 = state1060 := by
  decide +kernel

private theorem through1060 : IntegerCarry.advance stepPoint Base18.values 1060 beginState = state1060 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 36 beginState).trans
    (by rw [through1024,step1060])

theorem excluded3803 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3803 = state1060.value :=
  excluded_of_chunks (rounds:=1060) (by decide) through1060 (by decide)

end term3803

namespace term3821

private def stepPoint : ℕ := point/3821
private def beginState : IntegerCarry := ⟨cutAt point cap/3821+1,0⟩

private def state256 : IntegerCarry := ⟨258,-616⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-916⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨966,-1963⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨8029,-15244⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1058 : IntegerCarry := ⟨281011,-35⟩

private theorem step1058 : IntegerCarry.advance stepPoint Base18.values 34 state1024 = state1058 := by
  decide +kernel

private theorem through1058 : IntegerCarry.advance stepPoint Base18.values 1058 beginState = state1058 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 34 beginState).trans
    (by rw [through1024,step1058])

theorem excluded3821 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3821 = state1058.value :=
  excluded_of_chunks (rounds:=1058) (by decide) through1058 (by decide)

end term3821

namespace term3823

private def stepPoint : ℕ := point/3823
private def beginState : IntegerCarry := ⟨cutAt point cap/3823+1,0⟩

private def state256 : IntegerCarry := ⟨258,-609⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-917⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨969,-2001⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨8261,-15718⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1057 : IntegerCarry := ⟨280864,-45⟩

private theorem step1057 : IntegerCarry.advance stepPoint Base18.values 33 state1024 = state1057 := by
  decide +kernel

private theorem through1057 : IntegerCarry.advance stepPoint Base18.values 1057 beginState = state1057 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 33 beginState).trans
    (by rw [through1024,step1057])

theorem excluded3823 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3823 = state1057.value :=
  excluded_of_chunks (rounds:=1057) (by decide) through1057 (by decide)

end term3823

namespace term3833

private def stepPoint : ℕ := point/3833
private def beginState : IntegerCarry := ⟨cutAt point cap/3833+1,0⟩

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

private def state768 : IntegerCarry := ⟨970,-2013⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨8489,-16423⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1056 : IntegerCarry := ⟨280131,-41⟩

private theorem step1056 : IntegerCarry.advance stepPoint Base18.values 32 state1024 = state1056 := by
  decide +kernel

private theorem through1056 : IntegerCarry.advance stepPoint Base18.values 1056 beginState = state1056 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 32 beginState).trans
    (by rw [through1024,step1056])

theorem excluded3833 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3833 = state1056.value :=
  excluded_of_chunks (rounds:=1056) (by decide) through1056 (by decide)

end term3833

namespace term3847

private def stepPoint : ℕ := point/3847
private def beginState : IntegerCarry := ⟨cutAt point cap/3847+1,0⟩

private def state256 : IntegerCarry := ⟨258,-603⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨514,-875⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨973,-2025⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨9004,-18517⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1054 : IntegerCarry := ⟨279112,-13⟩

private theorem step1054 : IntegerCarry.advance stepPoint Base18.values 30 state1024 = state1054 := by
  decide +kernel

private theorem through1054 : IntegerCarry.advance stepPoint Base18.values 1054 beginState = state1054 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 30 beginState).trans
    (by rw [through1024,step1054])

theorem excluded3847 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3847 = state1054.value :=
  excluded_of_chunks (rounds:=1054) (by decide) through1054 (by decide)

end term3847

private def cacheWords : ℕ → ℤ
  | 3631 => -159
  | 3637 => -139
  | 3643 => -142
  | 3659 => -98
  | 3671 => -101
  | 3673 => -113
  | 3677 => -102
  | 3691 => -91
  | 3697 => -99
  | 3701 => -89
  | 3709 => -113
  | 3719 => -118
  | 3721 => -92
  | 3727 => -115
  | 3733 => -90
  | 3739 => -83
  | 3761 => -78
  | 3767 => -77
  | 3769 => -72
  | 3779 => -102
  | 3793 => -45
  | 3797 => -56
  | 3803 => -39
  | 3821 => -35
  | 3823 => -45
  | 3833 => -41
  | 3847 => -13
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 3631≤k) (hi : k≤3850) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term3631.excluded3631
  · exact ((by decide +kernel : ¬IsPrimePow 3632) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3633) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3634) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3635) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3636) power).elim
  · exact term3637.excluded3637
  · exact ((by decide +kernel : ¬IsPrimePow 3638) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3639) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3640) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3641) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3642) power).elim
  · exact term3643.excluded3643
  · exact ((by decide +kernel : ¬IsPrimePow 3644) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3645) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3646) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3647) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3648) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3649) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3650) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3651) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3652) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3653) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3654) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3655) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3656) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3657) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3658) power).elim
  · exact term3659.excluded3659
  · exact ((by decide +kernel : ¬IsPrimePow 3660) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3661) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3662) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3663) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3664) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3665) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3666) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3667) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3668) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3669) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3670) power).elim
  · exact term3671.excluded3671
  · exact ((by decide +kernel : ¬IsPrimePow 3672) power).elim
  · exact term3673.excluded3673
  · exact ((by decide +kernel : ¬IsPrimePow 3674) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3675) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3676) power).elim
  · exact term3677.excluded3677
  · exact ((by decide +kernel : ¬IsPrimePow 3678) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3679) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3680) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3681) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3682) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3683) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3684) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3685) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3686) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3687) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3688) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3689) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3690) power).elim
  · exact term3691.excluded3691
  · exact ((by decide +kernel : ¬IsPrimePow 3692) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3693) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3694) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3695) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3696) power).elim
  · exact term3697.excluded3697
  · exact ((by decide +kernel : ¬IsPrimePow 3698) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3699) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3700) power).elim
  · exact term3701.excluded3701
  · exact ((by decide +kernel : ¬IsPrimePow 3702) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3703) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3704) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3705) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3706) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3707) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3708) power).elim
  · exact term3709.excluded3709
  · exact ((by decide +kernel : ¬IsPrimePow 3710) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3711) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3712) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3713) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3714) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3715) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3716) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3717) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3718) power).elim
  · exact term3719.excluded3719
  · exact ((by decide +kernel : ¬IsPrimePow 3720) power).elim
  · exact term3721.excluded3721
  · exact ((by decide +kernel : ¬IsPrimePow 3722) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3723) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3724) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3725) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3726) power).elim
  · exact term3727.excluded3727
  · exact ((by decide +kernel : ¬IsPrimePow 3728) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3729) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3730) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3731) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3732) power).elim
  · exact term3733.excluded3733
  · exact ((by decide +kernel : ¬IsPrimePow 3734) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3735) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3736) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3737) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3738) power).elim
  · exact term3739.excluded3739
  · exact ((by decide +kernel : ¬IsPrimePow 3740) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3741) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3742) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3743) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3744) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3745) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3746) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3747) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3748) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3749) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3750) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3751) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3752) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3753) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3754) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3755) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3756) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3757) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3758) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3759) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3760) power).elim
  · exact term3761.excluded3761
  · exact ((by decide +kernel : ¬IsPrimePow 3762) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3763) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3764) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3765) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3766) power).elim
  · exact term3767.excluded3767
  · exact ((by decide +kernel : ¬IsPrimePow 3768) power).elim
  · exact term3769.excluded3769
  · exact ((by decide +kernel : ¬IsPrimePow 3770) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3771) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3772) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3773) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3774) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3775) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3776) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3777) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3778) power).elim
  · exact term3779.excluded3779
  · exact ((by decide +kernel : ¬IsPrimePow 3780) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3781) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3782) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3783) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3784) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3785) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3786) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3787) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3788) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3789) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3790) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3791) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3792) power).elim
  · exact term3793.excluded3793
  · exact ((by decide +kernel : ¬IsPrimePow 3794) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3795) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3796) power).elim
  · exact term3797.excluded3797
  · exact ((by decide +kernel : ¬IsPrimePow 3798) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3799) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3800) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3801) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3802) power).elim
  · exact term3803.excluded3803
  · exact ((by decide +kernel : ¬IsPrimePow 3804) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3805) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3806) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3807) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3808) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3809) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3810) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3811) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3812) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3813) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3814) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3815) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3816) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3817) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3818) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3819) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3820) power).elim
  · exact term3821.excluded3821
  · exact ((by decide +kernel : ¬IsPrimePow 3822) power).elim
  · exact term3823.excluded3823
  · exact ((by decide +kernel : ¬IsPrimePow 3824) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3825) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3826) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3827) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3828) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3829) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3830) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3831) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3832) power).elim
  · exact term3833.excluded3833
  · exact ((by decide +kernel : ¬IsPrimePow 3834) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3835) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3836) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3837) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3838) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3839) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3840) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3841) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3842) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3843) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3844) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3845) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3846) power).elim
  · exact term3847.excluded3847
  · exact ((by decide +kernel : ¬IsPrimePow 3848) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3849) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 3850) power).elim

private def cachedStep := cutSmallCached point cap 3631 3850 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=3631) (last:=3850)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small3850 : PsiCarry := cutState% cachedStep, 220, small3630

private theorem checked : walk cachedStep 220 small3630 = small3850 := by
  decide +kernel

theorem smallCorrect3850 : SmallCorrect point cap small3850 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 220 smallCorrect3630
  rwa [checked] at exactState

#print axioms smallCorrect3850

end OppermannP2.MobiusChebyshev.Anchor30.Cut
