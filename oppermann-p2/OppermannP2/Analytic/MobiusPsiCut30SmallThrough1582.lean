import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough1470

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1471

private def stepPoint : ℕ := point/1471
private def beginState : IntegerCarry := ⟨cutAt point cap/1471+1,0⟩

private def state256 : IntegerCarry := ⟨259,-426⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1024⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1569⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1071,-2087⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1714,-3785⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4294,-9235⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1705 : IntegerCarry := ⟨729941,93⟩

private theorem step1705 : IntegerCarry.advance stepPoint Base18.values 169 state1536 = state1705 := by
  decide +kernel

private theorem through1705 : IntegerCarry.advance stepPoint Base18.values 1705 beginState = state1705 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 169 beginState).trans
    (by rw [through1536,step1705])

theorem excluded1471 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1471 = state1705.value :=
  excluded_of_chunks (rounds:=1705) (by decide) through1705 (by decide)

end term1471

namespace term1481

private def stepPoint : ℕ := point/1481
private def beginState : IntegerCarry := ⟨cutAt point cap/1481+1,0⟩

private def state256 : IntegerCarry := ⟨259,-453⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-962⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1530⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1073,-2155⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1727,-3750⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4421,-9260⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1699 : IntegerCarry := ⟨725012,109⟩

private theorem step1699 : IntegerCarry.advance stepPoint Base18.values 163 state1536 = state1699 := by
  decide +kernel

private theorem through1699 : IntegerCarry.advance stepPoint Base18.values 1699 beginState = state1699 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 163 beginState).trans
    (by rw [through1536,step1699])

theorem excluded1481 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1481 = state1699.value :=
  excluded_of_chunks (rounds:=1699) (by decide) through1699 (by decide)

end term1481

namespace term1483

private def stepPoint : ℕ := point/1483
private def beginState : IntegerCarry := ⟨cutAt point cap/1483+1,0⟩

private def state256 : IntegerCarry := ⟨259,-455⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-962⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1535⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1073,-2169⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1729,-3737⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4442,-9247⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1698 : IntegerCarry := ⟨724034,109⟩

private theorem step1698 : IntegerCarry.advance stepPoint Base18.values 162 state1536 = state1698 := by
  decide +kernel

private theorem through1698 : IntegerCarry.advance stepPoint Base18.values 1698 beginState = state1698 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 162 beginState).trans
    (by rw [through1536,step1698])

theorem excluded1483 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1483 = state1698.value :=
  excluded_of_chunks (rounds:=1698) (by decide) through1698 (by decide)

end term1483

namespace term1487

private def stepPoint : ℕ := point/1487
private def beginState : IntegerCarry := ⟨cutAt point cap/1487+1,0⟩

private def state256 : IntegerCarry := ⟨259,-519⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-977⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1554⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1073,-2242⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1732,-3768⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4486,-9211⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1696 : IntegerCarry := ⟨722086,63⟩

private theorem step1696 : IntegerCarry.advance stepPoint Base18.values 160 state1536 = state1696 := by
  decide +kernel

private theorem through1696 : IntegerCarry.advance stepPoint Base18.values 1696 beginState = state1696 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 160 beginState).trans
    (by rw [through1536,step1696])

theorem excluded1487 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1487 = state1696.value :=
  excluded_of_chunks (rounds:=1696) (by decide) through1696 (by decide)

end term1487

namespace term1489

private def stepPoint : ℕ := point/1489
private def beginState : IntegerCarry := ⟨cutAt point cap/1489+1,0⟩

private def state256 : IntegerCarry := ⟨259,-530⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-992⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1569⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1074,-2279⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1734,-3773⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4507,-9217⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1695 : IntegerCarry := ⟨721117,47⟩

private theorem step1695 : IntegerCarry.advance stepPoint Base18.values 159 state1536 = state1695 := by
  decide +kernel

private theorem through1695 : IntegerCarry.advance stepPoint Base18.values 1695 beginState = state1695 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 159 beginState).trans
    (by rw [through1536,step1695])

theorem excluded1489 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1489 = state1695.value :=
  excluded_of_chunks (rounds:=1695) (by decide) through1695 (by decide)

end term1489

namespace term1493

private def stepPoint : ℕ := point/1493
private def beginState : IntegerCarry := ⟨cutAt point cap/1493+1,0⟩

private def state256 : IntegerCarry := ⟨259,-561⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-991⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1572⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1074,-2317⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1738,-3766⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4552,-9230⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1693 : IntegerCarry := ⟨719185,37⟩

private theorem step1693 : IntegerCarry.advance stepPoint Base18.values 157 state1536 = state1693 := by
  decide +kernel

private theorem through1693 : IntegerCarry.advance stepPoint Base18.values 1693 beginState = state1693 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 157 beginState).trans
    (by rw [through1536,step1693])

theorem excluded1493 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1493 = state1693.value :=
  excluded_of_chunks (rounds:=1693) (by decide) through1693 (by decide)

end term1493

namespace term1499

private def stepPoint : ℕ := point/1499
private def beginState : IntegerCarry := ⟨cutAt point cap/1499+1,0⟩

private def state256 : IntegerCarry := ⟨259,-523⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-914⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1498⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1076,-2332⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1748,-3731⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4652,-9335⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1689 : IntegerCarry := ⟨716306,75⟩

private theorem step1689 : IntegerCarry.advance stepPoint Base18.values 153 state1536 = state1689 := by
  decide +kernel

private theorem through1689 : IntegerCarry.advance stepPoint Base18.values 1689 beginState = state1689 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 153 beginState).trans
    (by rw [through1536,step1689])

theorem excluded1499 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1499 = state1689.value :=
  excluded_of_chunks (rounds:=1689) (by decide) through1689 (by decide)

end term1499

namespace term1511

private def stepPoint : ℕ := point/1511
private def beginState : IntegerCarry := ⟨cutAt point cap/1511+1,0⟩

private def state256 : IntegerCarry := ⟨259,-553⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-874⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1461⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1079,-2426⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1764,-3696⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4835,-9271⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1682 : IntegerCarry := ⟨710617,86⟩

private theorem step1682 : IntegerCarry.advance stepPoint Base18.values 146 state1536 = state1682 := by
  decide +kernel

private theorem through1682 : IntegerCarry.advance stepPoint Base18.values 1682 beginState = state1682 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 146 beginState).trans
    (by rw [through1536,step1682])

theorem excluded1511 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1511 = state1682.value :=
  excluded_of_chunks (rounds:=1682) (by decide) through1682 (by decide)

end term1511

namespace term1523

private def stepPoint : ℕ := point/1523
private def beginState : IntegerCarry := ⟨cutAt point cap/1523+1,0⟩

private def state256 : IntegerCarry := ⟨259,-633⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-912⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1518⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1080,-2549⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1776,-3715⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5001,-9474⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1676 : IntegerCarry := ⟨705018,23⟩

private theorem step1676 : IntegerCarry.advance stepPoint Base18.values 140 state1536 = state1676 := by
  decide +kernel

private theorem through1676 : IntegerCarry.advance stepPoint Base18.values 1676 beginState = state1676 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 140 beginState).trans
    (by rw [through1536,step1676])

theorem excluded1523 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1523 = state1676.value :=
  excluded_of_chunks (rounds:=1676) (by decide) through1676 (by decide)

end term1523

namespace term1531

private def stepPoint : ℕ := point/1531
private def beginState : IntegerCarry := ⟨cutAt point cap/1531+1,0⟩

private def state256 : IntegerCarry := ⟨259,-642⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-883⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1502⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1083,-2597⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1790,-3680⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5157,-9936⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1671 : IntegerCarry := ⟨701334,17⟩

private theorem step1671 : IntegerCarry.advance stepPoint Base18.values 135 state1536 = state1671 := by
  decide +kernel

private theorem through1671 : IntegerCarry.advance stepPoint Base18.values 1671 beginState = state1671 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 135 beginState).trans
    (by rw [through1536,step1671])

theorem excluded1531 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1531 = state1671.value :=
  excluded_of_chunks (rounds:=1671) (by decide) through1671 (by decide)

end term1531

namespace term1543

private def stepPoint : ℕ := point/1543
private def beginState : IntegerCarry := ⟨cutAt point cap/1543+1,0⟩

private def state256 : IntegerCarry := ⟨259,-662⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-871⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1509⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1084,-2635⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1803,-3724⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5353,-10347⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1665 : IntegerCarry := ⟨695880,2⟩

private theorem step1665 : IntegerCarry.advance stepPoint Base18.values 129 state1536 = state1665 := by
  decide +kernel

private theorem through1665 : IntegerCarry.advance stepPoint Base18.values 1665 beginState = state1665 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 129 beginState).trans
    (by rw [through1536,step1665])

theorem excluded1543 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1543 = state1665.value :=
  excluded_of_chunks (rounds:=1665) (by decide) through1665 (by decide)

end term1543

namespace term1549

private def stepPoint : ℕ := point/1549
private def beginState : IntegerCarry := ⟨cutAt point cap/1549+1,0⟩

private def state256 : IntegerCarry := ⟨259,-684⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-894⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1541⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1085,-2671⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1810,-3777⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5459,-10555⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1662 : IntegerCarry := ⟨693184,-29⟩

private theorem step1662 : IntegerCarry.advance stepPoint Base18.values 126 state1536 = state1662 := by
  decide +kernel

private theorem through1662 : IntegerCarry.advance stepPoint Base18.values 1662 beginState = state1662 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 126 beginState).trans
    (by rw [through1536,step1662])

theorem excluded1549 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1549 = state1662.value :=
  excluded_of_chunks (rounds:=1662) (by decide) through1662 (by decide)

end term1549

namespace term1553

private def stepPoint : ℕ := point/1553
private def beginState : IntegerCarry := ⟨cutAt point cap/1553+1,0⟩

private def state256 : IntegerCarry := ⟨259,-678⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-886⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1534⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1086,-2664⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1815,-3773⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5532,-10608⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1660 : IntegerCarry := ⟨691399,-26⟩

private theorem step1660 : IntegerCarry.advance stepPoint Base18.values 124 state1536 = state1660 := by
  decide +kernel

private theorem through1660 : IntegerCarry.advance stepPoint Base18.values 1660 beginState = state1660 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 124 beginState).trans
    (by rw [through1536,step1660])

theorem excluded1553 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1553 = state1660.value :=
  excluded_of_chunks (rounds:=1660) (by decide) through1660 (by decide)

end term1553

namespace term1559

private def stepPoint : ℕ := point/1559
private def beginState : IntegerCarry := ⟨cutAt point cap/1559+1,0⟩

private def state256 : IntegerCarry := ⟨259,-629⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-846⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1495⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1089,-2622⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1827,-3771⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5693,-10848⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1656 : IntegerCarry := ⟨688738,11⟩

private theorem step1656 : IntegerCarry.advance stepPoint Base18.values 120 state1536 = state1656 := by
  decide +kernel

private theorem through1656 : IntegerCarry.advance stepPoint Base18.values 1656 beginState = state1656 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 120 beginState).trans
    (by rw [through1536,step1656])

theorem excluded1559 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1559 = state1656.value :=
  excluded_of_chunks (rounds:=1656) (by decide) through1656 (by decide)

end term1559

namespace term1567

private def stepPoint : ℕ := point/1567
private def beginState : IntegerCarry := ⟨cutAt point cap/1567+1,0⟩

private def state256 : IntegerCarry := ⟨259,-614⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-824⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1466⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1090,-2606⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1838,-3792⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5857,-11513⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1652 : IntegerCarry := ⟨685222,22⟩

private theorem step1652 : IntegerCarry.advance stepPoint Base18.values 116 state1536 = state1652 := by
  decide +kernel

private theorem through1652 : IntegerCarry.advance stepPoint Base18.values 1652 beginState = state1652 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 116 beginState).trans
    (by rw [through1536,step1652])

theorem excluded1567 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1567 = state1652.value :=
  excluded_of_chunks (rounds:=1652) (by decide) through1652 (by decide)

end term1567

namespace term1571

private def stepPoint : ℕ := point/1571
private def beginState : IntegerCarry := ⟨cutAt point cap/1571+1,0⟩

private def state256 : IntegerCarry := ⟨259,-609⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-829⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1478⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1091,-2628⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1843,-3807⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨5944,-12011⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1650 : IntegerCarry := ⟨683477,5⟩

private theorem step1650 : IntegerCarry.advance stepPoint Base18.values 114 state1536 = state1650 := by
  decide +kernel

private theorem through1650 : IntegerCarry.advance stepPoint Base18.values 1650 beginState = state1650 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 114 beginState).trans
    (by rw [through1536,step1650])

theorem excluded1571 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1571 = state1650.value :=
  excluded_of_chunks (rounds:=1650) (by decide) through1650 (by decide)

end term1571

namespace term1579

private def stepPoint : ℕ := point/1579
private def beginState : IntegerCarry := ⟨cutAt point cap/1579+1,0⟩

private def state256 : IntegerCarry := ⟨259,-612⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-837⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1483⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1092,-2644⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1853,-3825⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨6127,-12967⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1646 : IntegerCarry := ⟨680014,0⟩

private theorem step1646 : IntegerCarry.advance stepPoint Base18.values 110 state1536 = state1646 := by
  decide +kernel

private theorem through1646 : IntegerCarry.advance stepPoint Base18.values 1646 beginState = state1646 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 110 beginState).trans
    (by rw [through1536,step1646])

theorem excluded1579 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1579 = state1646.value :=
  excluded_of_chunks (rounds:=1646) (by decide) through1646 (by decide)

end term1579

private def cacheWords : ℕ → ℤ
  | 1471 => 93
  | 1481 => 109
  | 1483 => 109
  | 1487 => 63
  | 1489 => 47
  | 1493 => 37
  | 1499 => 75
  | 1511 => 86
  | 1523 => 23
  | 1531 => 17
  | 1543 => 2
  | 1549 => -29
  | 1553 => -26
  | 1559 => 11
  | 1567 => 22
  | 1571 => 5
  | 1579 => 0
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1471≤k) (hi : k≤1582) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1471.excluded1471
  · exact ((by decide +kernel : ¬IsPrimePow 1472) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1473) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1474) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1475) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1476) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1477) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1478) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1479) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1480) power).elim
  · exact term1481.excluded1481
  · exact ((by decide +kernel : ¬IsPrimePow 1482) power).elim
  · exact term1483.excluded1483
  · exact ((by decide +kernel : ¬IsPrimePow 1484) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1485) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1486) power).elim
  · exact term1487.excluded1487
  · exact ((by decide +kernel : ¬IsPrimePow 1488) power).elim
  · exact term1489.excluded1489
  · exact ((by decide +kernel : ¬IsPrimePow 1490) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1491) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1492) power).elim
  · exact term1493.excluded1493
  · exact ((by decide +kernel : ¬IsPrimePow 1494) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1495) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1496) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1497) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1498) power).elim
  · exact term1499.excluded1499
  · exact ((by decide +kernel : ¬IsPrimePow 1500) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1501) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1502) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1503) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1504) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1505) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1506) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1507) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1508) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1509) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1510) power).elim
  · exact term1511.excluded1511
  · exact ((by decide +kernel : ¬IsPrimePow 1512) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1513) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1514) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1515) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1516) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1517) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1518) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1519) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1520) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1521) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1522) power).elim
  · exact term1523.excluded1523
  · exact ((by decide +kernel : ¬IsPrimePow 1524) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1525) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1526) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1527) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1528) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1529) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1530) power).elim
  · exact term1531.excluded1531
  · exact ((by decide +kernel : ¬IsPrimePow 1532) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1533) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1534) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1535) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1536) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1537) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1538) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1539) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1540) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1541) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1542) power).elim
  · exact term1543.excluded1543
  · exact ((by decide +kernel : ¬IsPrimePow 1544) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1545) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1546) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1547) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1548) power).elim
  · exact term1549.excluded1549
  · exact ((by decide +kernel : ¬IsPrimePow 1550) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1551) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1552) power).elim
  · exact term1553.excluded1553
  · exact ((by decide +kernel : ¬IsPrimePow 1554) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1555) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1556) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1557) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1558) power).elim
  · exact term1559.excluded1559
  · exact ((by decide +kernel : ¬IsPrimePow 1560) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1561) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1562) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1563) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1564) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1565) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1566) power).elim
  · exact term1567.excluded1567
  · exact ((by decide +kernel : ¬IsPrimePow 1568) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1569) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1570) power).elim
  · exact term1571.excluded1571
  · exact ((by decide +kernel : ¬IsPrimePow 1572) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1573) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1574) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1575) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1576) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1577) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1578) power).elim
  · exact term1579.excluded1579
  · exact ((by decide +kernel : ¬IsPrimePow 1580) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1581) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1582) power).elim

private def cachedStep := cutSmallCached point cap 1471 1582 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1471) (last:=1582)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1582 : PsiCarry := cutState% cachedStep, 112, small1470

private theorem checked : walk cachedStep 112 small1470 = small1582 := by
  decide +kernel

theorem smallCorrect1582 : SmallCorrect point cap small1582 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 112 smallCorrect1470
  rwa [checked] at exactState

#print axioms smallCorrect1582

end OppermannP2.MobiusChebyshev.Anchor30.Cut
