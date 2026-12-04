import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough1330

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term1331

private def stepPoint : ℕ := point/1331
private def beginState : IntegerCarry := ⟨cutAt point cap/1331+1,0⟩

private def state256 : IntegerCarry := ⟨260,-206⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1300⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1804⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1050,-1779⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1573,-2559⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3139,-6756⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨806719,49⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

theorem excluded1331 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1331 = state1792.value :=
  excluded_of_chunks (rounds:=1792) (by decide) through1792 (by decide)

end term1331

namespace term1361

private def stepPoint : ℕ := point/1361
private def beginState : IntegerCarry := ⟨cutAt point cap/1361+1,0⟩

private def state256 : IntegerCarry := ⟨260,-232⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨516,-1315⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨772,-1891⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1054,-1858⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1601,-2850⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3329,-6997⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1772 : IntegerCarry := ⟨788936,8⟩

private theorem step1772 : IntegerCarry.advance stepPoint Base18.values 236 state1536 = state1772 := by
  decide +kernel

private theorem through1772 : IntegerCarry.advance stepPoint Base18.values 1772 beginState = state1772 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 236 beginState).trans
    (by rw [through1536,step1772])

theorem excluded1361 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1361 = state1772.value :=
  excluded_of_chunks (rounds:=1772) (by decide) through1772 (by decide)

end term1361

namespace term1367

private def stepPoint : ℕ := point/1367
private def beginState : IntegerCarry := ⟨cutAt point cap/1367+1,0⟩

private def state256 : IntegerCarry := ⟨259,-264⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1342⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1918⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1053,-1881⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1604,-2900⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3357,-7000⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1769 : IntegerCarry := ⟨785474,-13⟩

private theorem step1769 : IntegerCarry.advance stepPoint Base18.values 233 state1536 = state1769 := by
  decide +kernel

private theorem through1769 : IntegerCarry.advance stepPoint Base18.values 1769 beginState = state1769 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 233 beginState).trans
    (by rw [through1536,step1769])

theorem excluded1367 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1367 = state1769.value :=
  excluded_of_chunks (rounds:=1769) (by decide) through1769 (by decide)

end term1367

namespace term1369

private def stepPoint : ℕ := point/1369
private def beginState : IntegerCarry := ⟨cutAt point cap/1369+1,0⟩

private def state256 : IntegerCarry := ⟨259,-262⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1329⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1906⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1053,-1888⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1604,-2909⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3367,-7011⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1768 : IntegerCarry := ⟨784326,-16⟩

private theorem step1768 : IntegerCarry.advance stepPoint Base18.values 232 state1536 = state1768 := by
  decide +kernel

private theorem through1768 : IntegerCarry.advance stepPoint Base18.values 1768 beginState = state1768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 232 beginState).trans
    (by rw [through1536,step1768])

theorem excluded1369 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1369 = state1768.value :=
  excluded_of_chunks (rounds:=1768) (by decide) through1768 (by decide)

end term1369

namespace term1373

private def stepPoint : ℕ := point/1373
private def beginState : IntegerCarry := ⟨cutAt point cap/1373+1,0⟩

private def state256 : IntegerCarry := ⟨259,-279⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1330⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1911⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1054,-1909⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1610,-2962⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3401,-6988⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1765 : IntegerCarry := ⟨782041,-24⟩

private theorem step1765 : IntegerCarry.advance stepPoint Base18.values 229 state1536 = state1765 := by
  decide +kernel

private theorem through1765 : IntegerCarry.advance stepPoint Base18.values 1765 beginState = state1765 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 229 beginState).trans
    (by rw [through1536,step1765])

theorem excluded1373 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1373 = state1765.value :=
  excluded_of_chunks (rounds:=1765) (by decide) through1765 (by decide)

end term1373

namespace term1381

private def stepPoint : ℕ := point/1381
private def beginState : IntegerCarry := ⟨cutAt point cap/1381+1,0⟩

private def state256 : IntegerCarry := ⟨259,-365⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1412⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1977⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1055,-1985⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1617,-3086⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3456,-6789⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1760 : IntegerCarry := ⟨777511,-93⟩

private theorem step1760 : IntegerCarry.advance stepPoint Base18.values 224 state1536 = state1760 := by
  decide +kernel

private theorem through1760 : IntegerCarry.advance stepPoint Base18.values 1760 beginState = state1760 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 224 beginState).trans
    (by rw [through1536,step1760])

theorem excluded1381 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1381 = state1760.value :=
  excluded_of_chunks (rounds:=1760) (by decide) through1760 (by decide)

end term1381

namespace term1399

private def stepPoint : ℕ := point/1399
private def beginState : IntegerCarry := ⟨cutAt point cap/1399+1,0⟩

private def state256 : IntegerCarry := ⟨259,-362⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1385⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1921⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1058,-1978⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1633,-3250⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3587,-6218⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1749 : IntegerCarry := ⟨767507,-82⟩

private theorem step1749 : IntegerCarry.advance stepPoint Base18.values 213 state1536 = state1749 := by
  decide +kernel

private theorem through1749 : IntegerCarry.advance stepPoint Base18.values 1749 beginState = state1749 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 213 beginState).trans
    (by rw [through1536,step1749])

theorem excluded1399 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1399 = state1749.value :=
  excluded_of_chunks (rounds:=1749) (by decide) through1749 (by decide)

end term1399

namespace term1409

private def stepPoint : ℕ := point/1409
private def beginState : IntegerCarry := ⟨cutAt point cap/1409+1,0⟩

private def state256 : IntegerCarry := ⟨259,-411⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1381⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1922⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1060,-2008⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1646,-3405⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3682,-6428⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1742 : IntegerCarry := ⟨762060,-93⟩

private theorem step1742 : IntegerCarry.advance stepPoint Base18.values 206 state1536 = state1742 := by
  decide +kernel

private theorem through1742 : IntegerCarry.advance stepPoint Base18.values 1742 beginState = state1742 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 206 beginState).trans
    (by rw [through1536,step1742])

theorem excluded1409 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1409 = state1742.value :=
  excluded_of_chunks (rounds:=1742) (by decide) through1742 (by decide)

end term1409

namespace term1423

private def stepPoint : ℕ := point/1423
private def beginState : IntegerCarry := ⟨cutAt point cap/1423+1,0⟩

private def state256 : IntegerCarry := ⟨259,-454⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1352⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1878⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1062,-2022⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1659,-3514⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3792,-7205⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1734 : IntegerCarry := ⟨754563,-87⟩

private theorem step1734 : IntegerCarry.advance stepPoint Base18.values 198 state1536 = state1734 := by
  decide +kernel

private theorem through1734 : IntegerCarry.advance stepPoint Base18.values 1734 beginState = state1734 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 198 beginState).trans
    (by rw [through1536,step1734])

theorem excluded1423 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1423 = state1734.value :=
  excluded_of_chunks (rounds:=1734) (by decide) through1734 (by decide)

end term1423

namespace term1427

private def stepPoint : ℕ := point/1427
private def beginState : IntegerCarry := ⟨cutAt point cap/1427+1,0⟩

private def state256 : IntegerCarry := ⟨259,-473⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1344⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1872⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1063,-2038⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1665,-3563⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3840,-7579⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1731 : IntegerCarry := ⟨752447,-93⟩

private theorem step1731 : IntegerCarry.advance stepPoint Base18.values 195 state1536 = state1731 := by
  decide +kernel

private theorem through1731 : IntegerCarry.advance stepPoint Base18.values 1731 beginState = state1731 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 195 beginState).trans
    (by rw [through1536,step1731])

theorem excluded1427 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1427 = state1731.value :=
  excluded_of_chunks (rounds:=1731) (by decide) through1731 (by decide)

end term1427

namespace term1429

private def stepPoint : ℕ := point/1429
private def beginState : IntegerCarry := ⟨cutAt point cap/1429+1,0⟩

private def state256 : IntegerCarry := ⟨259,-490⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1365⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1895⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1063,-2070⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1667,-3613⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3854,-7715⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1730 : IntegerCarry := ⟨751394,-120⟩

private theorem step1730 : IntegerCarry.advance stepPoint Base18.values 194 state1536 = state1730 := by
  decide +kernel

private theorem through1730 : IntegerCarry.advance stepPoint Base18.values 1730 beginState = state1730 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 194 beginState).trans
    (by rw [through1536,step1730])

theorem excluded1429 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1429 = state1730.value :=
  excluded_of_chunks (rounds:=1730) (by decide) through1730 (by decide)

end term1429

namespace term1433

private def stepPoint : ℕ := point/1433
private def beginState : IntegerCarry := ⟨cutAt point cap/1433+1,0⟩

private def state256 : IntegerCarry := ⟨259,-529⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1384⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1897⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1063,-2083⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1669,-3667⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3883,-7929⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1728 : IntegerCarry := ⟨749297,-137⟩

private theorem step1728 : IntegerCarry.advance stepPoint Base18.values 192 state1536 = state1728 := by
  decide +kernel

private theorem through1728 : IntegerCarry.advance stepPoint Base18.values 1728 beginState = state1728 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 192 beginState).trans
    (by rw [through1536,step1728])

theorem excluded1433 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1433 = state1728.value :=
  excluded_of_chunks (rounds:=1728) (by decide) through1728 (by decide)

end term1433

namespace term1439

private def stepPoint : ℕ := point/1439
private def beginState : IntegerCarry := ⟨cutAt point cap/1439+1,0⟩

private def state256 : IntegerCarry := ⟨259,-517⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1333⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1855⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1065,-2077⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1677,-3720⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3949,-8217⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1724 : IntegerCarry := ⟨746173,-108⟩

private theorem step1724 : IntegerCarry.advance stepPoint Base18.values 188 state1536 = state1724 := by
  decide +kernel

private theorem through1724 : IntegerCarry.advance stepPoint Base18.values 1724 beginState = state1724 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 188 beginState).trans
    (by rw [through1536,step1724])

theorem excluded1439 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1439 = state1724.value :=
  excluded_of_chunks (rounds:=1724) (by decide) through1724 (by decide)

end term1439

namespace term1447

private def stepPoint : ℕ := point/1447
private def beginState : IntegerCarry := ⟨cutAt point cap/1447+1,0⟩

private def state256 : IntegerCarry := ⟨259,-377⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1177⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1695⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1067,-1978⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1687,-3720⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4033,-8385⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1719 : IntegerCarry := ⟨742047,37⟩

private theorem step1719 : IntegerCarry.advance stepPoint Base18.values 183 state1536 = state1719 := by
  decide +kernel

private theorem through1719 : IntegerCarry.advance stepPoint Base18.values 1719 beginState = state1719 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 183 beginState).trans
    (by rw [through1536,step1719])

theorem excluded1447 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1447 = state1719.value :=
  excluded_of_chunks (rounds:=1719) (by decide) through1719 (by decide)

end term1447

namespace term1451

private def stepPoint : ℕ := point/1451
private def beginState : IntegerCarry := ⟨cutAt point cap/1451+1,0⟩

private def state256 : IntegerCarry := ⟨259,-385⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1133⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1655⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1067,-1964⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1690,-3732⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4066,-8539⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1717 : IntegerCarry := ⟨740002,58⟩

private theorem step1717 : IntegerCarry.advance stepPoint Base18.values 181 state1536 = state1717 := by
  decide +kernel

private theorem through1717 : IntegerCarry.advance stepPoint Base18.values 1717 beginState = state1717 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 181 beginState).trans
    (by rw [through1536,step1717])

theorem excluded1451 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1451 = state1717.value :=
  excluded_of_chunks (rounds:=1717) (by decide) through1717 (by decide)

end term1451

namespace term1453

private def stepPoint : ℕ := point/1453
private def beginState : IntegerCarry := ⟨cutAt point cap/1453+1,0⟩

private def state256 : IntegerCarry := ⟨259,-379⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1127⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1651⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1067,-1978⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1692,-3752⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4083,-8620⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1716 : IntegerCarry := ⟨738983,55⟩

private theorem step1716 : IntegerCarry.advance stepPoint Base18.values 180 state1536 = state1716 := by
  decide +kernel

private theorem through1716 : IntegerCarry.advance stepPoint Base18.values 1716 beginState = state1716 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 180 beginState).trans
    (by rw [through1536,step1716])

theorem excluded1453 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1453 = state1716.value :=
  excluded_of_chunks (rounds:=1716) (by decide) through1716 (by decide)

end term1453

namespace term1459

private def stepPoint : ℕ := point/1459
private def beginState : IntegerCarry := ⟨cutAt point cap/1459+1,0⟩

private def state256 : IntegerCarry := ⟨259,-392⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨515,-1075⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨771,-1608⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1069,-2007⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1700,-3798⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨4158,-8823⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1712 : IntegerCarry := ⟨735944,73⟩

private theorem step1712 : IntegerCarry.advance stepPoint Base18.values 176 state1536 = state1712 := by
  decide +kernel

private theorem through1712 : IntegerCarry.advance stepPoint Base18.values 1712 beginState = state1712 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 176 beginState).trans
    (by rw [through1536,step1712])

theorem excluded1459 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 1459 = state1712.value :=
  excluded_of_chunks (rounds:=1712) (by decide) through1712 (by decide)

end term1459

private def cacheWords : ℕ → ℤ
  | 1331 => 49
  | 1361 => 8
  | 1367 => -13
  | 1369 => -16
  | 1373 => -24
  | 1381 => -93
  | 1399 => -82
  | 1409 => -93
  | 1423 => -87
  | 1427 => -93
  | 1429 => -120
  | 1433 => -137
  | 1439 => -108
  | 1447 => 37
  | 1451 => 58
  | 1453 => 55
  | 1459 => 73
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 1331≤k) (hi : k≤1470) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term1331.excluded1331
  · exact ((by decide +kernel : ¬IsPrimePow 1332) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1333) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1334) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1335) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1336) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1337) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1338) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1339) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1340) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1341) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1342) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1343) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1344) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1345) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1346) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1347) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1348) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1349) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1350) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1351) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1352) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1353) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1354) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1355) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1356) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1357) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1358) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1359) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1360) power).elim
  · exact term1361.excluded1361
  · exact ((by decide +kernel : ¬IsPrimePow 1362) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1363) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1364) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1365) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1366) power).elim
  · exact term1367.excluded1367
  · exact ((by decide +kernel : ¬IsPrimePow 1368) power).elim
  · exact term1369.excluded1369
  · exact ((by decide +kernel : ¬IsPrimePow 1370) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1371) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1372) power).elim
  · exact term1373.excluded1373
  · exact ((by decide +kernel : ¬IsPrimePow 1374) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1375) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1376) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1377) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1378) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1379) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1380) power).elim
  · exact term1381.excluded1381
  · exact ((by decide +kernel : ¬IsPrimePow 1382) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1383) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1384) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1385) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1386) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1387) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1388) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1389) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1390) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1391) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1392) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1393) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1394) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1395) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1396) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1397) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1398) power).elim
  · exact term1399.excluded1399
  · exact ((by decide +kernel : ¬IsPrimePow 1400) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1401) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1402) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1403) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1404) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1405) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1406) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1407) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1408) power).elim
  · exact term1409.excluded1409
  · exact ((by decide +kernel : ¬IsPrimePow 1410) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1411) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1412) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1413) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1414) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1415) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1416) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1417) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1418) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1419) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1420) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1421) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1422) power).elim
  · exact term1423.excluded1423
  · exact ((by decide +kernel : ¬IsPrimePow 1424) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1425) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1426) power).elim
  · exact term1427.excluded1427
  · exact ((by decide +kernel : ¬IsPrimePow 1428) power).elim
  · exact term1429.excluded1429
  · exact ((by decide +kernel : ¬IsPrimePow 1430) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1431) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1432) power).elim
  · exact term1433.excluded1433
  · exact ((by decide +kernel : ¬IsPrimePow 1434) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1435) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1436) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1437) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1438) power).elim
  · exact term1439.excluded1439
  · exact ((by decide +kernel : ¬IsPrimePow 1440) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1441) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1442) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1443) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1444) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1445) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1446) power).elim
  · exact term1447.excluded1447
  · exact ((by decide +kernel : ¬IsPrimePow 1448) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1449) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1450) power).elim
  · exact term1451.excluded1451
  · exact ((by decide +kernel : ¬IsPrimePow 1452) power).elim
  · exact term1453.excluded1453
  · exact ((by decide +kernel : ¬IsPrimePow 1454) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1455) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1456) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1457) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1458) power).elim
  · exact term1459.excluded1459
  · exact ((by decide +kernel : ¬IsPrimePow 1460) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1461) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1462) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1463) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1464) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1465) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1466) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1467) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1468) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1469) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 1470) power).elim

private def cachedStep := cutSmallCached point cap 1331 1470 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=1331) (last:=1470)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small1470 : PsiCarry := cutState% cachedStep, 140, small1330

private theorem checked : walk cachedStep 140 small1330 = small1470 := by
  decide +kernel

theorem smallCorrect1470 : SmallCorrect point cap small1470 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 140 smallCorrect1330
  rwa [checked] at exactState

#print axioms smallCorrect1470

end OppermannP2.MobiusChebyshev.Anchor30.Cut
