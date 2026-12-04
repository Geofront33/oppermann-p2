import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough2

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term3

private def stepPoint : ℕ := point/3
private def beginState : IntegerCarry := ⟨cutAt point cap/3+1,0⟩

private def state256 : IntegerCarry := ⟨1622,-12048⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨1878,-12893⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨2134,4295⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨2390,-5836⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2646,-22490⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2902,-19525⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3158,2279⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨3414,2847⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2304 : IntegerCarry := ⟨3670,-7035⟩

private theorem step2304 : IntegerCarry.advance stepPoint Base18.values 256 state2048 = state2304 := by
  decide +kernel

private theorem through2304 : IntegerCarry.advance stepPoint Base18.values 2304 beginState = state2304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 256 beginState).trans
    (by rw [through2048,step2304])

private def state2560 : IntegerCarry := ⟨3926,-24566⟩

private theorem step2560 : IntegerCarry.advance stepPoint Base18.values 256 state2304 = state2560 := by
  decide +kernel

private theorem through2560 : IntegerCarry.advance stepPoint Base18.values 2560 beginState = state2560 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2304 256 beginState).trans
    (by rw [through2304,step2560])

private def state2816 : IntegerCarry := ⟨4182,-17302⟩

private theorem step2816 : IntegerCarry.advance stepPoint Base18.values 256 state2560 = state2816 := by
  decide +kernel

private theorem through2816 : IntegerCarry.advance stepPoint Base18.values 2816 beginState = state2816 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2560 256 beginState).trans
    (by rw [through2560,step2816])

private def state3072 : IntegerCarry := ⟨4438,-21347⟩

private theorem step3072 : IntegerCarry.advance stepPoint Base18.values 256 state2816 = state3072 := by
  decide +kernel

private theorem through3072 : IntegerCarry.advance stepPoint Base18.values 3072 beginState = state3072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2816 256 beginState).trans
    (by rw [through2816,step3072])

private def state3328 : IntegerCarry := ⟨4694,-19636⟩

private theorem step3328 : IntegerCarry.advance stepPoint Base18.values 256 state3072 = state3328 := by
  decide +kernel

private theorem through3328 : IntegerCarry.advance stepPoint Base18.values 3328 beginState = state3328 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3072 256 beginState).trans
    (by rw [through3072,step3328])

private def state3584 : IntegerCarry := ⟨4950,-11847⟩

private theorem step3584 : IntegerCarry.advance stepPoint Base18.values 256 state3328 = state3584 := by
  decide +kernel

private theorem through3584 : IntegerCarry.advance stepPoint Base18.values 3584 beginState = state3584 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3328 256 beginState).trans
    (by rw [through3328,step3584])

private def state3840 : IntegerCarry := ⟨5206,1883⟩

private theorem step3840 : IntegerCarry.advance stepPoint Base18.values 256 state3584 = state3840 := by
  decide +kernel

private theorem through3840 : IntegerCarry.advance stepPoint Base18.values 3840 beginState = state3840 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3584 256 beginState).trans
    (by rw [through3584,step3840])

private def state4096 : IntegerCarry := ⟨5462,8652⟩

private theorem step4096 : IntegerCarry.advance stepPoint Base18.values 256 state3840 = state4096 := by
  decide +kernel

private theorem through4096 : IntegerCarry.advance stepPoint Base18.values 4096 beginState = state4096 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3840 256 beginState).trans
    (by rw [through3840,step4096])

private def state4352 : IntegerCarry := ⟨5718,520⟩

private theorem step4352 : IntegerCarry.advance stepPoint Base18.values 256 state4096 = state4352 := by
  decide +kernel

private theorem through4352 : IntegerCarry.advance stepPoint Base18.values 4352 beginState = state4352 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4096 256 beginState).trans
    (by rw [through4096,step4352])

private def state4608 : IntegerCarry := ⟨5974,-17103⟩

private theorem step4608 : IntegerCarry.advance stepPoint Base18.values 256 state4352 = state4608 := by
  decide +kernel

private theorem through4608 : IntegerCarry.advance stepPoint Base18.values 4608 beginState = state4608 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4352 256 beginState).trans
    (by rw [through4352,step4608])

private def state4864 : IntegerCarry := ⟨6230,-36388⟩

private theorem step4864 : IntegerCarry.advance stepPoint Base18.values 256 state4608 = state4864 := by
  decide +kernel

private theorem through4864 : IntegerCarry.advance stepPoint Base18.values 4864 beginState = state4864 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4608 256 beginState).trans
    (by rw [through4608,step4864])

private def state5120 : IntegerCarry := ⟨6486,-40308⟩

private theorem step5120 : IntegerCarry.advance stepPoint Base18.values 256 state4864 = state5120 := by
  decide +kernel

private theorem through5120 : IntegerCarry.advance stepPoint Base18.values 5120 beginState = state5120 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4864 256 beginState).trans
    (by rw [through4864,step5120])

private def state5376 : IntegerCarry := ⟨6742,-36396⟩

private theorem step5376 : IntegerCarry.advance stepPoint Base18.values 256 state5120 = state5376 := by
  decide +kernel

private theorem through5376 : IntegerCarry.advance stepPoint Base18.values 5376 beginState = state5376 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5120 256 beginState).trans
    (by rw [through5120,step5376])

private def state5632 : IntegerCarry := ⟨6998,-32036⟩

private theorem step5632 : IntegerCarry.advance stepPoint Base18.values 256 state5376 = state5632 := by
  decide +kernel

private theorem through5632 : IntegerCarry.advance stepPoint Base18.values 5632 beginState = state5632 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5376 256 beginState).trans
    (by rw [through5376,step5632])

private def state5888 : IntegerCarry := ⟨7254,-25453⟩

private theorem step5888 : IntegerCarry.advance stepPoint Base18.values 256 state5632 = state5888 := by
  decide +kernel

private theorem through5888 : IntegerCarry.advance stepPoint Base18.values 5888 beginState = state5888 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5632 256 beginState).trans
    (by rw [through5632,step5888])

private def state6144 : IntegerCarry := ⟨7510,-6691⟩

private theorem step6144 : IntegerCarry.advance stepPoint Base18.values 256 state5888 = state6144 := by
  decide +kernel

private theorem through6144 : IntegerCarry.advance stepPoint Base18.values 6144 beginState = state6144 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5888 256 beginState).trans
    (by rw [through5888,step6144])

private def state6400 : IntegerCarry := ⟨7766,4848⟩

private theorem step6400 : IntegerCarry.advance stepPoint Base18.values 256 state6144 = state6400 := by
  decide +kernel

private theorem through6400 : IntegerCarry.advance stepPoint Base18.values 6400 beginState = state6400 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6144 256 beginState).trans
    (by rw [through6144,step6400])

private def state6656 : IntegerCarry := ⟨8022,5915⟩

private theorem step6656 : IntegerCarry.advance stepPoint Base18.values 256 state6400 = state6656 := by
  decide +kernel

private theorem through6656 : IntegerCarry.advance stepPoint Base18.values 6656 beginState = state6656 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6400 256 beginState).trans
    (by rw [through6400,step6656])

private def state6912 : IntegerCarry := ⟨8278,718⟩

private theorem step6912 : IntegerCarry.advance stepPoint Base18.values 256 state6656 = state6912 := by
  decide +kernel

private theorem through6912 : IntegerCarry.advance stepPoint Base18.values 6912 beginState = state6912 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6656 256 beginState).trans
    (by rw [through6656,step6912])

private def state7168 : IntegerCarry := ⟨8534,-14829⟩

private theorem step7168 : IntegerCarry.advance stepPoint Base18.values 256 state6912 = state7168 := by
  decide +kernel

private theorem through7168 : IntegerCarry.advance stepPoint Base18.values 7168 beginState = state7168 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6912 256 beginState).trans
    (by rw [through6912,step7168])

private def state7424 : IntegerCarry := ⟨8790,-17564⟩

private theorem step7424 : IntegerCarry.advance stepPoint Base18.values 256 state7168 = state7424 := by
  decide +kernel

private theorem through7424 : IntegerCarry.advance stepPoint Base18.values 7424 beginState = state7424 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7168 256 beginState).trans
    (by rw [through7168,step7424])

private def state7680 : IntegerCarry := ⟨9046,-19850⟩

private theorem step7680 : IntegerCarry.advance stepPoint Base18.values 256 state7424 = state7680 := by
  decide +kernel

private theorem through7680 : IntegerCarry.advance stepPoint Base18.values 7680 beginState = state7680 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7424 256 beginState).trans
    (by rw [through7424,step7680])

private def state7936 : IntegerCarry := ⟨9302,-23895⟩

private theorem step7936 : IntegerCarry.advance stepPoint Base18.values 256 state7680 = state7936 := by
  decide +kernel

private theorem through7936 : IntegerCarry.advance stepPoint Base18.values 7936 beginState = state7936 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7680 256 beginState).trans
    (by rw [through7680,step7936])

private def state8192 : IntegerCarry := ⟨9558,-32100⟩

private theorem step8192 : IntegerCarry.advance stepPoint Base18.values 256 state7936 = state8192 := by
  decide +kernel

private theorem through8192 : IntegerCarry.advance stepPoint Base18.values 8192 beginState = state8192 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7936 256 beginState).trans
    (by rw [through7936,step8192])

private def state8448 : IntegerCarry := ⟨9814,-35307⟩

private theorem step8448 : IntegerCarry.advance stepPoint Base18.values 256 state8192 = state8448 := by
  decide +kernel

private theorem through8448 : IntegerCarry.advance stepPoint Base18.values 8448 beginState = state8448 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8192 256 beginState).trans
    (by rw [through8192,step8448])

private def state8704 : IntegerCarry := ⟨10070,-37939⟩

private theorem step8704 : IntegerCarry.advance stepPoint Base18.values 256 state8448 = state8704 := by
  decide +kernel

private theorem through8704 : IntegerCarry.advance stepPoint Base18.values 8704 beginState = state8704 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8448 256 beginState).trans
    (by rw [through8448,step8704])

private def state8960 : IntegerCarry := ⟨10326,-43738⟩

private theorem step8960 : IntegerCarry.advance stepPoint Base18.values 256 state8704 = state8960 := by
  decide +kernel

private theorem through8960 : IntegerCarry.advance stepPoint Base18.values 8960 beginState = state8960 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8704 256 beginState).trans
    (by rw [through8704,step8960])

private def state9216 : IntegerCarry := ⟨10582,-50220⟩

private theorem step9216 : IntegerCarry.advance stepPoint Base18.values 256 state8960 = state9216 := by
  decide +kernel

private theorem through9216 : IntegerCarry.advance stepPoint Base18.values 9216 beginState = state9216 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8960 256 beginState).trans
    (by rw [through8960,step9216])

private def state9472 : IntegerCarry := ⟨10838,-51303⟩

private theorem step9472 : IntegerCarry.advance stepPoint Base18.values 256 state9216 = state9472 := by
  decide +kernel

private theorem through9472 : IntegerCarry.advance stepPoint Base18.values 9472 beginState = state9472 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9216 256 beginState).trans
    (by rw [through9216,step9472])

private def state9728 : IntegerCarry := ⟨11094,-43520⟩

private theorem step9728 : IntegerCarry.advance stepPoint Base18.values 256 state9472 = state9728 := by
  decide +kernel

private theorem through9728 : IntegerCarry.advance stepPoint Base18.values 9728 beginState = state9728 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9472 256 beginState).trans
    (by rw [through9472,step9728])

private def state9984 : IntegerCarry := ⟨11350,-29241⟩

private theorem step9984 : IntegerCarry.advance stepPoint Base18.values 256 state9728 = state9984 := by
  decide +kernel

private theorem through9984 : IntegerCarry.advance stepPoint Base18.values 9984 beginState = state9984 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9728 256 beginState).trans
    (by rw [through9728,step9984])

private def state10240 : IntegerCarry := ⟨11606,-18642⟩

private theorem step10240 : IntegerCarry.advance stepPoint Base18.values 256 state9984 = state10240 := by
  decide +kernel

private theorem through10240 : IntegerCarry.advance stepPoint Base18.values 10240 beginState = state10240 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9984 256 beginState).trans
    (by rw [through9984,step10240])

private def state10496 : IntegerCarry := ⟨11862,-12826⟩

private theorem step10496 : IntegerCarry.advance stepPoint Base18.values 256 state10240 = state10496 := by
  decide +kernel

private theorem through10496 : IntegerCarry.advance stepPoint Base18.values 10496 beginState = state10496 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10240 256 beginState).trans
    (by rw [through10240,step10496])

private def state10752 : IntegerCarry := ⟨12118,-7889⟩

private theorem step10752 : IntegerCarry.advance stepPoint Base18.values 256 state10496 = state10752 := by
  decide +kernel

private theorem through10752 : IntegerCarry.advance stepPoint Base18.values 10752 beginState = state10752 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10496 256 beginState).trans
    (by rw [through10496,step10752])

private def state11008 : IntegerCarry := ⟨12374,-10314⟩

private theorem step11008 : IntegerCarry.advance stepPoint Base18.values 256 state10752 = state11008 := by
  decide +kernel

private theorem through11008 : IntegerCarry.advance stepPoint Base18.values 11008 beginState = state11008 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10752 256 beginState).trans
    (by rw [through10752,step11008])

private def state11264 : IntegerCarry := ⟨12630,-12073⟩

private theorem step11264 : IntegerCarry.advance stepPoint Base18.values 256 state11008 = state11264 := by
  decide +kernel

private theorem through11264 : IntegerCarry.advance stepPoint Base18.values 11264 beginState = state11264 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11008 256 beginState).trans
    (by rw [through11008,step11264])

private def state11520 : IntegerCarry := ⟨12886,-11387⟩

private theorem step11520 : IntegerCarry.advance stepPoint Base18.values 256 state11264 = state11520 := by
  decide +kernel

private theorem through11520 : IntegerCarry.advance stepPoint Base18.values 11520 beginState = state11520 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11264 256 beginState).trans
    (by rw [through11264,step11520])

private def state11776 : IntegerCarry := ⟨13142,-9818⟩

private theorem step11776 : IntegerCarry.advance stepPoint Base18.values 256 state11520 = state11776 := by
  decide +kernel

private theorem through11776 : IntegerCarry.advance stepPoint Base18.values 11776 beginState = state11776 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11520 256 beginState).trans
    (by rw [through11520,step11776])

private def state12032 : IntegerCarry := ⟨13398,-12825⟩

private theorem step12032 : IntegerCarry.advance stepPoint Base18.values 256 state11776 = state12032 := by
  decide +kernel

private theorem through12032 : IntegerCarry.advance stepPoint Base18.values 12032 beginState = state12032 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11776 256 beginState).trans
    (by rw [through11776,step12032])

private def state12288 : IntegerCarry := ⟨13654,-11292⟩

private theorem step12288 : IntegerCarry.advance stepPoint Base18.values 256 state12032 = state12288 := by
  decide +kernel

private theorem through12288 : IntegerCarry.advance stepPoint Base18.values 12288 beginState = state12288 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12032 256 beginState).trans
    (by rw [through12032,step12288])

private def state12544 : IntegerCarry := ⟨13910,-12474⟩

private theorem step12544 : IntegerCarry.advance stepPoint Base18.values 256 state12288 = state12544 := by
  decide +kernel

private theorem through12544 : IntegerCarry.advance stepPoint Base18.values 12544 beginState = state12544 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12288 256 beginState).trans
    (by rw [through12288,step12544])

private def state12800 : IntegerCarry := ⟨14166,-14098⟩

private theorem step12800 : IntegerCarry.advance stepPoint Base18.values 256 state12544 = state12800 := by
  decide +kernel

private theorem through12800 : IntegerCarry.advance stepPoint Base18.values 12800 beginState = state12800 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12544 256 beginState).trans
    (by rw [through12544,step12800])

private def state13056 : IntegerCarry := ⟨14422,-18082⟩

private theorem step13056 : IntegerCarry.advance stepPoint Base18.values 256 state12800 = state13056 := by
  decide +kernel

private theorem through13056 : IntegerCarry.advance stepPoint Base18.values 13056 beginState = state13056 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12800 256 beginState).trans
    (by rw [through12800,step13056])

private def state13312 : IntegerCarry := ⟨14678,-30027⟩

private theorem step13312 : IntegerCarry.advance stepPoint Base18.values 256 state13056 = state13312 := by
  decide +kernel

private theorem through13312 : IntegerCarry.advance stepPoint Base18.values 13312 beginState = state13312 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13056 256 beginState).trans
    (by rw [through13056,step13312])

private def state13568 : IntegerCarry := ⟨14934,-44680⟩

private theorem step13568 : IntegerCarry.advance stepPoint Base18.values 256 state13312 = state13568 := by
  decide +kernel

private theorem through13568 : IntegerCarry.advance stepPoint Base18.values 13568 beginState = state13568 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13312 256 beginState).trans
    (by rw [through13312,step13568])

private def state13824 : IntegerCarry := ⟨15190,-54251⟩

private theorem step13824 : IntegerCarry.advance stepPoint Base18.values 256 state13568 = state13824 := by
  decide +kernel

private theorem through13824 : IntegerCarry.advance stepPoint Base18.values 13824 beginState = state13824 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13568 256 beginState).trans
    (by rw [through13568,step13824])

private def state14080 : IntegerCarry := ⟨15446,-62342⟩

private theorem step14080 : IntegerCarry.advance stepPoint Base18.values 256 state13824 = state14080 := by
  decide +kernel

private theorem through14080 : IntegerCarry.advance stepPoint Base18.values 14080 beginState = state14080 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13824 256 beginState).trans
    (by rw [through13824,step14080])

private def state14336 : IntegerCarry := ⟨15702,-69065⟩

private theorem step14336 : IntegerCarry.advance stepPoint Base18.values 256 state14080 = state14336 := by
  decide +kernel

private theorem through14336 : IntegerCarry.advance stepPoint Base18.values 14336 beginState = state14336 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14080 256 beginState).trans
    (by rw [through14080,step14336])

private def state14592 : IntegerCarry := ⟨15958,-74632⟩

private theorem step14592 : IntegerCarry.advance stepPoint Base18.values 256 state14336 = state14592 := by
  decide +kernel

private theorem through14592 : IntegerCarry.advance stepPoint Base18.values 14592 beginState = state14592 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14336 256 beginState).trans
    (by rw [through14336,step14592])

private def state14848 : IntegerCarry := ⟨16214,-79562⟩

private theorem step14848 : IntegerCarry.advance stepPoint Base18.values 256 state14592 = state14848 := by
  decide +kernel

private theorem through14848 : IntegerCarry.advance stepPoint Base18.values 14848 beginState = state14848 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14592 256 beginState).trans
    (by rw [through14592,step14848])

private def state15104 : IntegerCarry := ⟨16470,-80162⟩

private theorem step15104 : IntegerCarry.advance stepPoint Base18.values 256 state14848 = state15104 := by
  decide +kernel

private theorem through15104 : IntegerCarry.advance stepPoint Base18.values 15104 beginState = state15104 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14848 256 beginState).trans
    (by rw [through14848,step15104])

private def state15360 : IntegerCarry := ⟨16726,-76741⟩

private theorem step15360 : IntegerCarry.advance stepPoint Base18.values 256 state15104 = state15360 := by
  decide +kernel

private theorem through15360 : IntegerCarry.advance stepPoint Base18.values 15360 beginState = state15360 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15104 256 beginState).trans
    (by rw [through15104,step15360])

private def state15616 : IntegerCarry := ⟨16982,-68410⟩

private theorem step15616 : IntegerCarry.advance stepPoint Base18.values 256 state15360 = state15616 := by
  decide +kernel

private theorem through15616 : IntegerCarry.advance stepPoint Base18.values 15616 beginState = state15616 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15360 256 beginState).trans
    (by rw [through15360,step15616])

private def state15872 : IntegerCarry := ⟨17238,-58433⟩

private theorem step15872 : IntegerCarry.advance stepPoint Base18.values 256 state15616 = state15872 := by
  decide +kernel

private theorem through15872 : IntegerCarry.advance stepPoint Base18.values 15872 beginState = state15872 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15616 256 beginState).trans
    (by rw [through15616,step15872])

private def state16128 : IntegerCarry := ⟨17494,-49272⟩

private theorem step16128 : IntegerCarry.advance stepPoint Base18.values 256 state15872 = state16128 := by
  decide +kernel

private theorem through16128 : IntegerCarry.advance stepPoint Base18.values 16128 beginState = state16128 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15872 256 beginState).trans
    (by rw [through15872,step16128])

private def state16384 : IntegerCarry := ⟨17750,-43199⟩

private theorem step16384 : IntegerCarry.advance stepPoint Base18.values 256 state16128 = state16384 := by
  decide +kernel

private theorem through16384 : IntegerCarry.advance stepPoint Base18.values 16384 beginState = state16384 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16128 256 beginState).trans
    (by rw [through16128,step16384])

private def state16640 : IntegerCarry := ⟨18006,-35707⟩

private theorem step16640 : IntegerCarry.advance stepPoint Base18.values 256 state16384 = state16640 := by
  decide +kernel

private theorem through16640 : IntegerCarry.advance stepPoint Base18.values 16640 beginState = state16640 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16384 256 beginState).trans
    (by rw [through16384,step16640])

private def state16896 : IntegerCarry := ⟨18262,-24642⟩

private theorem step16896 : IntegerCarry.advance stepPoint Base18.values 256 state16640 = state16896 := by
  decide +kernel

private theorem through16896 : IntegerCarry.advance stepPoint Base18.values 16896 beginState = state16896 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16640 256 beginState).trans
    (by rw [through16640,step16896])

private def state17152 : IntegerCarry := ⟨18518,-15535⟩

private theorem step17152 : IntegerCarry.advance stepPoint Base18.values 256 state16896 = state17152 := by
  decide +kernel

private theorem through17152 : IntegerCarry.advance stepPoint Base18.values 17152 beginState = state17152 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16896 256 beginState).trans
    (by rw [through16896,step17152])

private def state17408 : IntegerCarry := ⟨18774,-4186⟩

private theorem step17408 : IntegerCarry.advance stepPoint Base18.values 256 state17152 = state17408 := by
  decide +kernel

private theorem through17408 : IntegerCarry.advance stepPoint Base18.values 17408 beginState = state17408 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17152 256 beginState).trans
    (by rw [through17152,step17408])

private def state17664 : IntegerCarry := ⟨19030,2992⟩

private theorem step17664 : IntegerCarry.advance stepPoint Base18.values 256 state17408 = state17664 := by
  decide +kernel

private theorem through17664 : IntegerCarry.advance stepPoint Base18.values 17664 beginState = state17664 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17408 256 beginState).trans
    (by rw [through17408,step17664])

private def state17920 : IntegerCarry := ⟨19293,839⟩

private theorem step17920 : IntegerCarry.advance stepPoint Base18.values 256 state17664 = state17920 := by
  decide +kernel

private theorem through17920 : IntegerCarry.advance stepPoint Base18.values 17920 beginState = state17920 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17664 256 beginState).trans
    (by rw [through17664,step17920])

private def state18176 : IntegerCarry := ⟨19563,-4975⟩

private theorem step18176 : IntegerCarry.advance stepPoint Base18.values 256 state17920 = state18176 := by
  decide +kernel

private theorem through18176 : IntegerCarry.advance stepPoint Base18.values 18176 beginState = state18176 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17920 256 beginState).trans
    (by rw [through17920,step18176])

private def state18432 : IntegerCarry := ⟨19841,-9361⟩

private theorem step18432 : IntegerCarry.advance stepPoint Base18.values 256 state18176 = state18432 := by
  decide +kernel

private theorem through18432 : IntegerCarry.advance stepPoint Base18.values 18432 beginState = state18432 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18176 256 beginState).trans
    (by rw [through18176,step18432])

private def state18688 : IntegerCarry := ⟨20126,-10775⟩

private theorem step18688 : IntegerCarry.advance stepPoint Base18.values 256 state18432 = state18688 := by
  decide +kernel

private theorem through18688 : IntegerCarry.advance stepPoint Base18.values 18688 beginState = state18688 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18432 256 beginState).trans
    (by rw [through18432,step18688])

private def state18944 : IntegerCarry := ⟨20420,-13817⟩

private theorem step18944 : IntegerCarry.advance stepPoint Base18.values 256 state18688 = state18944 := by
  decide +kernel

private theorem through18944 : IntegerCarry.advance stepPoint Base18.values 18944 beginState = state18944 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18688 256 beginState).trans
    (by rw [through18688,step18944])

private def state19200 : IntegerCarry := ⟨20723,-19159⟩

private theorem step19200 : IntegerCarry.advance stepPoint Base18.values 256 state18944 = state19200 := by
  decide +kernel

private theorem through19200 : IntegerCarry.advance stepPoint Base18.values 19200 beginState = state19200 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18944 256 beginState).trans
    (by rw [through18944,step19200])

private def state19456 : IntegerCarry := ⟨21034,-25890⟩

private theorem step19456 : IntegerCarry.advance stepPoint Base18.values 256 state19200 = state19456 := by
  decide +kernel

private theorem through19456 : IntegerCarry.advance stepPoint Base18.values 19456 beginState = state19456 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19200 256 beginState).trans
    (by rw [through19200,step19456])

private def state19712 : IntegerCarry := ⟨21356,-31757⟩

private theorem step19712 : IntegerCarry.advance stepPoint Base18.values 256 state19456 = state19712 := by
  decide +kernel

private theorem through19712 : IntegerCarry.advance stepPoint Base18.values 19712 beginState = state19712 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19456 256 beginState).trans
    (by rw [through19456,step19712])

private def state19968 : IntegerCarry := ⟨21687,-39195⟩

private theorem step19968 : IntegerCarry.advance stepPoint Base18.values 256 state19712 = state19968 := by
  decide +kernel

private theorem through19968 : IntegerCarry.advance stepPoint Base18.values 19968 beginState = state19968 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19712 256 beginState).trans
    (by rw [through19712,step19968])

private def state20224 : IntegerCarry := ⟨22029,-50216⟩

private theorem step20224 : IntegerCarry.advance stepPoint Base18.values 256 state19968 = state20224 := by
  decide +kernel

private theorem through20224 : IntegerCarry.advance stepPoint Base18.values 20224 beginState = state20224 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19968 256 beginState).trans
    (by rw [through19968,step20224])

private def state20480 : IntegerCarry := ⟨22381,-61703⟩

private theorem step20480 : IntegerCarry.advance stepPoint Base18.values 256 state20224 = state20480 := by
  decide +kernel

private theorem through20480 : IntegerCarry.advance stepPoint Base18.values 20480 beginState = state20480 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20224 256 beginState).trans
    (by rw [through20224,step20480])

private def state20736 : IntegerCarry := ⟨22745,-70670⟩

private theorem step20736 : IntegerCarry.advance stepPoint Base18.values 256 state20480 = state20736 := by
  decide +kernel

private theorem through20736 : IntegerCarry.advance stepPoint Base18.values 20736 beginState = state20736 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20480 256 beginState).trans
    (by rw [through20480,step20736])

private def state20992 : IntegerCarry := ⟨23122,-77257⟩

private theorem step20992 : IntegerCarry.advance stepPoint Base18.values 256 state20736 = state20992 := by
  decide +kernel

private theorem through20992 : IntegerCarry.advance stepPoint Base18.values 20992 beginState = state20992 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20736 256 beginState).trans
    (by rw [through20736,step20992])

private def state21248 : IntegerCarry := ⟨23510,-79378⟩

private theorem step21248 : IntegerCarry.advance stepPoint Base18.values 256 state20992 = state21248 := by
  decide +kernel

private theorem through21248 : IntegerCarry.advance stepPoint Base18.values 21248 beginState = state21248 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20992 256 beginState).trans
    (by rw [through20992,step21248])

private def state21504 : IntegerCarry := ⟨23912,-79174⟩

private theorem step21504 : IntegerCarry.advance stepPoint Base18.values 256 state21248 = state21504 := by
  decide +kernel

private theorem through21504 : IntegerCarry.advance stepPoint Base18.values 21504 beginState = state21504 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21248 256 beginState).trans
    (by rw [through21248,step21504])

private def state21760 : IntegerCarry := ⟨24329,-83822⟩

private theorem step21760 : IntegerCarry.advance stepPoint Base18.values 256 state21504 = state21760 := by
  decide +kernel

private theorem through21760 : IntegerCarry.advance stepPoint Base18.values 21760 beginState = state21760 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21504 256 beginState).trans
    (by rw [through21504,step21760])

private def state22016 : IntegerCarry := ⟨24759,-80492⟩

private theorem step22016 : IntegerCarry.advance stepPoint Base18.values 256 state21760 = state22016 := by
  decide +kernel

private theorem through22016 : IntegerCarry.advance stepPoint Base18.values 22016 beginState = state22016 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21760 256 beginState).trans
    (by rw [through21760,step22016])

private def state22272 : IntegerCarry := ⟨25206,-72989⟩

private theorem step22272 : IntegerCarry.advance stepPoint Base18.values 256 state22016 = state22272 := by
  decide +kernel

private theorem through22272 : IntegerCarry.advance stepPoint Base18.values 22272 beginState = state22272 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22016 256 beginState).trans
    (by rw [through22016,step22272])

private def state22528 : IntegerCarry := ⟨25668,-66509⟩

private theorem step22528 : IntegerCarry.advance stepPoint Base18.values 256 state22272 = state22528 := by
  decide +kernel

private theorem through22528 : IntegerCarry.advance stepPoint Base18.values 22528 beginState = state22528 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22272 256 beginState).trans
    (by rw [through22272,step22528])

private def state22784 : IntegerCarry := ⟨26149,-66762⟩

private theorem step22784 : IntegerCarry.advance stepPoint Base18.values 256 state22528 = state22784 := by
  decide +kernel

private theorem through22784 : IntegerCarry.advance stepPoint Base18.values 22784 beginState = state22784 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22528 256 beginState).trans
    (by rw [through22528,step22784])

private def state23040 : IntegerCarry := ⟨26647,-65509⟩

private theorem step23040 : IntegerCarry.advance stepPoint Base18.values 256 state22784 = state23040 := by
  decide +kernel

private theorem through23040 : IntegerCarry.advance stepPoint Base18.values 23040 beginState = state23040 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22784 256 beginState).trans
    (by rw [through22784,step23040])

private def state23296 : IntegerCarry := ⟨27165,-71343⟩

private theorem step23296 : IntegerCarry.advance stepPoint Base18.values 256 state23040 = state23296 := by
  decide +kernel

private theorem through23296 : IntegerCarry.advance stepPoint Base18.values 23296 beginState = state23296 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23040 256 beginState).trans
    (by rw [through23040,step23296])

private def state23552 : IntegerCarry := ⟨27703,-76200⟩

private theorem step23552 : IntegerCarry.advance stepPoint Base18.values 256 state23296 = state23552 := by
  decide +kernel

private theorem through23552 : IntegerCarry.advance stepPoint Base18.values 23552 beginState = state23552 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23296 256 beginState).trans
    (by rw [through23296,step23552])

private def state23808 : IntegerCarry := ⟨28263,-72474⟩

private theorem step23808 : IntegerCarry.advance stepPoint Base18.values 256 state23552 = state23808 := by
  decide +kernel

private theorem through23808 : IntegerCarry.advance stepPoint Base18.values 23808 beginState = state23808 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23552 256 beginState).trans
    (by rw [through23552,step23808])

private def state24064 : IntegerCarry := ⟨28846,-68128⟩

private theorem step24064 : IntegerCarry.advance stepPoint Base18.values 256 state23808 = state24064 := by
  decide +kernel

private theorem through24064 : IntegerCarry.advance stepPoint Base18.values 24064 beginState = state24064 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23808 256 beginState).trans
    (by rw [through23808,step24064])

private def state24320 : IntegerCarry := ⟨29454,-57230⟩

private theorem step24320 : IntegerCarry.advance stepPoint Base18.values 256 state24064 = state24320 := by
  decide +kernel

private theorem through24320 : IntegerCarry.advance stepPoint Base18.values 24320 beginState = state24320 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24064 256 beginState).trans
    (by rw [through24064,step24320])

private def state24576 : IntegerCarry := ⟨30087,-45130⟩

private theorem step24576 : IntegerCarry.advance stepPoint Base18.values 256 state24320 = state24576 := by
  decide +kernel

private theorem through24576 : IntegerCarry.advance stepPoint Base18.values 24576 beginState = state24576 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24320 256 beginState).trans
    (by rw [through24320,step24576])

private def state24832 : IntegerCarry := ⟨30749,-25837⟩

private theorem step24832 : IntegerCarry.advance stepPoint Base18.values 256 state24576 = state24832 := by
  decide +kernel

private theorem through24832 : IntegerCarry.advance stepPoint Base18.values 24832 beginState = state24832 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24576 256 beginState).trans
    (by rw [through24576,step24832])

private def state25088 : IntegerCarry := ⟨31441,-17475⟩

private theorem step25088 : IntegerCarry.advance stepPoint Base18.values 256 state24832 = state25088 := by
  decide +kernel

private theorem through25088 : IntegerCarry.advance stepPoint Base18.values 25088 beginState = state25088 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24832 256 beginState).trans
    (by rw [through24832,step25088])

private def state25344 : IntegerCarry := ⟨32164,-17127⟩

private theorem step25344 : IntegerCarry.advance stepPoint Base18.values 256 state25088 = state25344 := by
  decide +kernel

private theorem through25344 : IntegerCarry.advance stepPoint Base18.values 25344 beginState = state25344 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25088 256 beginState).trans
    (by rw [through25088,step25344])

private def state25600 : IntegerCarry := ⟨32921,-21399⟩

private theorem step25600 : IntegerCarry.advance stepPoint Base18.values 256 state25344 = state25600 := by
  decide +kernel

private theorem through25600 : IntegerCarry.advance stepPoint Base18.values 25600 beginState = state25600 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25344 256 beginState).trans
    (by rw [through25344,step25600])

private def state25856 : IntegerCarry := ⟨33715,-35199⟩

private theorem step25856 : IntegerCarry.advance stepPoint Base18.values 256 state25600 = state25856 := by
  decide +kernel

private theorem through25856 : IntegerCarry.advance stepPoint Base18.values 25856 beginState = state25856 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25600 256 beginState).trans
    (by rw [through25600,step25856])

private def state26112 : IntegerCarry := ⟨34548,-54902⟩

private theorem step26112 : IntegerCarry.advance stepPoint Base18.values 256 state25856 = state26112 := by
  decide +kernel

private theorem through26112 : IntegerCarry.advance stepPoint Base18.values 26112 beginState = state26112 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25856 256 beginState).trans
    (by rw [through25856,step26112])

private def state26368 : IntegerCarry := ⟨35423,-74908⟩

private theorem step26368 : IntegerCarry.advance stepPoint Base18.values 256 state26112 = state26368 := by
  decide +kernel

private theorem through26368 : IntegerCarry.advance stepPoint Base18.values 26368 beginState = state26368 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26112 256 beginState).trans
    (by rw [through26112,step26368])

private def state26624 : IntegerCarry := ⟨36344,-101710⟩

private theorem step26624 : IntegerCarry.advance stepPoint Base18.values 256 state26368 = state26624 := by
  decide +kernel

private theorem through26624 : IntegerCarry.advance stepPoint Base18.values 26624 beginState = state26624 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26368 256 beginState).trans
    (by rw [through26368,step26624])

private def state26880 : IntegerCarry := ⟨37314,-127760⟩

private theorem step26880 : IntegerCarry.advance stepPoint Base18.values 256 state26624 = state26880 := by
  decide +kernel

private theorem through26880 : IntegerCarry.advance stepPoint Base18.values 26880 beginState = state26880 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26624 256 beginState).trans
    (by rw [through26624,step26880])

private def state27136 : IntegerCarry := ⟨38337,-142673⟩

private theorem step27136 : IntegerCarry.advance stepPoint Base18.values 256 state26880 = state27136 := by
  decide +kernel

private theorem through27136 : IntegerCarry.advance stepPoint Base18.values 27136 beginState = state27136 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26880 256 beginState).trans
    (by rw [through26880,step27136])

private def state27392 : IntegerCarry := ⟨39418,-142667⟩

private theorem step27392 : IntegerCarry.advance stepPoint Base18.values 256 state27136 = state27392 := by
  decide +kernel

private theorem through27392 : IntegerCarry.advance stepPoint Base18.values 27392 beginState = state27392 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27136 256 beginState).trans
    (by rw [through27136,step27392])

private def state27648 : IntegerCarry := ⟨40562,-137973⟩

private theorem step27648 : IntegerCarry.advance stepPoint Base18.values 256 state27392 = state27648 := by
  decide +kernel

private theorem through27648 : IntegerCarry.advance stepPoint Base18.values 27648 beginState = state27648 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27392 256 beginState).trans
    (by rw [through27392,step27648])

private def state27904 : IntegerCarry := ⟨41774,-113298⟩

private theorem step27904 : IntegerCarry.advance stepPoint Base18.values 256 state27648 = state27904 := by
  decide +kernel

private theorem through27904 : IntegerCarry.advance stepPoint Base18.values 27904 beginState = state27904 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27648 256 beginState).trans
    (by rw [through27648,step27904])

private def state28160 : IntegerCarry := ⟨43060,-82708⟩

private theorem step28160 : IntegerCarry.advance stepPoint Base18.values 256 state27904 = state28160 := by
  decide +kernel

private theorem through28160 : IntegerCarry.advance stepPoint Base18.values 28160 beginState = state28160 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27904 256 beginState).trans
    (by rw [through27904,step28160])

private def state28416 : IntegerCarry := ⟨44429,-60132⟩

private theorem step28416 : IntegerCarry.advance stepPoint Base18.values 256 state28160 = state28416 := by
  decide +kernel

private theorem through28416 : IntegerCarry.advance stepPoint Base18.values 28416 beginState = state28416 :=
  (IntegerCarry.advance_add stepPoint Base18.values 28160 256 beginState).trans
    (by rw [through28160,step28416])

private def state28672 : IntegerCarry := ⟨45887,-60948⟩

private theorem step28672 : IntegerCarry.advance stepPoint Base18.values 256 state28416 = state28672 := by
  decide +kernel

private theorem through28672 : IntegerCarry.advance stepPoint Base18.values 28672 beginState = state28672 :=
  (IntegerCarry.advance_add stepPoint Base18.values 28416 256 beginState).trans
    (by rw [through28416,step28672])

private def state28928 : IntegerCarry := ⟨47444,-62480⟩

private theorem step28928 : IntegerCarry.advance stepPoint Base18.values 256 state28672 = state28928 := by
  decide +kernel

private theorem through28928 : IntegerCarry.advance stepPoint Base18.values 28928 beginState = state28928 :=
  (IntegerCarry.advance_add stepPoint Base18.values 28672 256 beginState).trans
    (by rw [through28672,step28928])

private def state29184 : IntegerCarry := ⟨49111,-43550⟩

private theorem step29184 : IntegerCarry.advance stepPoint Base18.values 256 state28928 = state29184 := by
  decide +kernel

private theorem through29184 : IntegerCarry.advance stepPoint Base18.values 29184 beginState = state29184 :=
  (IntegerCarry.advance_add stepPoint Base18.values 28928 256 beginState).trans
    (by rw [through28928,step29184])

private def state29440 : IntegerCarry := ⟨50898,-57810⟩

private theorem step29440 : IntegerCarry.advance stepPoint Base18.values 256 state29184 = state29440 := by
  decide +kernel

private theorem through29440 : IntegerCarry.advance stepPoint Base18.values 29440 beginState = state29440 :=
  (IntegerCarry.advance_add stepPoint Base18.values 29184 256 beginState).trans
    (by rw [through29184,step29440])

private def state29696 : IntegerCarry := ⟨52821,-94473⟩

private theorem step29696 : IntegerCarry.advance stepPoint Base18.values 256 state29440 = state29696 := by
  decide +kernel

private theorem through29696 : IntegerCarry.advance stepPoint Base18.values 29696 beginState = state29696 :=
  (IntegerCarry.advance_add stepPoint Base18.values 29440 256 beginState).trans
    (by rw [through29440,step29696])

private def state29952 : IntegerCarry := ⟨54895,-127257⟩

private theorem step29952 : IntegerCarry.advance stepPoint Base18.values 256 state29696 = state29952 := by
  decide +kernel

private theorem through29952 : IntegerCarry.advance stepPoint Base18.values 29952 beginState = state29952 :=
  (IntegerCarry.advance_add stepPoint Base18.values 29696 256 beginState).trans
    (by rw [through29696,step29952])

private def state30208 : IntegerCarry := ⟨57139,-166384⟩

private theorem step30208 : IntegerCarry.advance stepPoint Base18.values 256 state29952 = state30208 := by
  decide +kernel

private theorem through30208 : IntegerCarry.advance stepPoint Base18.values 30208 beginState = state30208 :=
  (IntegerCarry.advance_add stepPoint Base18.values 29952 256 beginState).trans
    (by rw [through29952,step30208])

private def state30464 : IntegerCarry := ⟨59573,-173250⟩

private theorem step30464 : IntegerCarry.advance stepPoint Base18.values 256 state30208 = state30464 := by
  decide +kernel

private theorem through30464 : IntegerCarry.advance stepPoint Base18.values 30464 beginState = state30464 :=
  (IntegerCarry.advance_add stepPoint Base18.values 30208 256 beginState).trans
    (by rw [through30208,step30464])

private def state30720 : IntegerCarry := ⟨62225,-174913⟩

private theorem step30720 : IntegerCarry.advance stepPoint Base18.values 256 state30464 = state30720 := by
  decide +kernel

private theorem through30720 : IntegerCarry.advance stepPoint Base18.values 30720 beginState = state30720 :=
  (IntegerCarry.advance_add stepPoint Base18.values 30464 256 beginState).trans
    (by rw [through30464,step30720])

private def state30976 : IntegerCarry := ⟨65123,-149975⟩

private theorem step30976 : IntegerCarry.advance stepPoint Base18.values 256 state30720 = state30976 := by
  decide +kernel

private theorem through30976 : IntegerCarry.advance stepPoint Base18.values 30976 beginState = state30976 :=
  (IntegerCarry.advance_add stepPoint Base18.values 30720 256 beginState).trans
    (by rw [through30720,step30976])

private def state31232 : IntegerCarry := ⟨68305,-133757⟩

private theorem step31232 : IntegerCarry.advance stepPoint Base18.values 256 state30976 = state31232 := by
  decide +kernel

private theorem through31232 : IntegerCarry.advance stepPoint Base18.values 31232 beginState = state31232 :=
  (IntegerCarry.advance_add stepPoint Base18.values 30976 256 beginState).trans
    (by rw [through30976,step31232])

private def state31488 : IntegerCarry := ⟨71813,-138319⟩

private theorem step31488 : IntegerCarry.advance stepPoint Base18.values 256 state31232 = state31488 := by
  decide +kernel

private theorem through31488 : IntegerCarry.advance stepPoint Base18.values 31488 beginState = state31488 :=
  (IntegerCarry.advance_add stepPoint Base18.values 31232 256 beginState).trans
    (by rw [through31232,step31488])

private def state31744 : IntegerCarry := ⟨75701,-94183⟩

private theorem step31744 : IntegerCarry.advance stepPoint Base18.values 256 state31488 = state31744 := by
  decide +kernel

private theorem through31744 : IntegerCarry.advance stepPoint Base18.values 31744 beginState = state31744 :=
  (IntegerCarry.advance_add stepPoint Base18.values 31488 256 beginState).trans
    (by rw [through31488,step31744])

private def state32000 : IntegerCarry := ⟨80035,-107219⟩

private theorem step32000 : IntegerCarry.advance stepPoint Base18.values 256 state31744 = state32000 := by
  decide +kernel

private theorem through32000 : IntegerCarry.advance stepPoint Base18.values 32000 beginState = state32000 :=
  (IntegerCarry.advance_add stepPoint Base18.values 31744 256 beginState).trans
    (by rw [through31744,step32000])

private def state32256 : IntegerCarry := ⟨84895,-156782⟩

private theorem step32256 : IntegerCarry.advance stepPoint Base18.values 256 state32000 = state32256 := by
  decide +kernel

private theorem through32256 : IntegerCarry.advance stepPoint Base18.values 32256 beginState = state32256 :=
  (IntegerCarry.advance_add stepPoint Base18.values 32000 256 beginState).trans
    (by rw [through32000,step32256])

private def state32512 : IntegerCarry := ⟨90383,-228994⟩

private theorem step32512 : IntegerCarry.advance stepPoint Base18.values 256 state32256 = state32512 := by
  decide +kernel

private theorem through32512 : IntegerCarry.advance stepPoint Base18.values 32512 beginState = state32512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 32256 256 beginState).trans
    (by rw [through32256,step32512])

private def state32768 : IntegerCarry := ⟨96630,-284774⟩

private theorem step32768 : IntegerCarry.advance stepPoint Base18.values 256 state32512 = state32768 := by
  decide +kernel

private theorem through32768 : IntegerCarry.advance stepPoint Base18.values 32768 beginState = state32768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 32512 256 beginState).trans
    (by rw [through32512,step32768])

private def state33024 : IntegerCarry := ⟨103804,-261265⟩

private theorem step33024 : IntegerCarry.advance stepPoint Base18.values 256 state32768 = state33024 := by
  decide +kernel

private theorem through33024 : IntegerCarry.advance stepPoint Base18.values 33024 beginState = state33024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 32768 256 beginState).trans
    (by rw [through32768,step33024])

private def state33280 : IntegerCarry := ⟨112129,-130390⟩

private theorem step33280 : IntegerCarry.advance stepPoint Base18.values 256 state33024 = state33280 := by
  decide +kernel

private theorem through33280 : IntegerCarry.advance stepPoint Base18.values 33280 beginState = state33280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 33024 256 beginState).trans
    (by rw [through33024,step33280])

private def state33536 : IntegerCarry := ⟨121906,-160385⟩

private theorem step33536 : IntegerCarry.advance stepPoint Base18.values 256 state33280 = state33536 := by
  decide +kernel

private theorem through33536 : IntegerCarry.advance stepPoint Base18.values 33536 beginState = state33536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 33280 256 beginState).trans
    (by rw [through33280,step33536])

private def state33792 : IntegerCarry := ⟨133550,-345792⟩

private theorem step33792 : IntegerCarry.advance stepPoint Base18.values 256 state33536 = state33792 := by
  decide +kernel

private theorem through33792 : IntegerCarry.advance stepPoint Base18.values 33792 beginState = state33792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 33536 256 beginState).trans
    (by rw [through33536,step33792])

private def state34048 : IntegerCarry := ⟨147655,-353013⟩

private theorem step34048 : IntegerCarry.advance stepPoint Base18.values 256 state33792 = state34048 := by
  decide +kernel

private theorem through34048 : IntegerCarry.advance stepPoint Base18.values 34048 beginState = state34048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 33792 256 beginState).trans
    (by rw [through33792,step34048])

private def state34304 : IntegerCarry := ⟨165090,-331865⟩

private theorem step34304 : IntegerCarry.advance stepPoint Base18.values 256 state34048 = state34304 := by
  decide +kernel

private theorem through34304 : IntegerCarry.advance stepPoint Base18.values 34304 beginState = state34304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 34048 256 beginState).trans
    (by rw [through34048,step34304])

private def state34560 : IntegerCarry := ⟨187194,-280765⟩

private theorem step34560 : IntegerCarry.advance stepPoint Base18.values 256 state34304 = state34560 := by
  decide +kernel

private theorem through34560 : IntegerCarry.advance stepPoint Base18.values 34560 beginState = state34560 :=
  (IntegerCarry.advance_add stepPoint Base18.values 34304 256 beginState).trans
    (by rw [through34304,step34560])

private def state34816 : IntegerCarry := ⟨216132,-488154⟩

private theorem step34816 : IntegerCarry.advance stepPoint Base18.values 256 state34560 = state34816 := by
  decide +kernel

private theorem through34816 : IntegerCarry.advance stepPoint Base18.values 34816 beginState = state34816 :=
  (IntegerCarry.advance_add stepPoint Base18.values 34560 256 beginState).trans
    (by rw [through34560,step34816])

private def state35072 : IntegerCarry := ⟨255653,-514426⟩

private theorem step35072 : IntegerCarry.advance stepPoint Base18.values 256 state34816 = state35072 := by
  decide +kernel

private theorem through35072 : IntegerCarry.advance stepPoint Base18.values 35072 beginState = state35072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 34816 256 beginState).trans
    (by rw [through34816,step35072])

private def state35328 : IntegerCarry := ⟨312862,-555236⟩

private theorem step35328 : IntegerCarry.advance stepPoint Base18.values 256 state35072 = state35328 := by
  decide +kernel

private theorem through35328 : IntegerCarry.advance stepPoint Base18.values 35328 beginState = state35328 :=
  (IntegerCarry.advance_add stepPoint Base18.values 35072 256 beginState).trans
    (by rw [through35072,step35328])

private def state35584 : IntegerCarry := ⟨403057,-783602⟩

private theorem step35584 : IntegerCarry.advance stepPoint Base18.values 256 state35328 = state35584 := by
  decide +kernel

private theorem through35584 : IntegerCarry.advance stepPoint Base18.values 35584 beginState = state35584 :=
  (IntegerCarry.advance_add stepPoint Base18.values 35328 256 beginState).trans
    (by rw [through35328,step35584])

private def state35840 : IntegerCarry := ⟨566320,-1372382⟩

private theorem step35840 : IntegerCarry.advance stepPoint Base18.values 256 state35584 = state35840 := by
  decide +kernel

private theorem through35840 : IntegerCarry.advance stepPoint Base18.values 35840 beginState = state35840 :=
  (IntegerCarry.advance_add stepPoint Base18.values 35584 256 beginState).trans
    (by rw [through35584,step35840])

private def state36096 : IntegerCarry := ⟨951899,-1976565⟩

private theorem step36096 : IntegerCarry.advance stepPoint Base18.values 256 state35840 = state36096 := by
  decide +kernel

private theorem through36096 : IntegerCarry.advance stepPoint Base18.values 36096 beginState = state36096 :=
  (IntegerCarry.advance_add stepPoint Base18.values 35840 256 beginState).trans
    (by rw [through35840,step36096])

private def state36352 : IntegerCarry := ⟨2982617,-5722642⟩

private theorem step36352 : IntegerCarry.advance stepPoint Base18.values 256 state36096 = state36352 := by
  decide +kernel

private theorem through36352 : IntegerCarry.advance stepPoint Base18.values 36352 beginState = state36352 :=
  (IntegerCarry.advance_add stepPoint Base18.values 36096 256 beginState).trans
    (by rw [through36096,step36352])

private def state36471 : IntegerCarry := ⟨357913942,-3846⟩

private theorem step36471 : IntegerCarry.advance stepPoint Base18.values 119 state36352 = state36471 := by
  decide +kernel

private theorem through36471 : IntegerCarry.advance stepPoint Base18.values 36471 beginState = state36471 :=
  (IntegerCarry.advance_add stepPoint Base18.values 36352 119 beginState).trans
    (by rw [through36352,step36471])

theorem excluded3 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 3 = state36471.value :=
  excluded_of_chunks (rounds:=36471) (by decide) through36471 (by decide)

end term3

private def cacheWords : ℕ → ℤ
  | 3 => -3846
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 3≤k) (hi : k≤3) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term3.excluded3

private def cachedStep := cutSmallCached point cap 3 3 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=3) (last:=3)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small3 : PsiCarry := cutState% cachedStep, 1, small2

private theorem checked : walk cachedStep 1 small2 = small3 := by
  decide +kernel

theorem smallCorrect3 : SmallCorrect point cap small3 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 1 smallCorrect2
  rwa [checked] at exactState

#print axioms smallCorrect3

end OppermannP2.MobiusChebyshev.Anchor30.Cut
