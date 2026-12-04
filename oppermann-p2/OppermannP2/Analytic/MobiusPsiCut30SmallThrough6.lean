import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough4

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term5

private def stepPoint : ℕ := point/5
private def beginState : IntegerCarry := ⟨cutAt point cap/5+1,0⟩

private def state256 : IntegerCarry := ⟨1076,-8803⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨1332,3126⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1588,-13508⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1844,-2912⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨2100,604⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2356,-14796⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2612,-12024⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨2868,-11125⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2304 : IntegerCarry := ⟨3124,1087⟩

private theorem step2304 : IntegerCarry.advance stepPoint Base18.values 256 state2048 = state2304 := by
  decide +kernel

private theorem through2304 : IntegerCarry.advance stepPoint Base18.values 2304 beginState = state2304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 256 beginState).trans
    (by rw [through2048,step2304])

private def state2560 : IntegerCarry := ⟨3380,2165⟩

private theorem step2560 : IntegerCarry.advance stepPoint Base18.values 256 state2304 = state2560 := by
  decide +kernel

private theorem through2560 : IntegerCarry.advance stepPoint Base18.values 2560 beginState = state2560 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2304 256 beginState).trans
    (by rw [through2304,step2560])

private def state2816 : IntegerCarry := ⟨3636,-15286⟩

private theorem step2816 : IntegerCarry.advance stepPoint Base18.values 256 state2560 = state2816 := by
  decide +kernel

private theorem through2816 : IntegerCarry.advance stepPoint Base18.values 2816 beginState = state2816 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2560 256 beginState).trans
    (by rw [through2560,step2816])

private def state3072 : IntegerCarry := ⟨3892,-24175⟩

private theorem step3072 : IntegerCarry.advance stepPoint Base18.values 256 state2816 = state3072 := by
  decide +kernel

private theorem through3072 : IntegerCarry.advance stepPoint Base18.values 3072 beginState = state3072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2816 256 beginState).trans
    (by rw [through2816,step3072])

private def state3328 : IntegerCarry := ⟨4148,-20590⟩

private theorem step3328 : IntegerCarry.advance stepPoint Base18.values 256 state3072 = state3328 := by
  decide +kernel

private theorem through3328 : IntegerCarry.advance stepPoint Base18.values 3328 beginState = state3328 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3072 256 beginState).trans
    (by rw [through3072,step3328])

private def state3584 : IntegerCarry := ⟨4404,-11529⟩

private theorem step3584 : IntegerCarry.advance stepPoint Base18.values 256 state3328 = state3584 := by
  decide +kernel

private theorem through3584 : IntegerCarry.advance stepPoint Base18.values 3584 beginState = state3584 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3328 256 beginState).trans
    (by rw [through3328,step3584])

private def state3840 : IntegerCarry := ⟨4660,2912⟩

private theorem step3840 : IntegerCarry.advance stepPoint Base18.values 256 state3584 = state3840 := by
  decide +kernel

private theorem through3840 : IntegerCarry.advance stepPoint Base18.values 3840 beginState = state3840 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3584 256 beginState).trans
    (by rw [through3584,step3840])

private def state4096 : IntegerCarry := ⟨4916,2402⟩

private theorem step4096 : IntegerCarry.advance stepPoint Base18.values 256 state3840 = state4096 := by
  decide +kernel

private theorem through4096 : IntegerCarry.advance stepPoint Base18.values 4096 beginState = state4096 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3840 256 beginState).trans
    (by rw [through3840,step4096])

private def state4352 : IntegerCarry := ⟨5172,-9951⟩

private theorem step4352 : IntegerCarry.advance stepPoint Base18.values 256 state4096 = state4352 := by
  decide +kernel

private theorem through4352 : IntegerCarry.advance stepPoint Base18.values 4352 beginState = state4352 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4096 256 beginState).trans
    (by rw [through4096,step4352])

private def state4608 : IntegerCarry := ⟨5428,-11902⟩

private theorem step4608 : IntegerCarry.advance stepPoint Base18.values 256 state4352 = state4608 := by
  decide +kernel

private theorem through4608 : IntegerCarry.advance stepPoint Base18.values 4608 beginState = state4608 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4352 256 beginState).trans
    (by rw [through4352,step4608])

private def state4864 : IntegerCarry := ⟨5684,-17453⟩

private theorem step4864 : IntegerCarry.advance stepPoint Base18.values 256 state4608 = state4864 := by
  decide +kernel

private theorem through4864 : IntegerCarry.advance stepPoint Base18.values 4864 beginState = state4864 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4608 256 beginState).trans
    (by rw [through4608,step4864])

private def state5120 : IntegerCarry := ⟨5940,-21317⟩

private theorem step5120 : IntegerCarry.advance stepPoint Base18.values 256 state4864 = state5120 := by
  decide +kernel

private theorem through5120 : IntegerCarry.advance stepPoint Base18.values 5120 beginState = state5120 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4864 256 beginState).trans
    (by rw [through4864,step5120])

private def state5376 : IntegerCarry := ⟨6196,-26221⟩

private theorem step5376 : IntegerCarry.advance stepPoint Base18.values 256 state5120 = state5376 := by
  decide +kernel

private theorem through5376 : IntegerCarry.advance stepPoint Base18.values 5376 beginState = state5376 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5120 256 beginState).trans
    (by rw [through5120,step5376])

private def state5632 : IntegerCarry := ⟨6452,-31019⟩

private theorem step5632 : IntegerCarry.advance stepPoint Base18.values 256 state5376 = state5632 := by
  decide +kernel

private theorem through5632 : IntegerCarry.advance stepPoint Base18.values 5632 beginState = state5632 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5376 256 beginState).trans
    (by rw [through5376,step5632])

private def state5888 : IntegerCarry := ⟨6708,-23193⟩

private theorem step5888 : IntegerCarry.advance stepPoint Base18.values 256 state5632 = state5888 := by
  decide +kernel

private theorem through5888 : IntegerCarry.advance stepPoint Base18.values 5888 beginState = state5888 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5632 256 beginState).trans
    (by rw [through5632,step5888])

private def state6144 : IntegerCarry := ⟨6964,-11117⟩

private theorem step6144 : IntegerCarry.advance stepPoint Base18.values 256 state5888 = state6144 := by
  decide +kernel

private theorem through6144 : IntegerCarry.advance stepPoint Base18.values 6144 beginState = state6144 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5888 256 beginState).trans
    (by rw [through5888,step6144])

private def state6400 : IntegerCarry := ⟨7220,-5484⟩

private theorem step6400 : IntegerCarry.advance stepPoint Base18.values 256 state6144 = state6400 := by
  decide +kernel

private theorem through6400 : IntegerCarry.advance stepPoint Base18.values 6400 beginState = state6400 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6144 256 beginState).trans
    (by rw [through6144,step6400])

private def state6656 : IntegerCarry := ⟨7476,-7252⟩

private theorem step6656 : IntegerCarry.advance stepPoint Base18.values 256 state6400 = state6656 := by
  decide +kernel

private theorem through6656 : IntegerCarry.advance stepPoint Base18.values 6656 beginState = state6656 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6400 256 beginState).trans
    (by rw [through6400,step6656])

private def state6912 : IntegerCarry := ⟨7732,-6776⟩

private theorem step6912 : IntegerCarry.advance stepPoint Base18.values 256 state6656 = state6912 := by
  decide +kernel

private theorem through6912 : IntegerCarry.advance stepPoint Base18.values 6912 beginState = state6912 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6656 256 beginState).trans
    (by rw [through6656,step6912])

private def state7168 : IntegerCarry := ⟨7988,-7235⟩

private theorem step7168 : IntegerCarry.advance stepPoint Base18.values 256 state6912 = state7168 := by
  decide +kernel

private theorem through7168 : IntegerCarry.advance stepPoint Base18.values 7168 beginState = state7168 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6912 256 beginState).trans
    (by rw [through6912,step7168])

private def state7424 : IntegerCarry := ⟨8244,-6648⟩

private theorem step7424 : IntegerCarry.advance stepPoint Base18.values 256 state7168 = state7424 := by
  decide +kernel

private theorem through7424 : IntegerCarry.advance stepPoint Base18.values 7424 beginState = state7424 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7168 256 beginState).trans
    (by rw [through7168,step7424])

private def state7680 : IntegerCarry := ⟨8500,-8402⟩

private theorem step7680 : IntegerCarry.advance stepPoint Base18.values 256 state7424 = state7680 := by
  decide +kernel

private theorem through7680 : IntegerCarry.advance stepPoint Base18.values 7680 beginState = state7680 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7424 256 beginState).trans
    (by rw [through7424,step7680])

private def state7936 : IntegerCarry := ⟨8756,-15049⟩

private theorem step7936 : IntegerCarry.advance stepPoint Base18.values 256 state7680 = state7936 := by
  decide +kernel

private theorem through7936 : IntegerCarry.advance stepPoint Base18.values 7936 beginState = state7936 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7680 256 beginState).trans
    (by rw [through7680,step7936])

private def state8192 : IntegerCarry := ⟨9012,-28829⟩

private theorem step8192 : IntegerCarry.advance stepPoint Base18.values 256 state7936 = state8192 := by
  decide +kernel

private theorem through8192 : IntegerCarry.advance stepPoint Base18.values 8192 beginState = state8192 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7936 256 beginState).trans
    (by rw [through7936,step8192])

private def state8448 : IntegerCarry := ⟨9268,-37341⟩

private theorem step8448 : IntegerCarry.advance stepPoint Base18.values 256 state8192 = state8448 := by
  decide +kernel

private theorem through8448 : IntegerCarry.advance stepPoint Base18.values 8448 beginState = state8448 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8192 256 beginState).trans
    (by rw [through8192,step8448])

private def state8704 : IntegerCarry := ⟨9524,-43447⟩

private theorem step8704 : IntegerCarry.advance stepPoint Base18.values 256 state8448 = state8704 := by
  decide +kernel

private theorem through8704 : IntegerCarry.advance stepPoint Base18.values 8704 beginState = state8704 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8448 256 beginState).trans
    (by rw [through8448,step8704])

private def state8960 : IntegerCarry := ⟨9780,-47958⟩

private theorem step8960 : IntegerCarry.advance stepPoint Base18.values 256 state8704 = state8960 := by
  decide +kernel

private theorem through8960 : IntegerCarry.advance stepPoint Base18.values 8960 beginState = state8960 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8704 256 beginState).trans
    (by rw [through8704,step8960])

private def state9216 : IntegerCarry := ⟨10036,-45976⟩

private theorem step9216 : IntegerCarry.advance stepPoint Base18.values 256 state8960 = state9216 := by
  decide +kernel

private theorem through9216 : IntegerCarry.advance stepPoint Base18.values 9216 beginState = state9216 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8960 256 beginState).trans
    (by rw [through8960,step9216])

private def state9472 : IntegerCarry := ⟨10292,-37058⟩

private theorem step9472 : IntegerCarry.advance stepPoint Base18.values 256 state9216 = state9472 := by
  decide +kernel

private theorem through9472 : IntegerCarry.advance stepPoint Base18.values 9472 beginState = state9472 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9216 256 beginState).trans
    (by rw [through9216,step9472])

private def state9728 : IntegerCarry := ⟨10548,-28248⟩

private theorem step9728 : IntegerCarry.advance stepPoint Base18.values 256 state9472 = state9728 := by
  decide +kernel

private theorem through9728 : IntegerCarry.advance stepPoint Base18.values 9728 beginState = state9728 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9472 256 beginState).trans
    (by rw [through9472,step9728])

private def state9984 : IntegerCarry := ⟨10804,-21352⟩

private theorem step9984 : IntegerCarry.advance stepPoint Base18.values 256 state9728 = state9984 := by
  decide +kernel

private theorem through9984 : IntegerCarry.advance stepPoint Base18.values 9984 beginState = state9984 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9728 256 beginState).trans
    (by rw [through9728,step9984])

private def state10240 : IntegerCarry := ⟨11060,-11441⟩

private theorem step10240 : IntegerCarry.advance stepPoint Base18.values 256 state9984 = state10240 := by
  decide +kernel

private theorem through10240 : IntegerCarry.advance stepPoint Base18.values 10240 beginState = state10240 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9984 256 beginState).trans
    (by rw [through9984,step10240])

private def state10496 : IntegerCarry := ⟨11316,-417⟩

private theorem step10496 : IntegerCarry.advance stepPoint Base18.values 256 state10240 = state10496 := by
  decide +kernel

private theorem through10496 : IntegerCarry.advance stepPoint Base18.values 10496 beginState = state10496 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10240 256 beginState).trans
    (by rw [through10240,step10496])

private def state10752 : IntegerCarry := ⟨11572,658⟩

private theorem step10752 : IntegerCarry.advance stepPoint Base18.values 256 state10496 = state10752 := by
  decide +kernel

private theorem through10752 : IntegerCarry.advance stepPoint Base18.values 10752 beginState = state10752 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10496 256 beginState).trans
    (by rw [through10496,step10752])

private def state11008 : IntegerCarry := ⟨11828,-4530⟩

private theorem step11008 : IntegerCarry.advance stepPoint Base18.values 256 state10752 = state11008 := by
  decide +kernel

private theorem through11008 : IntegerCarry.advance stepPoint Base18.values 11008 beginState = state11008 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10752 256 beginState).trans
    (by rw [through10752,step11008])

private def state11264 : IntegerCarry := ⟨12084,-6450⟩

private theorem step11264 : IntegerCarry.advance stepPoint Base18.values 256 state11008 = state11264 := by
  decide +kernel

private theorem through11264 : IntegerCarry.advance stepPoint Base18.values 11264 beginState = state11264 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11008 256 beginState).trans
    (by rw [through11008,step11264])

private def state11520 : IntegerCarry := ⟨12340,-9823⟩

private theorem step11520 : IntegerCarry.advance stepPoint Base18.values 256 state11264 = state11520 := by
  decide +kernel

private theorem through11520 : IntegerCarry.advance stepPoint Base18.values 11520 beginState = state11520 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11264 256 beginState).trans
    (by rw [through11264,step11520])

private def state11776 : IntegerCarry := ⟨12596,-14871⟩

private theorem step11776 : IntegerCarry.advance stepPoint Base18.values 256 state11520 = state11776 := by
  decide +kernel

private theorem through11776 : IntegerCarry.advance stepPoint Base18.values 11776 beginState = state11776 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11520 256 beginState).trans
    (by rw [through11520,step11776])

private def state12032 : IntegerCarry := ⟨12852,-19817⟩

private theorem step12032 : IntegerCarry.advance stepPoint Base18.values 256 state11776 = state12032 := by
  decide +kernel

private theorem through12032 : IntegerCarry.advance stepPoint Base18.values 12032 beginState = state12032 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11776 256 beginState).trans
    (by rw [through11776,step12032])

private def state12288 : IntegerCarry := ⟨13108,-26424⟩

private theorem step12288 : IntegerCarry.advance stepPoint Base18.values 256 state12032 = state12288 := by
  decide +kernel

private theorem through12288 : IntegerCarry.advance stepPoint Base18.values 12288 beginState = state12288 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12032 256 beginState).trans
    (by rw [through12032,step12288])

private def state12544 : IntegerCarry := ⟨13364,-35291⟩

private theorem step12544 : IntegerCarry.advance stepPoint Base18.values 256 state12288 = state12544 := by
  decide +kernel

private theorem through12544 : IntegerCarry.advance stepPoint Base18.values 12544 beginState = state12544 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12288 256 beginState).trans
    (by rw [through12288,step12544])

private def state12800 : IntegerCarry := ⟨13620,-41677⟩

private theorem step12800 : IntegerCarry.advance stepPoint Base18.values 256 state12544 = state12800 := by
  decide +kernel

private theorem through12800 : IntegerCarry.advance stepPoint Base18.values 12800 beginState = state12800 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12544 256 beginState).trans
    (by rw [through12544,step12800])

private def state13056 : IntegerCarry := ⟨13876,-46342⟩

private theorem step13056 : IntegerCarry.advance stepPoint Base18.values 256 state12800 = state13056 := by
  decide +kernel

private theorem through13056 : IntegerCarry.advance stepPoint Base18.values 13056 beginState = state13056 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12800 256 beginState).trans
    (by rw [through12800,step13056])

private def state13312 : IntegerCarry := ⟨14132,-47425⟩

private theorem step13312 : IntegerCarry.advance stepPoint Base18.values 256 state13056 = state13312 := by
  decide +kernel

private theorem through13312 : IntegerCarry.advance stepPoint Base18.values 13312 beginState = state13312 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13056 256 beginState).trans
    (by rw [through13056,step13312])

private def state13568 : IntegerCarry := ⟨14388,-48238⟩

private theorem step13568 : IntegerCarry.advance stepPoint Base18.values 256 state13312 = state13568 := by
  decide +kernel

private theorem through13568 : IntegerCarry.advance stepPoint Base18.values 13568 beginState = state13568 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13312 256 beginState).trans
    (by rw [through13312,step13568])

private def state13824 : IntegerCarry := ⟨14644,-50130⟩

private theorem step13824 : IntegerCarry.advance stepPoint Base18.values 256 state13568 = state13824 := by
  decide +kernel

private theorem through13824 : IntegerCarry.advance stepPoint Base18.values 13824 beginState = state13824 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13568 256 beginState).trans
    (by rw [through13568,step13824])

private def state14080 : IntegerCarry := ⟨14904,-47505⟩

private theorem step14080 : IntegerCarry.advance stepPoint Base18.values 256 state13824 = state14080 := by
  decide +kernel

private theorem through14080 : IntegerCarry.advance stepPoint Base18.values 14080 beginState = state14080 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13824 256 beginState).trans
    (by rw [through13824,step14080])

private def state14336 : IntegerCarry := ⟨15174,-42944⟩

private theorem step14336 : IntegerCarry.advance stepPoint Base18.values 256 state14080 = state14336 := by
  decide +kernel

private theorem through14336 : IntegerCarry.advance stepPoint Base18.values 14336 beginState = state14336 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14080 256 beginState).trans
    (by rw [through14080,step14336])

private def state14592 : IntegerCarry := ⟨15453,-40050⟩

private theorem step14592 : IntegerCarry.advance stepPoint Base18.values 256 state14336 = state14592 := by
  decide +kernel

private theorem through14592 : IntegerCarry.advance stepPoint Base18.values 14592 beginState = state14592 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14336 256 beginState).trans
    (by rw [through14336,step14592])

private def state14848 : IntegerCarry := ⟨15743,-39673⟩

private theorem step14848 : IntegerCarry.advance stepPoint Base18.values 256 state14592 = state14848 := by
  decide +kernel

private theorem through14848 : IntegerCarry.advance stepPoint Base18.values 14848 beginState = state14848 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14592 256 beginState).trans
    (by rw [through14592,step14848])

private def state15104 : IntegerCarry := ⟨16044,-39468⟩

private theorem step15104 : IntegerCarry.advance stepPoint Base18.values 256 state14848 = state15104 := by
  decide +kernel

private theorem through15104 : IntegerCarry.advance stepPoint Base18.values 15104 beginState = state15104 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14848 256 beginState).trans
    (by rw [through14848,step15104])

private def state15360 : IntegerCarry := ⟨16357,-43253⟩

private theorem step15360 : IntegerCarry.advance stepPoint Base18.values 256 state15104 = state15360 := by
  decide +kernel

private theorem through15360 : IntegerCarry.advance stepPoint Base18.values 15360 beginState = state15360 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15104 256 beginState).trans
    (by rw [through15104,step15360])

private def state15616 : IntegerCarry := ⟨16683,-45524⟩

private theorem step15616 : IntegerCarry.advance stepPoint Base18.values 256 state15360 = state15616 := by
  decide +kernel

private theorem through15616 : IntegerCarry.advance stepPoint Base18.values 15616 beginState = state15616 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15360 256 beginState).trans
    (by rw [through15360,step15616])

private def state15872 : IntegerCarry := ⟨17021,-43281⟩

private theorem step15872 : IntegerCarry.advance stepPoint Base18.values 256 state15616 = state15872 := by
  decide +kernel

private theorem through15872 : IntegerCarry.advance stepPoint Base18.values 15872 beginState = state15872 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15616 256 beginState).trans
    (by rw [through15616,step15872])

private def state16128 : IntegerCarry := ⟨17374,-39914⟩

private theorem step16128 : IntegerCarry.advance stepPoint Base18.values 256 state15872 = state16128 := by
  decide +kernel

private theorem through16128 : IntegerCarry.advance stepPoint Base18.values 16128 beginState = state16128 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15872 256 beginState).trans
    (by rw [through15872,step16128])

private def state16384 : IntegerCarry := ⟨17741,-33285⟩

private theorem step16384 : IntegerCarry.advance stepPoint Base18.values 256 state16128 = state16384 := by
  decide +kernel

private theorem through16384 : IntegerCarry.advance stepPoint Base18.values 16384 beginState = state16384 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16128 256 beginState).trans
    (by rw [through16128,step16384])

private def state16640 : IntegerCarry := ⟨18124,-25043⟩

private theorem step16640 : IntegerCarry.advance stepPoint Base18.values 256 state16384 = state16640 := by
  decide +kernel

private theorem through16640 : IntegerCarry.advance stepPoint Base18.values 16640 beginState = state16640 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16384 256 beginState).trans
    (by rw [through16384,step16640])

private def state16896 : IntegerCarry := ⟨18524,-14446⟩

private theorem step16896 : IntegerCarry.advance stepPoint Base18.values 256 state16640 = state16896 := by
  decide +kernel

private theorem through16896 : IntegerCarry.advance stepPoint Base18.values 16896 beginState = state16896 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16640 256 beginState).trans
    (by rw [through16640,step16896])

private def state17152 : IntegerCarry := ⟨18943,-10094⟩

private theorem step17152 : IntegerCarry.advance stepPoint Base18.values 256 state16896 = state17152 := by
  decide +kernel

private theorem through17152 : IntegerCarry.advance stepPoint Base18.values 17152 beginState = state17152 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16896 256 beginState).trans
    (by rw [through16896,step17152])

private def state17408 : IntegerCarry := ⟨19380,-10461⟩

private theorem step17408 : IntegerCarry.advance stepPoint Base18.values 256 state17152 = state17408 := by
  decide +kernel

private theorem through17408 : IntegerCarry.advance stepPoint Base18.values 17408 beginState = state17408 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17152 256 beginState).trans
    (by rw [through17152,step17408])

private def state17664 : IntegerCarry := ⟨19839,-13653⟩

private theorem step17664 : IntegerCarry.advance stepPoint Base18.values 256 state17408 = state17664 := by
  decide +kernel

private theorem through17664 : IntegerCarry.advance stepPoint Base18.values 17664 beginState = state17664 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17408 256 beginState).trans
    (by rw [through17408,step17664])

private def state17920 : IntegerCarry := ⟨20319,-22640⟩

private theorem step17920 : IntegerCarry.advance stepPoint Base18.values 256 state17664 = state17920 := by
  decide +kernel

private theorem through17920 : IntegerCarry.advance stepPoint Base18.values 17920 beginState = state17920 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17664 256 beginState).trans
    (by rw [through17664,step17920])

private def state18176 : IntegerCarry := ⟨20824,-36027⟩

private theorem step18176 : IntegerCarry.advance stepPoint Base18.values 256 state17920 = state18176 := by
  decide +kernel

private theorem through18176 : IntegerCarry.advance stepPoint Base18.values 18176 beginState = state18176 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17920 256 beginState).trans
    (by rw [through17920,step18176])

private def state18432 : IntegerCarry := ⟨21354,-46515⟩

private theorem step18432 : IntegerCarry.advance stepPoint Base18.values 256 state18176 = state18432 := by
  decide +kernel

private theorem through18432 : IntegerCarry.advance stepPoint Base18.values 18432 beginState = state18432 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18176 256 beginState).trans
    (by rw [through18176,step18432])

private def state18688 : IntegerCarry := ⟨21911,-64880⟩

private theorem step18688 : IntegerCarry.advance stepPoint Base18.values 256 state18432 = state18688 := by
  decide +kernel

private theorem through18688 : IntegerCarry.advance stepPoint Base18.values 18688 beginState = state18688 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18432 256 beginState).trans
    (by rw [through18432,step18688])

private def state18944 : IntegerCarry := ⟨22499,-78966⟩

private theorem step18944 : IntegerCarry.advance stepPoint Base18.values 256 state18688 = state18944 := by
  decide +kernel

private theorem through18944 : IntegerCarry.advance stepPoint Base18.values 18944 beginState = state18944 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18688 256 beginState).trans
    (by rw [through18688,step18944])

private def state19200 : IntegerCarry := ⟨23119,-86091⟩

private theorem step19200 : IntegerCarry.advance stepPoint Base18.values 256 state18944 = state19200 := by
  decide +kernel

private theorem through19200 : IntegerCarry.advance stepPoint Base18.values 19200 beginState = state19200 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18944 256 beginState).trans
    (by rw [through18944,step19200])

private def state19456 : IntegerCarry := ⟨23774,-85334⟩

private theorem step19456 : IntegerCarry.advance stepPoint Base18.values 256 state19200 = state19456 := by
  decide +kernel

private theorem through19456 : IntegerCarry.advance stepPoint Base18.values 19456 beginState = state19456 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19200 256 beginState).trans
    (by rw [through19200,step19456])

private def state19712 : IntegerCarry := ⟨24468,-81325⟩

private theorem step19712 : IntegerCarry.advance stepPoint Base18.values 256 state19456 = state19712 := by
  decide +kernel

private theorem through19712 : IntegerCarry.advance stepPoint Base18.values 19712 beginState = state19712 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19456 256 beginState).trans
    (by rw [through19456,step19712])

private def state19968 : IntegerCarry := ⟨25203,-63482⟩

private theorem step19968 : IntegerCarry.advance stepPoint Base18.values 256 state19712 = state19968 := by
  decide +kernel

private theorem through19968 : IntegerCarry.advance stepPoint Base18.values 19968 beginState = state19968 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19712 256 beginState).trans
    (by rw [through19712,step19968])

private def state20224 : IntegerCarry := ⟨25983,-47181⟩

private theorem step20224 : IntegerCarry.advance stepPoint Base18.values 256 state19968 = state20224 := by
  decide +kernel

private theorem through20224 : IntegerCarry.advance stepPoint Base18.values 20224 beginState = state20224 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19968 256 beginState).trans
    (by rw [through19968,step20224])

private def state20480 : IntegerCarry := ⟨26814,-35274⟩

private theorem step20480 : IntegerCarry.advance stepPoint Base18.values 256 state20224 = state20480 := by
  decide +kernel

private theorem through20480 : IntegerCarry.advance stepPoint Base18.values 20480 beginState = state20480 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20224 256 beginState).trans
    (by rw [through20224,step20480])

private def state20736 : IntegerCarry := ⟨27699,-37090⟩

private theorem step20736 : IntegerCarry.advance stepPoint Base18.values 256 state20480 = state20736 := by
  decide +kernel

private theorem through20736 : IntegerCarry.advance stepPoint Base18.values 20736 beginState = state20736 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20480 256 beginState).trans
    (by rw [through20480,step20736])

private def state20992 : IntegerCarry := ⟨28645,-35183⟩

private theorem step20992 : IntegerCarry.advance stepPoint Base18.values 256 state20736 = state20992 := by
  decide +kernel

private theorem through20992 : IntegerCarry.advance stepPoint Base18.values 20992 beginState = state20992 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20736 256 beginState).trans
    (by rw [through20736,step20992])

private def state21248 : IntegerCarry := ⟨29658,-25222⟩

private theorem step21248 : IntegerCarry.advance stepPoint Base18.values 256 state20992 = state21248 := by
  decide +kernel

private theorem through21248 : IntegerCarry.advance stepPoint Base18.values 21248 beginState = state21248 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20992 256 beginState).trans
    (by rw [through20992,step21248])

private def state21504 : IntegerCarry := ⟨30745,-40200⟩

private theorem step21504 : IntegerCarry.advance stepPoint Base18.values 256 state21248 = state21504 := by
  decide +kernel

private theorem through21504 : IntegerCarry.advance stepPoint Base18.values 21504 beginState = state21504 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21248 256 beginState).trans
    (by rw [through21248,step21504])

private def state21760 : IntegerCarry := ⟨31914,-60149⟩

private theorem step21760 : IntegerCarry.advance stepPoint Base18.values 256 state21504 = state21760 := by
  decide +kernel

private theorem through21760 : IntegerCarry.advance stepPoint Base18.values 21760 beginState = state21760 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21504 256 beginState).trans
    (by rw [through21504,step21760])

private def state22016 : IntegerCarry := ⟨33177,-80104⟩

private theorem step22016 : IntegerCarry.advance stepPoint Base18.values 256 state21760 = state22016 := by
  decide +kernel

private theorem through22016 : IntegerCarry.advance stepPoint Base18.values 22016 beginState = state22016 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21760 256 beginState).trans
    (by rw [through21760,step22016])

private def state22272 : IntegerCarry := ⟨34543,-102004⟩

private theorem step22272 : IntegerCarry.advance stepPoint Base18.values 256 state22016 = state22272 := by
  decide +kernel

private theorem through22272 : IntegerCarry.advance stepPoint Base18.values 22272 beginState = state22272 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22016 256 beginState).trans
    (by rw [through22016,step22272])

private def state22528 : IntegerCarry := ⟨36026,-104484⟩

private theorem step22528 : IntegerCarry.advance stepPoint Base18.values 256 state22272 = state22528 := by
  decide +kernel

private theorem through22528 : IntegerCarry.advance stepPoint Base18.values 22528 beginState = state22528 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22272 256 beginState).trans
    (by rw [through22272,step22528])

private def state22784 : IntegerCarry := ⟨37643,-103280⟩

private theorem step22784 : IntegerCarry.advance stepPoint Base18.values 256 state22528 = state22784 := by
  decide +kernel

private theorem through22784 : IntegerCarry.advance stepPoint Base18.values 22784 beginState = state22784 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22528 256 beginState).trans
    (by rw [through22528,step22784])

private def state23040 : IntegerCarry := ⟨39411,-87039⟩

private theorem step23040 : IntegerCarry.advance stepPoint Base18.values 256 state22784 = state23040 := by
  decide +kernel

private theorem through23040 : IntegerCarry.advance stepPoint Base18.values 23040 beginState = state23040 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22784 256 beginState).trans
    (by rw [through22784,step23040])

private def state23296 : IntegerCarry := ⟨41354,-80383⟩

private theorem step23296 : IntegerCarry.advance stepPoint Base18.values 256 state23040 = state23296 := by
  decide +kernel

private theorem through23296 : IntegerCarry.advance stepPoint Base18.values 23296 beginState = state23296 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23040 256 beginState).trans
    (by rw [through23040,step23296])

private def state23552 : IntegerCarry := ⟨43498,-78963⟩

private theorem step23552 : IntegerCarry.advance stepPoint Base18.values 256 state23296 = state23552 := by
  decide +kernel

private theorem through23552 : IntegerCarry.advance stepPoint Base18.values 23552 beginState = state23552 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23296 256 beginState).trans
    (by rw [through23296,step23552])

private def state23808 : IntegerCarry := ⟨45877,-56756⟩

private theorem step23808 : IntegerCarry.advance stepPoint Base18.values 256 state23552 = state23808 := by
  decide +kernel

private theorem through23808 : IntegerCarry.advance stepPoint Base18.values 23808 beginState = state23808 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23552 256 beginState).trans
    (by rw [through23552,step23808])

private def state24064 : IntegerCarry := ⟨48531,-68288⟩

private theorem step24064 : IntegerCarry.advance stepPoint Base18.values 256 state23808 = state24064 := by
  decide +kernel

private theorem through24064 : IntegerCarry.advance stepPoint Base18.values 24064 beginState = state24064 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23808 256 beginState).trans
    (by rw [through23808,step24064])

private def state24320 : IntegerCarry := ⟨51511,-100132⟩

private theorem step24320 : IntegerCarry.advance stepPoint Base18.values 256 state24064 = state24320 := by
  decide +kernel

private theorem through24320 : IntegerCarry.advance stepPoint Base18.values 24320 beginState = state24320 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24064 256 beginState).trans
    (by rw [through24064,step24320])

private def state24576 : IntegerCarry := ⟨54881,-146163⟩

private theorem step24576 : IntegerCarry.advance stepPoint Base18.values 256 state24320 = state24576 := by
  decide +kernel

private theorem through24576 : IntegerCarry.advance stepPoint Base18.values 24576 beginState = state24576 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24320 256 beginState).trans
    (by rw [through24320,step24576])

private def state24832 : IntegerCarry := ⟨58723,-175258⟩

private theorem step24832 : IntegerCarry.advance stepPoint Base18.values 256 state24576 = state24832 := by
  decide +kernel

private theorem through24832 : IntegerCarry.advance stepPoint Base18.values 24832 beginState = state24832 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24576 256 beginState).trans
    (by rw [through24576,step24832])

private def state25088 : IntegerCarry := ⟨63143,-143684⟩

private theorem step25088 : IntegerCarry.advance stepPoint Base18.values 256 state24832 = state25088 := by
  decide +kernel

private theorem through25088 : IntegerCarry.advance stepPoint Base18.values 25088 beginState = state25088 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24832 256 beginState).trans
    (by rw [through24832,step25088])

private def state25344 : IntegerCarry := ⟨68283,-70077⟩

private theorem step25344 : IntegerCarry.advance stepPoint Base18.values 256 state25088 = state25344 := by
  decide +kernel

private theorem through25344 : IntegerCarry.advance stepPoint Base18.values 25344 beginState = state25344 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25088 256 beginState).trans
    (by rw [through25088,step25344])

private def state25600 : IntegerCarry := ⟨74334,-116607⟩

private theorem step25600 : IntegerCarry.advance stepPoint Base18.values 256 state25344 = state25600 := by
  decide +kernel

private theorem through25600 : IntegerCarry.advance stepPoint Base18.values 25600 beginState = state25600 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25344 256 beginState).trans
    (by rw [through25344,step25600])

private def state25856 : IntegerCarry := ⟨81561,-194624⟩

private theorem step25856 : IntegerCarry.advance stepPoint Base18.values 256 state25600 = state25856 := by
  decide +kernel

private theorem through25856 : IntegerCarry.advance stepPoint Base18.values 25856 beginState = state25856 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25600 256 beginState).trans
    (by rw [through25600,step25856])

private def state26112 : IntegerCarry := ⟨90345,-230426⟩

private theorem step26112 : IntegerCarry.advance stepPoint Base18.values 256 state25856 = state26112 := by
  decide +kernel

private theorem through26112 : IntegerCarry.advance stepPoint Base18.values 26112 beginState = state26112 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25856 256 beginState).trans
    (by rw [through25856,step26112])

private def state26368 : IntegerCarry := ⟨101249,-200868⟩

private theorem step26368 : IntegerCarry.advance stepPoint Base18.values 256 state26112 = state26368 := by
  decide +kernel

private theorem through26368 : IntegerCarry.advance stepPoint Base18.values 26368 beginState = state26368 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26112 256 beginState).trans
    (by rw [through26112,step26368])

private def state26624 : IntegerCarry := ⟨115147,-178741⟩

private theorem step26624 : IntegerCarry.advance stepPoint Base18.values 256 state26368 = state26624 := by
  decide +kernel

private theorem through26624 : IntegerCarry.advance stepPoint Base18.values 26624 beginState = state26624 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26368 256 beginState).trans
    (by rw [through26368,step26624])

private def state26880 : IntegerCarry := ⟨133467,-340652⟩

private theorem step26880 : IntegerCarry.advance stepPoint Base18.values 256 state26624 = state26880 := by
  decide +kernel

private theorem through26880 : IntegerCarry.advance stepPoint Base18.values 26880 beginState = state26880 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26624 256 beginState).trans
    (by rw [through26624,step26880])

private def state27136 : IntegerCarry := ⟨158721,-272081⟩

private theorem step27136 : IntegerCarry.advance stepPoint Base18.values 256 state26880 = state27136 := by
  decide +kernel

private theorem through27136 : IntegerCarry.advance stepPoint Base18.values 27136 beginState = state27136 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26880 256 beginState).trans
    (by rw [through26880,step27136])

private def state27392 : IntegerCarry := ⟨195760,-429263⟩

private theorem step27392 : IntegerCarry.advance stepPoint Base18.values 256 state27136 = state27392 := by
  decide +kernel

private theorem through27392 : IntegerCarry.advance stepPoint Base18.values 27392 beginState = state27392 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27136 256 beginState).trans
    (by rw [through27136,step27392])

private def state27648 : IntegerCarry := ⟨255349,-476162⟩

private theorem step27648 : IntegerCarry.advance stepPoint Base18.values 256 state27392 = state27648 := by
  decide +kernel

private theorem through27648 : IntegerCarry.advance stepPoint Base18.values 27648 beginState = state27648 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27392 256 beginState).trans
    (by rw [through27392,step27648])

private def state27904 : IntegerCarry := ⟨367092,-793886⟩

private theorem step27904 : IntegerCarry.advance stepPoint Base18.values 256 state27648 = state27904 := by
  decide +kernel

private theorem through27904 : IntegerCarry.advance stepPoint Base18.values 27904 beginState = state27904 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27648 256 beginState).trans
    (by rw [through27648,step27904])

private def state28160 : IntegerCarry := ⟨652731,-1148247⟩

private theorem step28160 : IntegerCarry.advance stepPoint Base18.values 256 state27904 = state28160 := by
  decide +kernel

private theorem through28160 : IntegerCarry.advance stepPoint Base18.values 28160 beginState = state28160 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27904 256 beginState).trans
    (by rw [through27904,step28160])

private def state28416 : IntegerCarry := ⟨2941759,-6124623⟩

private theorem step28416 : IntegerCarry.advance stepPoint Base18.values 256 state28160 = state28416 := by
  decide +kernel

private theorem through28416 : IntegerCarry.advance stepPoint Base18.values 28416 beginState = state28416 :=
  (IntegerCarry.advance_add stepPoint Base18.values 28160 256 beginState).trans
    (by rw [through28160,step28416])

private def state28488 : IntegerCarry := ⟨214748365,-2274⟩

private theorem step28488 : IntegerCarry.advance stepPoint Base18.values 72 state28416 = state28488 := by
  decide +kernel

private theorem through28488 : IntegerCarry.advance stepPoint Base18.values 28488 beginState = state28488 :=
  (IntegerCarry.advance_add stepPoint Base18.values 28416 72 beginState).trans
    (by rw [through28416,step28488])

theorem excluded5 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 5 = state28488.value :=
  excluded_of_chunks (rounds:=28488) (by decide) through28488 (by decide)

end term5

private def cacheWords : ℕ → ℤ
  | 5 => -2274
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 5≤k) (hi : k≤6) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term5.excluded5
  · exact ((by decide +kernel : ¬IsPrimePow 6) power).elim

private def cachedStep := cutSmallCached point cap 5 6 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=5) (last:=6)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small6 : PsiCarry := cutState% cachedStep, 2, small4

private theorem checked : walk cachedStep 2 small4 = small6 := by
  decide +kernel

theorem smallCorrect6 : SmallCorrect point cap small6 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 2 smallCorrect4
  rwa [checked] at exactState

#print axioms smallCorrect6

end OppermannP2.MobiusChebyshev.Anchor30.Cut
