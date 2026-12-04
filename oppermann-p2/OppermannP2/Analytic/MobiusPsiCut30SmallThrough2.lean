import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough1

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term2

private def stepPoint : ℕ := point/2
private def beginState : IntegerCarry := ⟨cutAt point cap/2+1,0⟩

private def state256 : IntegerCarry := ⟨2304,-7184⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨2560,-21936⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨2816,-19303⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨3072,-5048⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨3328,8144⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨3584,-8686⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨3840,-25811⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨4096,-35559⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2304 : IntegerCarry := ⟨4352,-29264⟩

private theorem step2304 : IntegerCarry.advance stepPoint Base18.values 256 state2048 = state2304 := by
  decide +kernel

private theorem through2304 : IntegerCarry.advance stepPoint Base18.values 2304 beginState = state2304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 256 beginState).trans
    (by rw [through2048,step2304])

private def state2560 : IntegerCarry := ⟨4608,-7336⟩

private theorem step2560 : IntegerCarry.advance stepPoint Base18.values 256 state2304 = state2560 := by
  decide +kernel

private theorem through2560 : IntegerCarry.advance stepPoint Base18.values 2560 beginState = state2560 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2304 256 beginState).trans
    (by rw [through2304,step2560])

private def state2816 : IntegerCarry := ⟨4864,7081⟩

private theorem step2816 : IntegerCarry.advance stepPoint Base18.values 256 state2560 = state2816 := by
  decide +kernel

private theorem through2816 : IntegerCarry.advance stepPoint Base18.values 2816 beginState = state2816 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2560 256 beginState).trans
    (by rw [through2560,step2816])

private def state3072 : IntegerCarry := ⟨5120,4301⟩

private theorem step3072 : IntegerCarry.advance stepPoint Base18.values 256 state2816 = state3072 := by
  decide +kernel

private theorem through3072 : IntegerCarry.advance stepPoint Base18.values 3072 beginState = state3072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2816 256 beginState).trans
    (by rw [through2816,step3072])

private def state3328 : IntegerCarry := ⟨5376,-2185⟩

private theorem step3328 : IntegerCarry.advance stepPoint Base18.values 256 state3072 = state3328 := by
  decide +kernel

private theorem through3328 : IntegerCarry.advance stepPoint Base18.values 3328 beginState = state3328 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3072 256 beginState).trans
    (by rw [through3072,step3328])

private def state3584 : IntegerCarry := ⟨5632,-24903⟩

private theorem step3584 : IntegerCarry.advance stepPoint Base18.values 256 state3328 = state3584 := by
  decide +kernel

private theorem through3584 : IntegerCarry.advance stepPoint Base18.values 3584 beginState = state3584 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3328 256 beginState).trans
    (by rw [through3328,step3584])

private def state3840 : IntegerCarry := ⟨5888,-36858⟩

private theorem step3840 : IntegerCarry.advance stepPoint Base18.values 256 state3584 = state3840 := by
  decide +kernel

private theorem through3840 : IntegerCarry.advance stepPoint Base18.values 3840 beginState = state3840 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3584 256 beginState).trans
    (by rw [through3584,step3840])

private def state4096 : IntegerCarry := ⟨6144,-31339⟩

private theorem step4096 : IntegerCarry.advance stepPoint Base18.values 256 state3840 = state4096 := by
  decide +kernel

private theorem through4096 : IntegerCarry.advance stepPoint Base18.values 4096 beginState = state4096 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3840 256 beginState).trans
    (by rw [through3840,step4096])

private def state4352 : IntegerCarry := ⟨6400,-24526⟩

private theorem step4352 : IntegerCarry.advance stepPoint Base18.values 256 state4096 = state4352 := by
  decide +kernel

private theorem through4352 : IntegerCarry.advance stepPoint Base18.values 4352 beginState = state4352 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4096 256 beginState).trans
    (by rw [through4096,step4352])

private def state4608 : IntegerCarry := ⟨6656,-31971⟩

private theorem step4608 : IntegerCarry.advance stepPoint Base18.values 256 state4352 = state4608 := by
  decide +kernel

private theorem through4608 : IntegerCarry.advance stepPoint Base18.values 4608 beginState = state4608 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4352 256 beginState).trans
    (by rw [through4352,step4608])

private def state4864 : IntegerCarry := ⟨6912,-30442⟩

private theorem step4864 : IntegerCarry.advance stepPoint Base18.values 256 state4608 = state4864 := by
  decide +kernel

private theorem through4864 : IntegerCarry.advance stepPoint Base18.values 4864 beginState = state4864 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4608 256 beginState).trans
    (by rw [through4608,step4864])

private def state5120 : IntegerCarry := ⟨7168,-27608⟩

private theorem step5120 : IntegerCarry.advance stepPoint Base18.values 256 state4864 = state5120 := by
  decide +kernel

private theorem through5120 : IntegerCarry.advance stepPoint Base18.values 5120 beginState = state5120 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4864 256 beginState).trans
    (by rw [through4864,step5120])

private def state5376 : IntegerCarry := ⟨7424,-17709⟩

private theorem step5376 : IntegerCarry.advance stepPoint Base18.values 256 state5120 = state5376 := by
  decide +kernel

private theorem through5376 : IntegerCarry.advance stepPoint Base18.values 5376 beginState = state5376 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5120 256 beginState).trans
    (by rw [through5120,step5376])

private def state5632 : IntegerCarry := ⟨7680,-6151⟩

private theorem step5632 : IntegerCarry.advance stepPoint Base18.values 256 state5376 = state5632 := by
  decide +kernel

private theorem through5632 : IntegerCarry.advance stepPoint Base18.values 5632 beginState = state5632 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5376 256 beginState).trans
    (by rw [through5376,step5632])

private def state5888 : IntegerCarry := ⟨7936,6960⟩

private theorem step5888 : IntegerCarry.advance stepPoint Base18.values 256 state5632 = state5888 := by
  decide +kernel

private theorem through5888 : IntegerCarry.advance stepPoint Base18.values 5888 beginState = state5888 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5632 256 beginState).trans
    (by rw [through5632,step5888])

private def state6144 : IntegerCarry := ⟨8192,13026⟩

private theorem step6144 : IntegerCarry.advance stepPoint Base18.values 256 state5888 = state6144 := by
  decide +kernel

private theorem through6144 : IntegerCarry.advance stepPoint Base18.values 6144 beginState = state6144 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5888 256 beginState).trans
    (by rw [through5888,step6144])

private def state6400 : IntegerCarry := ⟨8448,5638⟩

private theorem step6400 : IntegerCarry.advance stepPoint Base18.values 256 state6144 = state6400 := by
  decide +kernel

private theorem through6400 : IntegerCarry.advance stepPoint Base18.values 6400 beginState = state6400 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6144 256 beginState).trans
    (by rw [through6144,step6400])

private def state6656 : IntegerCarry := ⟨8704,-7268⟩

private theorem step6656 : IntegerCarry.advance stepPoint Base18.values 256 state6400 = state6656 := by
  decide +kernel

private theorem through6656 : IntegerCarry.advance stepPoint Base18.values 6656 beginState = state6656 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6400 256 beginState).trans
    (by rw [through6400,step6656])

private def state6912 : IntegerCarry := ⟨8960,-25500⟩

private theorem step6912 : IntegerCarry.advance stepPoint Base18.values 256 state6656 = state6912 := by
  decide +kernel

private theorem through6912 : IntegerCarry.advance stepPoint Base18.values 6912 beginState = state6912 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6656 256 beginState).trans
    (by rw [through6656,step6912])

private def state7168 : IntegerCarry := ⟨9216,-46832⟩

private theorem step7168 : IntegerCarry.advance stepPoint Base18.values 256 state6912 = state7168 := by
  decide +kernel

private theorem through7168 : IntegerCarry.advance stepPoint Base18.values 7168 beginState = state7168 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6912 256 beginState).trans
    (by rw [through6912,step7168])

private def state7424 : IntegerCarry := ⟨9472,-61773⟩

private theorem step7424 : IntegerCarry.advance stepPoint Base18.values 256 state7168 = state7424 := by
  decide +kernel

private theorem through7424 : IntegerCarry.advance stepPoint Base18.values 7424 beginState = state7424 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7168 256 beginState).trans
    (by rw [through7168,step7424])

private def state7680 : IntegerCarry := ⟨9728,-60352⟩

private theorem step7680 : IntegerCarry.advance stepPoint Base18.values 256 state7424 = state7680 := by
  decide +kernel

private theorem through7680 : IntegerCarry.advance stepPoint Base18.values 7680 beginState = state7680 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7424 256 beginState).trans
    (by rw [through7424,step7680])

private def state7936 : IntegerCarry := ⟨9984,-56085⟩

private theorem step7936 : IntegerCarry.advance stepPoint Base18.values 256 state7680 = state7936 := by
  decide +kernel

private theorem through7936 : IntegerCarry.advance stepPoint Base18.values 7936 beginState = state7936 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7680 256 beginState).trans
    (by rw [through7680,step7936])

private def state8192 : IntegerCarry := ⟨10240,-52324⟩

private theorem step8192 : IntegerCarry.advance stepPoint Base18.values 256 state7936 = state8192 := by
  decide +kernel

private theorem through8192 : IntegerCarry.advance stepPoint Base18.values 8192 beginState = state8192 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7936 256 beginState).trans
    (by rw [through7936,step8192])

private def state8448 : IntegerCarry := ⟨10496,-47957⟩

private theorem step8448 : IntegerCarry.advance stepPoint Base18.values 256 state8192 = state8448 := by
  decide +kernel

private theorem through8448 : IntegerCarry.advance stepPoint Base18.values 8448 beginState = state8448 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8192 256 beginState).trans
    (by rw [through8192,step8448])

private def state8704 : IntegerCarry := ⟨10752,-43997⟩

private theorem step8704 : IntegerCarry.advance stepPoint Base18.values 256 state8448 = state8704 := by
  decide +kernel

private theorem through8704 : IntegerCarry.advance stepPoint Base18.values 8704 beginState = state8704 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8448 256 beginState).trans
    (by rw [through8448,step8704])

private def state8960 : IntegerCarry := ⟨11008,-28838⟩

private theorem step8960 : IntegerCarry.advance stepPoint Base18.values 256 state8704 = state8960 := by
  decide +kernel

private theorem through8960 : IntegerCarry.advance stepPoint Base18.values 8960 beginState = state8960 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8704 256 beginState).trans
    (by rw [through8704,step8960])

private def state9216 : IntegerCarry := ⟨11264,-9986⟩

private theorem step9216 : IntegerCarry.advance stepPoint Base18.values 256 state8960 = state9216 := by
  decide +kernel

private theorem through9216 : IntegerCarry.advance stepPoint Base18.values 9216 beginState = state9216 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8960 256 beginState).trans
    (by rw [through8960,step9216])

private def state9472 : IntegerCarry := ⟨11520,2634⟩

private theorem step9472 : IntegerCarry.advance stepPoint Base18.values 256 state9216 = state9472 := by
  decide +kernel

private theorem through9472 : IntegerCarry.advance stepPoint Base18.values 9472 beginState = state9472 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9216 256 beginState).trans
    (by rw [through9216,step9472])

private def state9728 : IntegerCarry := ⟨11776,9017⟩

private theorem step9728 : IntegerCarry.advance stepPoint Base18.values 256 state9472 = state9728 := by
  decide +kernel

private theorem through9728 : IntegerCarry.advance stepPoint Base18.values 9728 beginState = state9728 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9472 256 beginState).trans
    (by rw [through9472,step9728])

private def state9984 : IntegerCarry := ⟨12032,8962⟩

private theorem step9984 : IntegerCarry.advance stepPoint Base18.values 256 state9728 = state9984 := by
  decide +kernel

private theorem through9984 : IntegerCarry.advance stepPoint Base18.values 9984 beginState = state9984 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9728 256 beginState).trans
    (by rw [through9728,step9984])

private def state10240 : IntegerCarry := ⟨12288,6147⟩

private theorem step10240 : IntegerCarry.advance stepPoint Base18.values 256 state9984 = state10240 := by
  decide +kernel

private theorem through10240 : IntegerCarry.advance stepPoint Base18.values 10240 beginState = state10240 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9984 256 beginState).trans
    (by rw [through9984,step10240])

private def state10496 : IntegerCarry := ⟨12544,-8144⟩

private theorem step10496 : IntegerCarry.advance stepPoint Base18.values 256 state10240 = state10496 := by
  decide +kernel

private theorem through10496 : IntegerCarry.advance stepPoint Base18.values 10496 beginState = state10496 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10240 256 beginState).trans
    (by rw [through10240,step10496])

private def state10752 : IntegerCarry := ⟨12800,-22138⟩

private theorem step10752 : IntegerCarry.advance stepPoint Base18.values 256 state10496 = state10752 := by
  decide +kernel

private theorem through10752 : IntegerCarry.advance stepPoint Base18.values 10752 beginState = state10752 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10496 256 beginState).trans
    (by rw [through10496,step10752])

private def state11008 : IntegerCarry := ⟨13056,-25741⟩

private theorem step11008 : IntegerCarry.advance stepPoint Base18.values 256 state10752 = state11008 := by
  decide +kernel

private theorem through11008 : IntegerCarry.advance stepPoint Base18.values 11008 beginState = state11008 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10752 256 beginState).trans
    (by rw [through10752,step11008])

private def state11264 : IntegerCarry := ⟨13312,-26960⟩

private theorem step11264 : IntegerCarry.advance stepPoint Base18.values 256 state11008 = state11264 := by
  decide +kernel

private theorem through11264 : IntegerCarry.advance stepPoint Base18.values 11264 beginState = state11264 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11008 256 beginState).trans
    (by rw [through11008,step11264])

private def state11520 : IntegerCarry := ⟨13568,-29679⟩

private theorem step11520 : IntegerCarry.advance stepPoint Base18.values 256 state11264 = state11520 := by
  decide +kernel

private theorem through11520 : IntegerCarry.advance stepPoint Base18.values 11520 beginState = state11520 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11264 256 beginState).trans
    (by rw [through11264,step11520])

private def state11776 : IntegerCarry := ⟨13824,-33327⟩

private theorem step11776 : IntegerCarry.advance stepPoint Base18.values 256 state11520 = state11776 := by
  decide +kernel

private theorem through11776 : IntegerCarry.advance stepPoint Base18.values 11776 beginState = state11776 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11520 256 beginState).trans
    (by rw [through11520,step11776])

private def state12032 : IntegerCarry := ⟨14080,-39559⟩

private theorem step12032 : IntegerCarry.advance stepPoint Base18.values 256 state11776 = state12032 := by
  decide +kernel

private theorem through12032 : IntegerCarry.advance stepPoint Base18.values 12032 beginState = state12032 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11776 256 beginState).trans
    (by rw [through11776,step12032])

private def state12288 : IntegerCarry := ⟨14336,-48044⟩

private theorem step12288 : IntegerCarry.advance stepPoint Base18.values 256 state12032 = state12288 := by
  decide +kernel

private theorem through12288 : IntegerCarry.advance stepPoint Base18.values 12288 beginState = state12288 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12032 256 beginState).trans
    (by rw [through12032,step12288])

private def state12544 : IntegerCarry := ⟨14592,-52478⟩

private theorem step12544 : IntegerCarry.advance stepPoint Base18.values 256 state12288 = state12544 := by
  decide +kernel

private theorem through12544 : IntegerCarry.advance stepPoint Base18.values 12544 beginState = state12544 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12288 256 beginState).trans
    (by rw [through12288,step12544])

private def state12800 : IntegerCarry := ⟨14848,-53275⟩

private theorem step12800 : IntegerCarry.advance stepPoint Base18.values 256 state12544 = state12800 := by
  decide +kernel

private theorem through12800 : IntegerCarry.advance stepPoint Base18.values 12800 beginState = state12800 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12544 256 beginState).trans
    (by rw [through12544,step12800])

private def state13056 : IntegerCarry := ⟨15104,-56815⟩

private theorem step13056 : IntegerCarry.advance stepPoint Base18.values 256 state12800 = state13056 := by
  decide +kernel

private theorem through13056 : IntegerCarry.advance stepPoint Base18.values 13056 beginState = state13056 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12800 256 beginState).trans
    (by rw [through12800,step13056])

private def state13312 : IntegerCarry := ⟨15360,-61717⟩

private theorem step13312 : IntegerCarry.advance stepPoint Base18.values 256 state13056 = state13312 := by
  decide +kernel

private theorem through13312 : IntegerCarry.advance stepPoint Base18.values 13312 beginState = state13312 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13056 256 beginState).trans
    (by rw [through13056,step13312])

private def state13568 : IntegerCarry := ⟨15616,-69023⟩

private theorem step13568 : IntegerCarry.advance stepPoint Base18.values 256 state13312 = state13568 := by
  decide +kernel

private theorem through13568 : IntegerCarry.advance stepPoint Base18.values 13568 beginState = state13568 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13312 256 beginState).trans
    (by rw [through13312,step13568])

private def state13824 : IntegerCarry := ⟨15872,-75225⟩

private theorem step13824 : IntegerCarry.advance stepPoint Base18.values 256 state13568 = state13824 := by
  decide +kernel

private theorem through13824 : IntegerCarry.advance stepPoint Base18.values 13824 beginState = state13824 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13568 256 beginState).trans
    (by rw [through13568,step13824])

private def state14080 : IntegerCarry := ⟨16128,-77570⟩

private theorem step14080 : IntegerCarry.advance stepPoint Base18.values 256 state13824 = state14080 := by
  decide +kernel

private theorem through14080 : IntegerCarry.advance stepPoint Base18.values 14080 beginState = state14080 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13824 256 beginState).trans
    (by rw [through13824,step14080])

private def state14336 : IntegerCarry := ⟨16384,-74260⟩

private theorem step14336 : IntegerCarry.advance stepPoint Base18.values 256 state14080 = state14336 := by
  decide +kernel

private theorem through14336 : IntegerCarry.advance stepPoint Base18.values 14336 beginState = state14336 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14080 256 beginState).trans
    (by rw [through14080,step14336])

private def state14592 : IntegerCarry := ⟨16640,-65227⟩

private theorem step14592 : IntegerCarry.advance stepPoint Base18.values 256 state14336 = state14592 := by
  decide +kernel

private theorem through14592 : IntegerCarry.advance stepPoint Base18.values 14592 beginState = state14592 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14336 256 beginState).trans
    (by rw [through14336,step14592])

private def state14848 : IntegerCarry := ⟨16896,-50251⟩

private theorem step14848 : IntegerCarry.advance stepPoint Base18.values 256 state14592 = state14848 := by
  decide +kernel

private theorem through14848 : IntegerCarry.advance stepPoint Base18.values 14848 beginState = state14848 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14592 256 beginState).trans
    (by rw [through14592,step14848])

private def state15104 : IntegerCarry := ⟨17152,-38705⟩

private theorem step15104 : IntegerCarry.advance stepPoint Base18.values 256 state14848 = state15104 := by
  decide +kernel

private theorem through15104 : IntegerCarry.advance stepPoint Base18.values 15104 beginState = state15104 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14848 256 beginState).trans
    (by rw [through14848,step15104])

private def state15360 : IntegerCarry := ⟨17408,-27898⟩

private theorem step15360 : IntegerCarry.advance stepPoint Base18.values 256 state15104 = state15360 := by
  decide +kernel

private theorem through15360 : IntegerCarry.advance stepPoint Base18.values 15360 beginState = state15360 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15104 256 beginState).trans
    (by rw [through15104,step15360])

private def state15616 : IntegerCarry := ⟨17664,-19868⟩

private theorem step15616 : IntegerCarry.advance stepPoint Base18.values 256 state15360 = state15616 := by
  decide +kernel

private theorem through15616 : IntegerCarry.advance stepPoint Base18.values 15616 beginState = state15616 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15360 256 beginState).trans
    (by rw [through15360,step15616])

private def state15872 : IntegerCarry := ⟨17920,-17202⟩

private theorem step15872 : IntegerCarry.advance stepPoint Base18.values 256 state15616 = state15872 := by
  decide +kernel

private theorem through15872 : IntegerCarry.advance stepPoint Base18.values 15872 beginState = state15872 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15616 256 beginState).trans
    (by rw [through15616,step15872])

private def state16128 : IntegerCarry := ⟨18176,-11722⟩

private theorem step16128 : IntegerCarry.advance stepPoint Base18.values 256 state15872 = state16128 := by
  decide +kernel

private theorem through16128 : IntegerCarry.advance stepPoint Base18.values 16128 beginState = state16128 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15872 256 beginState).trans
    (by rw [through15872,step16128])

private def state16384 : IntegerCarry := ⟨18432,-13037⟩

private theorem step16384 : IntegerCarry.advance stepPoint Base18.values 256 state16128 = state16384 := by
  decide +kernel

private theorem through16384 : IntegerCarry.advance stepPoint Base18.values 16384 beginState = state16384 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16128 256 beginState).trans
    (by rw [through16128,step16384])

private def state16640 : IntegerCarry := ⟨18688,-18176⟩

private theorem step16640 : IntegerCarry.advance stepPoint Base18.values 256 state16384 = state16640 := by
  decide +kernel

private theorem through16640 : IntegerCarry.advance stepPoint Base18.values 16640 beginState = state16640 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16384 256 beginState).trans
    (by rw [through16384,step16640])

private def state16896 : IntegerCarry := ⟨18944,-18016⟩

private theorem step16896 : IntegerCarry.advance stepPoint Base18.values 256 state16640 = state16896 := by
  decide +kernel

private theorem through16896 : IntegerCarry.advance stepPoint Base18.values 16896 beginState = state16896 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16640 256 beginState).trans
    (by rw [through16640,step16896])

private def state17152 : IntegerCarry := ⟨19200,-18088⟩

private theorem step17152 : IntegerCarry.advance stepPoint Base18.values 256 state16896 = state17152 := by
  decide +kernel

private theorem through17152 : IntegerCarry.advance stepPoint Base18.values 17152 beginState = state17152 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16896 256 beginState).trans
    (by rw [through16896,step17152])

private def state17408 : IntegerCarry := ⟨19456,-14787⟩

private theorem step17408 : IntegerCarry.advance stepPoint Base18.values 256 state17152 = state17408 := by
  decide +kernel

private theorem through17408 : IntegerCarry.advance stepPoint Base18.values 17408 beginState = state17408 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17152 256 beginState).trans
    (by rw [through17152,step17408])

private def state17664 : IntegerCarry := ⟨19712,-14637⟩

private theorem step17664 : IntegerCarry.advance stepPoint Base18.values 256 state17408 = state17664 := by
  decide +kernel

private theorem through17664 : IntegerCarry.advance stepPoint Base18.values 17664 beginState = state17664 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17408 256 beginState).trans
    (by rw [through17408,step17664])

private def state17920 : IntegerCarry := ⟨19968,-18094⟩

private theorem step17920 : IntegerCarry.advance stepPoint Base18.values 256 state17664 = state17920 := by
  decide +kernel

private theorem through17920 : IntegerCarry.advance stepPoint Base18.values 17920 beginState = state17920 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17664 256 beginState).trans
    (by rw [through17664,step17920])

private def state18176 : IntegerCarry := ⟨20224,-17966⟩

private theorem step18176 : IntegerCarry.advance stepPoint Base18.values 256 state17920 = state18176 := by
  decide +kernel

private theorem through18176 : IntegerCarry.advance stepPoint Base18.values 18176 beginState = state18176 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17920 256 beginState).trans
    (by rw [through17920,step18176])

private def state18432 : IntegerCarry := ⟨20480,-16848⟩

private theorem step18432 : IntegerCarry.advance stepPoint Base18.values 256 state18176 = state18432 := by
  decide +kernel

private theorem through18432 : IntegerCarry.advance stepPoint Base18.values 18432 beginState = state18432 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18176 256 beginState).trans
    (by rw [through18176,step18432])

private def state18688 : IntegerCarry := ⟨20736,-17172⟩

private theorem step18688 : IntegerCarry.advance stepPoint Base18.values 256 state18432 = state18688 := by
  decide +kernel

private theorem through18688 : IntegerCarry.advance stepPoint Base18.values 18688 beginState = state18688 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18432 256 beginState).trans
    (by rw [through18432,step18688])

private def state18944 : IntegerCarry := ⟨20992,-20161⟩

private theorem step18944 : IntegerCarry.advance stepPoint Base18.values 256 state18688 = state18944 := by
  decide +kernel

private theorem through18944 : IntegerCarry.advance stepPoint Base18.values 18944 beginState = state18944 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18688 256 beginState).trans
    (by rw [through18688,step18944])

private def state19200 : IntegerCarry := ⟨21248,-21043⟩

private theorem step19200 : IntegerCarry.advance stepPoint Base18.values 256 state18944 = state19200 := by
  decide +kernel

private theorem through19200 : IntegerCarry.advance stepPoint Base18.values 19200 beginState = state19200 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18944 256 beginState).trans
    (by rw [through18944,step19200])

private def state19456 : IntegerCarry := ⟨21504,-23841⟩

private theorem step19456 : IntegerCarry.advance stepPoint Base18.values 256 state19200 = state19456 := by
  decide +kernel

private theorem through19456 : IntegerCarry.advance stepPoint Base18.values 19456 beginState = state19456 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19200 256 beginState).trans
    (by rw [through19200,step19456])

private def state19712 : IntegerCarry := ⟨21760,-31390⟩

private theorem step19712 : IntegerCarry.advance stepPoint Base18.values 256 state19456 = state19712 := by
  decide +kernel

private theorem through19712 : IntegerCarry.advance stepPoint Base18.values 19712 beginState = state19712 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19456 256 beginState).trans
    (by rw [through19456,step19712])

private def state19968 : IntegerCarry := ⟨22016,-44893⟩

private theorem step19968 : IntegerCarry.advance stepPoint Base18.values 256 state19712 = state19968 := by
  decide +kernel

private theorem through19968 : IntegerCarry.advance stepPoint Base18.values 19968 beginState = state19968 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19712 256 beginState).trans
    (by rw [through19712,step19968])

private def state20224 : IntegerCarry := ⟨22272,-60664⟩

private theorem step20224 : IntegerCarry.advance stepPoint Base18.values 256 state19968 = state20224 := by
  decide +kernel

private theorem through20224 : IntegerCarry.advance stepPoint Base18.values 20224 beginState = state20224 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19968 256 beginState).trans
    (by rw [through19968,step20224])

private def state20480 : IntegerCarry := ⟨22528,-72103⟩

private theorem step20480 : IntegerCarry.advance stepPoint Base18.values 256 state20224 = state20480 := by
  decide +kernel

private theorem through20480 : IntegerCarry.advance stepPoint Base18.values 20480 beginState = state20480 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20224 256 beginState).trans
    (by rw [through20224,step20480])

private def state20736 : IntegerCarry := ⟨22784,-81261⟩

private theorem step20736 : IntegerCarry.advance stepPoint Base18.values 256 state20480 = state20736 := by
  decide +kernel

private theorem through20736 : IntegerCarry.advance stepPoint Base18.values 20736 beginState = state20736 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20480 256 beginState).trans
    (by rw [through20480,step20736])

private def state20992 : IntegerCarry := ⟨23040,-89418⟩

private theorem step20992 : IntegerCarry.advance stepPoint Base18.values 256 state20736 = state20992 := by
  decide +kernel

private theorem through20992 : IntegerCarry.advance stepPoint Base18.values 20992 beginState = state20992 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20736 256 beginState).trans
    (by rw [through20736,step20992])

private def state21248 : IntegerCarry := ⟨23297,-97555⟩

private theorem step21248 : IntegerCarry.advance stepPoint Base18.values 256 state20992 = state21248 := by
  decide +kernel

private theorem through21248 : IntegerCarry.advance stepPoint Base18.values 21248 beginState = state21248 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20992 256 beginState).trans
    (by rw [through20992,step21248])

private def state21504 : IntegerCarry := ⟨23559,-103636⟩

private theorem step21504 : IntegerCarry.advance stepPoint Base18.values 256 state21248 = state21504 := by
  decide +kernel

private theorem through21504 : IntegerCarry.advance stepPoint Base18.values 21504 beginState = state21504 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21248 256 beginState).trans
    (by rw [through21248,step21504])

private def state21760 : IntegerCarry := ⟨23826,-109024⟩

private theorem step21760 : IntegerCarry.advance stepPoint Base18.values 256 state21504 = state21760 := by
  decide +kernel

private theorem through21760 : IntegerCarry.advance stepPoint Base18.values 21760 beginState = state21760 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21504 256 beginState).trans
    (by rw [through21504,step21760])

private def state22016 : IntegerCarry := ⟨24100,-115340⟩

private theorem step22016 : IntegerCarry.advance stepPoint Base18.values 256 state21760 = state22016 := by
  decide +kernel

private theorem through22016 : IntegerCarry.advance stepPoint Base18.values 22016 beginState = state22016 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21760 256 beginState).trans
    (by rw [through21760,step22016])

private def state22272 : IntegerCarry := ⟨24380,-119703⟩

private theorem step22272 : IntegerCarry.advance stepPoint Base18.values 256 state22016 = state22272 := by
  decide +kernel

private theorem through22272 : IntegerCarry.advance stepPoint Base18.values 22272 beginState = state22272 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22016 256 beginState).trans
    (by rw [through22016,step22272])

private def state22528 : IntegerCarry := ⟨24667,-120261⟩

private theorem step22528 : IntegerCarry.advance stepPoint Base18.values 256 state22272 = state22528 := by
  decide +kernel

private theorem through22528 : IntegerCarry.advance stepPoint Base18.values 22528 beginState = state22528 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22272 256 beginState).trans
    (by rw [through22272,step22528])

private def state22784 : IntegerCarry := ⟨24961,-118039⟩

private theorem step22784 : IntegerCarry.advance stepPoint Base18.values 256 state22528 = state22784 := by
  decide +kernel

private theorem through22784 : IntegerCarry.advance stepPoint Base18.values 22784 beginState = state22784 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22528 256 beginState).trans
    (by rw [through22528,step22784])

private def state23040 : IntegerCarry := ⟨25261,-109643⟩

private theorem step23040 : IntegerCarry.advance stepPoint Base18.values 256 state22784 = state23040 := by
  decide +kernel

private theorem through23040 : IntegerCarry.advance stepPoint Base18.values 23040 beginState = state23040 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22784 256 beginState).trans
    (by rw [through22784,step23040])

private def state23296 : IntegerCarry := ⟨25569,-98810⟩

private theorem step23296 : IntegerCarry.advance stepPoint Base18.values 256 state23040 = state23296 := by
  decide +kernel

private theorem through23296 : IntegerCarry.advance stepPoint Base18.values 23296 beginState = state23296 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23040 256 beginState).trans
    (by rw [through23040,step23296])

private def state23552 : IntegerCarry := ⟨25885,-86386⟩

private theorem step23552 : IntegerCarry.advance stepPoint Base18.values 256 state23296 = state23552 := by
  decide +kernel

private theorem through23552 : IntegerCarry.advance stepPoint Base18.values 23552 beginState = state23552 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23296 256 beginState).trans
    (by rw [through23296,step23552])

private def state23808 : IntegerCarry := ⟨26209,-74567⟩

private theorem step23808 : IntegerCarry.advance stepPoint Base18.values 256 state23552 = state23808 := by
  decide +kernel

private theorem through23808 : IntegerCarry.advance stepPoint Base18.values 23808 beginState = state23808 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23552 256 beginState).trans
    (by rw [through23552,step23808])

private def state24064 : IntegerCarry := ⟨26540,-66625⟩

private theorem step24064 : IntegerCarry.advance stepPoint Base18.values 256 state23808 = state24064 := by
  decide +kernel

private theorem through24064 : IntegerCarry.advance stepPoint Base18.values 24064 beginState = state24064 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23808 256 beginState).trans
    (by rw [through23808,step24064])

private def state24320 : IntegerCarry := ⟨26880,-58432⟩

private theorem step24320 : IntegerCarry.advance stepPoint Base18.values 256 state24064 = state24320 := by
  decide +kernel

private theorem through24320 : IntegerCarry.advance stepPoint Base18.values 24320 beginState = state24320 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24064 256 beginState).trans
    (by rw [through24064,step24320])

private def state24576 : IntegerCarry := ⟨27229,-43441⟩

private theorem step24576 : IntegerCarry.advance stepPoint Base18.values 256 state24320 = state24576 := by
  decide +kernel

private theorem through24576 : IntegerCarry.advance stepPoint Base18.values 24576 beginState = state24576 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24320 256 beginState).trans
    (by rw [through24320,step24576])

private def state24832 : IntegerCarry := ⟨27588,-31174⟩

private theorem step24832 : IntegerCarry.advance stepPoint Base18.values 256 state24576 = state24832 := by
  decide +kernel

private theorem through24832 : IntegerCarry.advance stepPoint Base18.values 24832 beginState = state24832 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24576 256 beginState).trans
    (by rw [through24576,step24832])

private def state25088 : IntegerCarry := ⟨27955,-15240⟩

private theorem step25088 : IntegerCarry.advance stepPoint Base18.values 256 state24832 = state25088 := by
  decide +kernel

private theorem through25088 : IntegerCarry.advance stepPoint Base18.values 25088 beginState = state25088 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24832 256 beginState).trans
    (by rw [through24832,step25088])

private def state25344 : IntegerCarry := ⟨28333,327⟩

private theorem step25344 : IntegerCarry.advance stepPoint Base18.values 256 state25088 = state25344 := by
  decide +kernel

private theorem through25344 : IntegerCarry.advance stepPoint Base18.values 25344 beginState = state25344 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25088 256 beginState).trans
    (by rw [through25088,step25344])

private def state25600 : IntegerCarry := ⟨28721,4395⟩

private theorem step25600 : IntegerCarry.advance stepPoint Base18.values 256 state25344 = state25600 := by
  decide +kernel

private theorem through25600 : IntegerCarry.advance stepPoint Base18.values 25600 beginState = state25600 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25344 256 beginState).trans
    (by rw [through25344,step25600])

private def state25856 : IntegerCarry := ⟨29120,-2617⟩

private theorem step25856 : IntegerCarry.advance stepPoint Base18.values 256 state25600 = state25856 := by
  decide +kernel

private theorem through25856 : IntegerCarry.advance stepPoint Base18.values 25856 beginState = state25856 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25600 256 beginState).trans
    (by rw [through25600,step25856])

private def state26112 : IntegerCarry := ⟨29530,-10790⟩

private theorem step26112 : IntegerCarry.advance stepPoint Base18.values 256 state25856 = state26112 := by
  decide +kernel

private theorem through26112 : IntegerCarry.advance stepPoint Base18.values 26112 beginState = state26112 :=
  (IntegerCarry.advance_add stepPoint Base18.values 25856 256 beginState).trans
    (by rw [through25856,step26112])

private def state26368 : IntegerCarry := ⟨29951,-15471⟩

private theorem step26368 : IntegerCarry.advance stepPoint Base18.values 256 state26112 = state26368 := by
  decide +kernel

private theorem through26368 : IntegerCarry.advance stepPoint Base18.values 26368 beginState = state26368 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26112 256 beginState).trans
    (by rw [through26112,step26368])

private def state26624 : IntegerCarry := ⟨30385,-16841⟩

private theorem step26624 : IntegerCarry.advance stepPoint Base18.values 256 state26368 = state26624 := by
  decide +kernel

private theorem through26624 : IntegerCarry.advance stepPoint Base18.values 26624 beginState = state26624 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26368 256 beginState).trans
    (by rw [through26368,step26624])

private def state26880 : IntegerCarry := ⟨30832,-24354⟩

private theorem step26880 : IntegerCarry.advance stepPoint Base18.values 256 state26624 = state26880 := by
  decide +kernel

private theorem through26880 : IntegerCarry.advance stepPoint Base18.values 26880 beginState = state26880 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26624 256 beginState).trans
    (by rw [through26624,step26880])

private def state27136 : IntegerCarry := ⟨31292,-33092⟩

private theorem step27136 : IntegerCarry.advance stepPoint Base18.values 256 state26880 = state27136 := by
  decide +kernel

private theorem through27136 : IntegerCarry.advance stepPoint Base18.values 27136 beginState = state27136 :=
  (IntegerCarry.advance_add stepPoint Base18.values 26880 256 beginState).trans
    (by rw [through26880,step27136])

private def state27392 : IntegerCarry := ⟨31766,-42779⟩

private theorem step27392 : IntegerCarry.advance stepPoint Base18.values 256 state27136 = state27392 := by
  decide +kernel

private theorem through27392 : IntegerCarry.advance stepPoint Base18.values 27392 beginState = state27392 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27136 256 beginState).trans
    (by rw [through27136,step27392])

private def state27648 : IntegerCarry := ⟨32255,-52324⟩

private theorem step27648 : IntegerCarry.advance stepPoint Base18.values 256 state27392 = state27648 := by
  decide +kernel

private theorem through27648 : IntegerCarry.advance stepPoint Base18.values 27648 beginState = state27648 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27392 256 beginState).trans
    (by rw [through27392,step27648])

private def state27904 : IntegerCarry := ⟨32759,-65764⟩

private theorem step27904 : IntegerCarry.advance stepPoint Base18.values 256 state27648 = state27904 := by
  decide +kernel

private theorem through27904 : IntegerCarry.advance stepPoint Base18.values 27904 beginState = state27904 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27648 256 beginState).trans
    (by rw [through27648,step27904])

private def state28160 : IntegerCarry := ⟨33278,-83970⟩

private theorem step28160 : IntegerCarry.advance stepPoint Base18.values 256 state27904 = state28160 := by
  decide +kernel

private theorem through28160 : IntegerCarry.advance stepPoint Base18.values 28160 beginState = state28160 :=
  (IntegerCarry.advance_add stepPoint Base18.values 27904 256 beginState).trans
    (by rw [through27904,step28160])

private def state28416 : IntegerCarry := ⟨33815,-97857⟩

private theorem step28416 : IntegerCarry.advance stepPoint Base18.values 256 state28160 = state28416 := by
  decide +kernel

private theorem through28416 : IntegerCarry.advance stepPoint Base18.values 28416 beginState = state28416 :=
  (IntegerCarry.advance_add stepPoint Base18.values 28160 256 beginState).trans
    (by rw [through28160,step28416])

private def state28672 : IntegerCarry := ⟨34369,-111421⟩

private theorem step28672 : IntegerCarry.advance stepPoint Base18.values 256 state28416 = state28672 := by
  decide +kernel

private theorem through28672 : IntegerCarry.advance stepPoint Base18.values 28672 beginState = state28672 :=
  (IntegerCarry.advance_add stepPoint Base18.values 28416 256 beginState).trans
    (by rw [through28416,step28672])

private def state28928 : IntegerCarry := ⟨34942,-117916⟩

private theorem step28928 : IntegerCarry.advance stepPoint Base18.values 256 state28672 = state28928 := by
  decide +kernel

private theorem through28928 : IntegerCarry.advance stepPoint Base18.values 28928 beginState = state28928 :=
  (IntegerCarry.advance_add stepPoint Base18.values 28672 256 beginState).trans
    (by rw [through28672,step28928])

private def state29184 : IntegerCarry := ⟨35534,-117073⟩

private theorem step29184 : IntegerCarry.advance stepPoint Base18.values 256 state28928 = state29184 := by
  decide +kernel

private theorem through29184 : IntegerCarry.advance stepPoint Base18.values 29184 beginState = state29184 :=
  (IntegerCarry.advance_add stepPoint Base18.values 28928 256 beginState).trans
    (by rw [through28928,step29184])

private def state29440 : IntegerCarry := ⟨36146,-123427⟩

private theorem step29440 : IntegerCarry.advance stepPoint Base18.values 256 state29184 = state29440 := by
  decide +kernel

private theorem through29440 : IntegerCarry.advance stepPoint Base18.values 29440 beginState = state29440 :=
  (IntegerCarry.advance_add stepPoint Base18.values 29184 256 beginState).trans
    (by rw [through29184,step29440])

private def state29696 : IntegerCarry := ⟨36780,-124707⟩

private theorem step29696 : IntegerCarry.advance stepPoint Base18.values 256 state29440 = state29696 := by
  decide +kernel

private theorem through29696 : IntegerCarry.advance stepPoint Base18.values 29696 beginState = state29696 :=
  (IntegerCarry.advance_add stepPoint Base18.values 29440 256 beginState).trans
    (by rw [through29440,step29696])

private def state29952 : IntegerCarry := ⟨37437,-116424⟩

private theorem step29952 : IntegerCarry.advance stepPoint Base18.values 256 state29696 = state29952 := by
  decide +kernel

private theorem through29952 : IntegerCarry.advance stepPoint Base18.values 29952 beginState = state29952 :=
  (IntegerCarry.advance_add stepPoint Base18.values 29696 256 beginState).trans
    (by rw [through29696,step29952])

private def state30208 : IntegerCarry := ⟨38117,-104434⟩

private theorem step30208 : IntegerCarry.advance stepPoint Base18.values 256 state29952 = state30208 := by
  decide +kernel

private theorem through30208 : IntegerCarry.advance stepPoint Base18.values 30208 beginState = state30208 :=
  (IntegerCarry.advance_add stepPoint Base18.values 29952 256 beginState).trans
    (by rw [through29952,step30208])

private def state30464 : IntegerCarry := ⟨38823,-100196⟩

private theorem step30464 : IntegerCarry.advance stepPoint Base18.values 256 state30208 = state30464 := by
  decide +kernel

private theorem through30464 : IntegerCarry.advance stepPoint Base18.values 30464 beginState = state30464 :=
  (IntegerCarry.advance_add stepPoint Base18.values 30208 256 beginState).trans
    (by rw [through30208,step30464])

private def state30720 : IntegerCarry := ⟨39555,-98119⟩

private theorem step30720 : IntegerCarry.advance stepPoint Base18.values 256 state30464 = state30720 := by
  decide +kernel

private theorem through30720 : IntegerCarry.advance stepPoint Base18.values 30720 beginState = state30720 :=
  (IntegerCarry.advance_add stepPoint Base18.values 30464 256 beginState).trans
    (by rw [through30464,step30720])

private def state30976 : IntegerCarry := ⟨40315,-101146⟩

private theorem step30976 : IntegerCarry.advance stepPoint Base18.values 256 state30720 = state30976 := by
  decide +kernel

private theorem through30976 : IntegerCarry.advance stepPoint Base18.values 30976 beginState = state30976 :=
  (IntegerCarry.advance_add stepPoint Base18.values 30720 256 beginState).trans
    (by rw [through30720,step30976])

private def state31232 : IntegerCarry := ⟨41105,-110497⟩

private theorem step31232 : IntegerCarry.advance stepPoint Base18.values 256 state30976 = state31232 := by
  decide +kernel

private theorem through31232 : IntegerCarry.advance stepPoint Base18.values 31232 beginState = state31232 :=
  (IntegerCarry.advance_add stepPoint Base18.values 30976 256 beginState).trans
    (by rw [through30976,step31232])

private def state31488 : IntegerCarry := ⟨41927,-112320⟩

private theorem step31488 : IntegerCarry.advance stepPoint Base18.values 256 state31232 = state31488 := by
  decide +kernel

private theorem through31488 : IntegerCarry.advance stepPoint Base18.values 31488 beginState = state31488 :=
  (IntegerCarry.advance_add stepPoint Base18.values 31232 256 beginState).trans
    (by rw [through31232,step31488])

private def state31744 : IntegerCarry := ⟨42782,-107974⟩

private theorem step31744 : IntegerCarry.advance stepPoint Base18.values 256 state31488 = state31744 := by
  decide +kernel

private theorem through31744 : IntegerCarry.advance stepPoint Base18.values 31744 beginState = state31744 :=
  (IntegerCarry.advance_add stepPoint Base18.values 31488 256 beginState).trans
    (by rw [through31488,step31744])

private def state32000 : IntegerCarry := ⟨43673,-95174⟩

private theorem step32000 : IntegerCarry.advance stepPoint Base18.values 256 state31744 = state32000 := by
  decide +kernel

private theorem through32000 : IntegerCarry.advance stepPoint Base18.values 32000 beginState = state32000 :=
  (IntegerCarry.advance_add stepPoint Base18.values 31744 256 beginState).trans
    (by rw [through31744,step32000])

private def state32256 : IntegerCarry := ⟨44602,-78528⟩

private theorem step32256 : IntegerCarry.advance stepPoint Base18.values 256 state32000 = state32256 := by
  decide +kernel

private theorem through32256 : IntegerCarry.advance stepPoint Base18.values 32256 beginState = state32256 :=
  (IntegerCarry.advance_add stepPoint Base18.values 32000 256 beginState).trans
    (by rw [through32000,step32256])

private def state32512 : IntegerCarry := ⟨45571,-53318⟩

private theorem step32512 : IntegerCarry.advance stepPoint Base18.values 256 state32256 = state32512 := by
  decide +kernel

private theorem through32512 : IntegerCarry.advance stepPoint Base18.values 32512 beginState = state32512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 32256 256 beginState).trans
    (by rw [through32256,step32512])

private def state32768 : IntegerCarry := ⟨46584,-32854⟩

private theorem step32768 : IntegerCarry.advance stepPoint Base18.values 256 state32512 = state32768 := by
  decide +kernel

private theorem through32768 : IntegerCarry.advance stepPoint Base18.values 32768 beginState = state32768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 32512 256 beginState).trans
    (by rw [through32512,step32768])

private def state33024 : IntegerCarry := ⟨47642,-25416⟩

private theorem step33024 : IntegerCarry.advance stepPoint Base18.values 256 state32768 = state33024 := by
  decide +kernel

private theorem through33024 : IntegerCarry.advance stepPoint Base18.values 33024 beginState = state33024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 32768 256 beginState).trans
    (by rw [through32768,step33024])

private def state33280 : IntegerCarry := ⟨48749,-26469⟩

private theorem step33280 : IntegerCarry.advance stepPoint Base18.values 256 state33024 = state33280 := by
  decide +kernel

private theorem through33280 : IntegerCarry.advance stepPoint Base18.values 33280 beginState = state33280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 33024 256 beginState).trans
    (by rw [through33024,step33280])

private def state33536 : IntegerCarry := ⟨49909,-39704⟩

private theorem step33536 : IntegerCarry.advance stepPoint Base18.values 256 state33280 = state33536 := by
  decide +kernel

private theorem through33536 : IntegerCarry.advance stepPoint Base18.values 33536 beginState = state33536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 33280 256 beginState).trans
    (by rw [through33280,step33536])

private def state33792 : IntegerCarry := ⟨51126,-64574⟩

private theorem step33792 : IntegerCarry.advance stepPoint Base18.values 256 state33536 = state33792 := by
  decide +kernel

private theorem through33792 : IntegerCarry.advance stepPoint Base18.values 33792 beginState = state33792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 33536 256 beginState).trans
    (by rw [through33536,step33792])

private def state34048 : IntegerCarry := ⟨52404,-99011⟩

private theorem step34048 : IntegerCarry.advance stepPoint Base18.values 256 state33792 = state34048 := by
  decide +kernel

private theorem through34048 : IntegerCarry.advance stepPoint Base18.values 34048 beginState = state34048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 33792 256 beginState).trans
    (by rw [through33792,step34048])

private def state34304 : IntegerCarry := ⟨53747,-123844⟩

private theorem step34304 : IntegerCarry.advance stepPoint Base18.values 256 state34048 = state34304 := by
  decide +kernel

private theorem through34304 : IntegerCarry.advance stepPoint Base18.values 34304 beginState = state34304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 34048 256 beginState).trans
    (by rw [through34048,step34304])

private def state34560 : IntegerCarry := ⟨55160,-174651⟩

private theorem step34560 : IntegerCarry.advance stepPoint Base18.values 256 state34304 = state34560 := by
  decide +kernel

private theorem through34560 : IntegerCarry.advance stepPoint Base18.values 34560 beginState = state34560 :=
  (IntegerCarry.advance_add stepPoint Base18.values 34304 256 beginState).trans
    (by rw [through34304,step34560])

private def state34816 : IntegerCarry := ⟨56650,-206010⟩

private theorem step34816 : IntegerCarry.advance stepPoint Base18.values 256 state34560 = state34816 := by
  decide +kernel

private theorem through34816 : IntegerCarry.advance stepPoint Base18.values 34816 beginState = state34816 :=
  (IntegerCarry.advance_add stepPoint Base18.values 34560 256 beginState).trans
    (by rw [through34560,step34816])

private def state35072 : IntegerCarry := ⟨58223,-216042⟩

private theorem step35072 : IntegerCarry.advance stepPoint Base18.values 256 state34816 = state35072 := by
  decide +kernel

private theorem through35072 : IntegerCarry.advance stepPoint Base18.values 35072 beginState = state35072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 34816 256 beginState).trans
    (by rw [through34816,step35072])

private def state35328 : IntegerCarry := ⟨59886,-212500⟩

private theorem step35328 : IntegerCarry.advance stepPoint Base18.values 256 state35072 = state35328 := by
  decide +kernel

private theorem through35328 : IntegerCarry.advance stepPoint Base18.values 35328 beginState = state35328 :=
  (IntegerCarry.advance_add stepPoint Base18.values 35072 256 beginState).trans
    (by rw [through35072,step35328])

private def state35584 : IntegerCarry := ⟨61646,-195801⟩

private theorem step35584 : IntegerCarry.advance stepPoint Base18.values 256 state35328 = state35584 := by
  decide +kernel

private theorem through35584 : IntegerCarry.advance stepPoint Base18.values 35584 beginState = state35584 :=
  (IntegerCarry.advance_add stepPoint Base18.values 35328 256 beginState).trans
    (by rw [through35328,step35584])

private def state35840 : IntegerCarry := ⟨63513,-145688⟩

private theorem step35840 : IntegerCarry.advance stepPoint Base18.values 256 state35584 = state35840 := by
  decide +kernel

private theorem through35840 : IntegerCarry.advance stepPoint Base18.values 35840 beginState = state35840 :=
  (IntegerCarry.advance_add stepPoint Base18.values 35584 256 beginState).trans
    (by rw [through35584,step35840])

private def state36096 : IntegerCarry := ⟨65497,-107981⟩

private theorem step36096 : IntegerCarry.advance stepPoint Base18.values 256 state35840 = state36096 := by
  decide +kernel

private theorem through36096 : IntegerCarry.advance stepPoint Base18.values 36096 beginState = state36096 :=
  (IntegerCarry.advance_add stepPoint Base18.values 35840 256 beginState).trans
    (by rw [through35840,step36096])

private def state36352 : IntegerCarry := ⟨67608,-91185⟩

private theorem step36352 : IntegerCarry.advance stepPoint Base18.values 256 state36096 = state36352 := by
  decide +kernel

private theorem through36352 : IntegerCarry.advance stepPoint Base18.values 36352 beginState = state36352 :=
  (IntegerCarry.advance_add stepPoint Base18.values 36096 256 beginState).trans
    (by rw [through36096,step36352])

private def state36608 : IntegerCarry := ⟨69860,-95633⟩

private theorem step36608 : IntegerCarry.advance stepPoint Base18.values 256 state36352 = state36608 := by
  decide +kernel

private theorem through36608 : IntegerCarry.advance stepPoint Base18.values 36608 beginState = state36608 :=
  (IntegerCarry.advance_add stepPoint Base18.values 36352 256 beginState).trans
    (by rw [through36352,step36608])

private def state36864 : IntegerCarry := ⟨72267,-76612⟩

private theorem step36864 : IntegerCarry.advance stepPoint Base18.values 256 state36608 = state36864 := by
  decide +kernel

private theorem through36864 : IntegerCarry.advance stepPoint Base18.values 36864 beginState = state36864 :=
  (IntegerCarry.advance_add stepPoint Base18.values 36608 256 beginState).trans
    (by rw [through36608,step36864])

private def state37120 : IntegerCarry := ⟨74847,-63720⟩

private theorem step37120 : IntegerCarry.advance stepPoint Base18.values 256 state36864 = state37120 := by
  decide +kernel

private theorem through37120 : IntegerCarry.advance stepPoint Base18.values 37120 beginState = state37120 :=
  (IntegerCarry.advance_add stepPoint Base18.values 36864 256 beginState).trans
    (by rw [through36864,step37120])

private def state37376 : IntegerCarry := ⟨77617,-114490⟩

private theorem step37376 : IntegerCarry.advance stepPoint Base18.values 256 state37120 = state37376 := by
  decide +kernel

private theorem through37376 : IntegerCarry.advance stepPoint Base18.values 37376 beginState = state37376 :=
  (IntegerCarry.advance_add stepPoint Base18.values 37120 256 beginState).trans
    (by rw [through37120,step37376])

private def state37632 : IntegerCarry := ⟨80600,-162816⟩

private theorem step37632 : IntegerCarry.advance stepPoint Base18.values 256 state37376 = state37632 := by
  decide +kernel

private theorem through37632 : IntegerCarry.advance stepPoint Base18.values 37632 beginState = state37632 :=
  (IntegerCarry.advance_add stepPoint Base18.values 37376 256 beginState).trans
    (by rw [through37376,step37632])

private def state37888 : IntegerCarry := ⟨83821,-214976⟩

private theorem step37888 : IntegerCarry.advance stepPoint Base18.values 256 state37632 = state37888 := by
  decide +kernel

private theorem through37888 : IntegerCarry.advance stepPoint Base18.values 37888 beginState = state37888 :=
  (IntegerCarry.advance_add stepPoint Base18.values 37632 256 beginState).trans
    (by rw [through37632,step37888])

private def state38144 : IntegerCarry := ⟨87311,-259191⟩

private theorem step38144 : IntegerCarry.advance stepPoint Base18.values 256 state37888 = state38144 := by
  decide +kernel

private theorem through38144 : IntegerCarry.advance stepPoint Base18.values 38144 beginState = state38144 :=
  (IntegerCarry.advance_add stepPoint Base18.values 37888 256 beginState).trans
    (by rw [through37888,step38144])

private def state38400 : IntegerCarry := ⟨91104,-267526⟩

private theorem step38400 : IntegerCarry.advance stepPoint Base18.values 256 state38144 = state38400 := by
  decide +kernel

private theorem through38400 : IntegerCarry.advance stepPoint Base18.values 38400 beginState = state38400 :=
  (IntegerCarry.advance_add stepPoint Base18.values 38144 256 beginState).trans
    (by rw [through38144,step38400])

private def state38656 : IntegerCarry := ⟨95241,-245718⟩

private theorem step38656 : IntegerCarry.advance stepPoint Base18.values 256 state38400 = state38656 := by
  decide +kernel

private theorem through38656 : IntegerCarry.advance stepPoint Base18.values 38656 beginState = state38656 :=
  (IntegerCarry.advance_add stepPoint Base18.values 38400 256 beginState).trans
    (by rw [through38400,step38656])

private def state38912 : IntegerCarry := ⟨99772,-205005⟩

private theorem step38912 : IntegerCarry.advance stepPoint Base18.values 256 state38656 = state38912 := by
  decide +kernel

private theorem through38912 : IntegerCarry.advance stepPoint Base18.values 38912 beginState = state38912 :=
  (IntegerCarry.advance_add stepPoint Base18.values 38656 256 beginState).trans
    (by rw [through38656,step38912])

private def state39168 : IntegerCarry := ⟨104756,-203677⟩

private theorem step39168 : IntegerCarry.advance stepPoint Base18.values 256 state38912 = state39168 := by
  decide +kernel

private theorem through39168 : IntegerCarry.advance stepPoint Base18.values 39168 beginState = state39168 :=
  (IntegerCarry.advance_add stepPoint Base18.values 38912 256 beginState).trans
    (by rw [through38912,step39168])

private def state39424 : IntegerCarry := ⟨110264,-169737⟩

private theorem step39424 : IntegerCarry.advance stepPoint Base18.values 256 state39168 = state39424 := by
  decide +kernel

private theorem through39424 : IntegerCarry.advance stepPoint Base18.values 39424 beginState = state39424 :=
  (IntegerCarry.advance_add stepPoint Base18.values 39168 256 beginState).trans
    (by rw [through39168,step39424])

private def state39680 : IntegerCarry := ⟨116383,-147033⟩

private theorem step39680 : IntegerCarry.advance stepPoint Base18.values 256 state39424 = state39680 := by
  decide +kernel

private theorem through39680 : IntegerCarry.advance stepPoint Base18.values 39680 beginState = state39680 :=
  (IntegerCarry.advance_add stepPoint Base18.values 39424 256 beginState).trans
    (by rw [through39424,step39680])

private def state39936 : IntegerCarry := ⟨123221,-187938⟩

private theorem step39936 : IntegerCarry.advance stepPoint Base18.values 256 state39680 = state39936 := by
  decide +kernel

private theorem through39936 : IntegerCarry.advance stepPoint Base18.values 39936 beginState = state39936 :=
  (IntegerCarry.advance_add stepPoint Base18.values 39680 256 beginState).trans
    (by rw [through39680,step39936])

private def state40192 : IntegerCarry := ⟨130913,-282693⟩

private theorem step40192 : IntegerCarry.advance stepPoint Base18.values 256 state39936 = state40192 := by
  decide +kernel

private theorem through40192 : IntegerCarry.advance stepPoint Base18.values 40192 beginState = state40192 :=
  (IntegerCarry.advance_add stepPoint Base18.values 39936 256 beginState).trans
    (by rw [through39936,step40192])

private def state40448 : IntegerCarry := ⟨139629,-388239⟩

private theorem step40448 : IntegerCarry.advance stepPoint Base18.values 256 state40192 = state40448 := by
  decide +kernel

private theorem through40448 : IntegerCarry.advance stepPoint Base18.values 40448 beginState = state40448 :=
  (IntegerCarry.advance_add stepPoint Base18.values 40192 256 beginState).trans
    (by rw [through40192,step40448])

private def state40704 : IntegerCarry := ⟨149588,-445926⟩

private theorem step40704 : IntegerCarry.advance stepPoint Base18.values 256 state40448 = state40704 := by
  decide +kernel

private theorem through40704 : IntegerCarry.advance stepPoint Base18.values 40704 beginState = state40704 :=
  (IntegerCarry.advance_add stepPoint Base18.values 40448 256 beginState).trans
    (by rw [through40448,step40704])

private def state40960 : IntegerCarry := ⟨161078,-310324⟩

private theorem step40960 : IntegerCarry.advance stepPoint Base18.values 256 state40704 = state40960 := by
  decide +kernel

private theorem through40960 : IntegerCarry.advance stepPoint Base18.values 40960 beginState = state40960 :=
  (IntegerCarry.advance_add stepPoint Base18.values 40704 256 beginState).trans
    (by rw [through40704,step40960])

private def state41216 : IntegerCarry := ⟨174479,-165821⟩

private theorem step41216 : IntegerCarry.advance stepPoint Base18.values 256 state40960 = state41216 := by
  decide +kernel

private theorem through41216 : IntegerCarry.advance stepPoint Base18.values 41216 beginState = state41216 :=
  (IntegerCarry.advance_add stepPoint Base18.values 40960 256 beginState).trans
    (by rw [through40960,step41216])

private def state41472 : IntegerCarry := ⟨190313,-387266⟩

private theorem step41472 : IntegerCarry.advance stepPoint Base18.values 256 state41216 = state41472 := by
  decide +kernel

private theorem through41472 : IntegerCarry.advance stepPoint Base18.values 41472 beginState = state41472 :=
  (IntegerCarry.advance_add stepPoint Base18.values 41216 256 beginState).trans
    (by rw [through41216,step41472])

private def state41728 : IntegerCarry := ⟨209307,-458876⟩

private theorem step41728 : IntegerCarry.advance stepPoint Base18.values 256 state41472 = state41728 := by
  decide +kernel

private theorem through41728 : IntegerCarry.advance stepPoint Base18.values 41728 beginState = state41728 :=
  (IntegerCarry.advance_add stepPoint Base18.values 41472 256 beginState).trans
    (by rw [through41472,step41728])

private def state41984 : IntegerCarry := ⟨232513,-585616⟩

private theorem step41984 : IntegerCarry.advance stepPoint Base18.values 256 state41728 = state41984 := by
  decide +kernel

private theorem through41984 : IntegerCarry.advance stepPoint Base18.values 41984 beginState = state41984 :=
  (IntegerCarry.advance_add stepPoint Base18.values 41728 256 beginState).trans
    (by rw [through41728,step41984])

private def state42240 : IntegerCarry := ⟨261506,-470719⟩

private theorem step42240 : IntegerCarry.advance stepPoint Base18.values 256 state41984 = state42240 := by
  decide +kernel

private theorem through42240 : IntegerCarry.advance stepPoint Base18.values 42240 beginState = state42240 :=
  (IntegerCarry.advance_add stepPoint Base18.values 41984 256 beginState).trans
    (by rw [through41984,step42240])

private def state42496 : IntegerCarry := ⟨298760,-482177⟩

private theorem step42496 : IntegerCarry.advance stepPoint Base18.values 256 state42240 = state42496 := by
  decide +kernel

private theorem through42496 : IntegerCarry.advance stepPoint Base18.values 42496 beginState = state42496 :=
  (IntegerCarry.advance_add stepPoint Base18.values 42240 256 beginState).trans
    (by rw [through42240,step42496])

private def state42752 : IntegerCarry := ⟨348392,-910191⟩

private theorem step42752 : IntegerCarry.advance stepPoint Base18.values 256 state42496 = state42752 := by
  decide +kernel

private theorem through42752 : IntegerCarry.advance stepPoint Base18.values 42752 beginState = state42752 :=
  (IntegerCarry.advance_add stepPoint Base18.values 42496 256 beginState).trans
    (by rw [through42496,step42752])

private def state43008 : IntegerCarry := ⟨417799,-676136⟩

private theorem step43008 : IntegerCarry.advance stepPoint Base18.values 256 state42752 = state43008 := by
  decide +kernel

private theorem through43008 : IntegerCarry.advance stepPoint Base18.values 43008 beginState = state43008 :=
  (IntegerCarry.advance_add stepPoint Base18.values 42752 256 beginState).trans
    (by rw [through42752,step43008])

private def state43264 : IntegerCarry := ⟨521741,-1291045⟩

private theorem step43264 : IntegerCarry.advance stepPoint Base18.values 256 state43008 = state43264 := by
  decide +kernel

private theorem through43264 : IntegerCarry.advance stepPoint Base18.values 43264 beginState = state43264 :=
  (IntegerCarry.advance_add stepPoint Base18.values 43008 256 beginState).trans
    (by rw [through43008,step43264])

private def state43520 : IntegerCarry := ⟨694529,-1217220⟩

private theorem step43520 : IntegerCarry.advance stepPoint Base18.values 256 state43264 = state43520 := by
  decide +kernel

private theorem through43520 : IntegerCarry.advance stepPoint Base18.values 43520 beginState = state43520 :=
  (IntegerCarry.advance_add stepPoint Base18.values 43264 256 beginState).trans
    (by rw [through43264,step43520])

private def state43776 : IntegerCarry := ⟨1038436,-1719289⟩

private theorem step43776 : IntegerCarry.advance stepPoint Base18.values 256 state43520 = state43776 := by
  decide +kernel

private theorem through43776 : IntegerCarry.advance stepPoint Base18.values 43776 beginState = state43776 :=
  (IntegerCarry.advance_add stepPoint Base18.values 43520 256 beginState).trans
    (by rw [through43520,step43776])

private def state44032 : IntegerCarry := ⟨2056977,-4465360⟩

private theorem step44032 : IntegerCarry.advance stepPoint Base18.values 256 state43776 = state44032 := by
  decide +kernel

private theorem through44032 : IntegerCarry.advance stepPoint Base18.values 44032 beginState = state44032 :=
  (IntegerCarry.advance_add stepPoint Base18.values 43776 256 beginState).trans
    (by rw [through43776,step44032])

private def state44288 : IntegerCarry := ⟨107374183,-196858336⟩

private theorem step44288 : IntegerCarry.advance stepPoint Base18.values 256 state44032 = state44288 := by
  decide +kernel

private theorem through44288 : IntegerCarry.advance stepPoint Base18.values 44288 beginState = state44288 :=
  (IntegerCarry.advance_add stepPoint Base18.values 44032 256 beginState).trans
    (by rw [through44032,step44288])

private def state44292 : IntegerCarry := ⟨536870913,-5668⟩

private theorem step44292 : IntegerCarry.advance stepPoint Base18.values 4 state44288 = state44292 := by
  decide +kernel

private theorem through44292 : IntegerCarry.advance stepPoint Base18.values 44292 beginState = state44292 :=
  (IntegerCarry.advance_add stepPoint Base18.values 44288 4 beginState).trans
    (by rw [through44288,step44292])

theorem excluded2 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 2 = state44292.value :=
  excluded_of_chunks (rounds:=44292) (by decide) through44292 (by decide)

end term2

private def cacheWords : ℕ → ℤ
  | 2 => -5668
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 2≤k) (hi : k≤2) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term2.excluded2

private def cachedStep := cutSmallCached point cap 2 2 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=2) (last:=2)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small2 : PsiCarry := cutState% cachedStep, 1, small1

private theorem checked : walk cachedStep 1 small1 = small2 := by
  decide +kernel

theorem smallCorrect2 : SmallCorrect point cap small2 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 1 smallCorrect1
  rwa [checked] at exactState

#print axioms smallCorrect2

end OppermannP2.MobiusChebyshev.Anchor30.Cut
