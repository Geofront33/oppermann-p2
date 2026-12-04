import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough18

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term19

private def stepPoint : ℕ := point/19
private def beginState : IntegerCarry := ⟨cutAt point cap/19+1,0⟩

private def state256 : IntegerCarry := ⟨472,-2203⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨728,-3213⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨984,-5776⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1240,898⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1496,-4653⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1752,-6954⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2008,-1948⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨2264,-2599⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2304 : IntegerCarry := ⟨2520,-11848⟩

private theorem step2304 : IntegerCarry.advance stepPoint Base18.values 256 state2048 = state2304 := by
  decide +kernel

private theorem through2304 : IntegerCarry.advance stepPoint Base18.values 2304 beginState = state2304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 256 beginState).trans
    (by rw [through2048,step2304])

private def state2560 : IntegerCarry := ⟨2776,-7524⟩

private theorem step2560 : IntegerCarry.advance stepPoint Base18.values 256 state2304 = state2560 := by
  decide +kernel

private theorem through2560 : IntegerCarry.advance stepPoint Base18.values 2560 beginState = state2560 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2304 256 beginState).trans
    (by rw [through2304,step2560])

private def state2816 : IntegerCarry := ⟨3032,363⟩

private theorem step2816 : IntegerCarry.advance stepPoint Base18.values 256 state2560 = state2816 := by
  decide +kernel

private theorem through2816 : IntegerCarry.advance stepPoint Base18.values 2816 beginState = state2816 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2560 256 beginState).trans
    (by rw [through2560,step2816])

private def state3072 : IntegerCarry := ⟨3288,-3416⟩

private theorem step3072 : IntegerCarry.advance stepPoint Base18.values 256 state2816 = state3072 := by
  decide +kernel

private theorem through3072 : IntegerCarry.advance stepPoint Base18.values 3072 beginState = state3072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2816 256 beginState).trans
    (by rw [through2816,step3072])

private def state3328 : IntegerCarry := ⟨3544,-10027⟩

private theorem step3328 : IntegerCarry.advance stepPoint Base18.values 256 state3072 = state3328 := by
  decide +kernel

private theorem through3328 : IntegerCarry.advance stepPoint Base18.values 3328 beginState = state3328 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3072 256 beginState).trans
    (by rw [through3072,step3328])

private def state3584 : IntegerCarry := ⟨3800,-12980⟩

private theorem step3584 : IntegerCarry.advance stepPoint Base18.values 256 state3328 = state3584 := by
  decide +kernel

private theorem through3584 : IntegerCarry.advance stepPoint Base18.values 3584 beginState = state3584 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3328 256 beginState).trans
    (by rw [through3328,step3584])

private def state3840 : IntegerCarry := ⟨4056,-10553⟩

private theorem step3840 : IntegerCarry.advance stepPoint Base18.values 256 state3584 = state3840 := by
  decide +kernel

private theorem through3840 : IntegerCarry.advance stepPoint Base18.values 3840 beginState = state3840 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3584 256 beginState).trans
    (by rw [through3584,step3840])

private def state4096 : IntegerCarry := ⟨4312,-11515⟩

private theorem step4096 : IntegerCarry.advance stepPoint Base18.values 256 state3840 = state4096 := by
  decide +kernel

private theorem through4096 : IntegerCarry.advance stepPoint Base18.values 4096 beginState = state4096 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3840 256 beginState).trans
    (by rw [through3840,step4096])

private def state4352 : IntegerCarry := ⟨4568,-10624⟩

private theorem step4352 : IntegerCarry.advance stepPoint Base18.values 256 state4096 = state4352 := by
  decide +kernel

private theorem through4352 : IntegerCarry.advance stepPoint Base18.values 4352 beginState = state4352 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4096 256 beginState).trans
    (by rw [through4096,step4352])

private def state4608 : IntegerCarry := ⟨4824,-4807⟩

private theorem step4608 : IntegerCarry.advance stepPoint Base18.values 256 state4352 = state4608 := by
  decide +kernel

private theorem through4608 : IntegerCarry.advance stepPoint Base18.values 4608 beginState = state4608 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4352 256 beginState).trans
    (by rw [through4352,step4608])

private def state4864 : IntegerCarry := ⟨5080,-2741⟩

private theorem step4864 : IntegerCarry.advance stepPoint Base18.values 256 state4608 = state4864 := by
  decide +kernel

private theorem through4864 : IntegerCarry.advance stepPoint Base18.values 4864 beginState = state4864 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4608 256 beginState).trans
    (by rw [through4608,step4864])

private def state5120 : IntegerCarry := ⟨5336,-5800⟩

private theorem step5120 : IntegerCarry.advance stepPoint Base18.values 256 state4864 = state5120 := by
  decide +kernel

private theorem through5120 : IntegerCarry.advance stepPoint Base18.values 5120 beginState = state5120 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4864 256 beginState).trans
    (by rw [through4864,step5120])

private def state5376 : IntegerCarry := ⟨5592,-11844⟩

private theorem step5376 : IntegerCarry.advance stepPoint Base18.values 256 state5120 = state5376 := by
  decide +kernel

private theorem through5376 : IntegerCarry.advance stepPoint Base18.values 5376 beginState = state5376 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5120 256 beginState).trans
    (by rw [through5120,step5376])

private def state5632 : IntegerCarry := ⟨5848,-19443⟩

private theorem step5632 : IntegerCarry.advance stepPoint Base18.values 256 state5376 = state5632 := by
  decide +kernel

private theorem through5632 : IntegerCarry.advance stepPoint Base18.values 5632 beginState = state5632 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5376 256 beginState).trans
    (by rw [through5376,step5632])

private def state5888 : IntegerCarry := ⟨6104,-22761⟩

private theorem step5888 : IntegerCarry.advance stepPoint Base18.values 256 state5632 = state5888 := by
  decide +kernel

private theorem through5888 : IntegerCarry.advance stepPoint Base18.values 5888 beginState = state5888 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5632 256 beginState).trans
    (by rw [through5632,step5888])

private def state6144 : IntegerCarry := ⟨6360,-22010⟩

private theorem step6144 : IntegerCarry.advance stepPoint Base18.values 256 state5888 = state6144 := by
  decide +kernel

private theorem through6144 : IntegerCarry.advance stepPoint Base18.values 6144 beginState = state6144 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5888 256 beginState).trans
    (by rw [through5888,step6144])

private def state6400 : IntegerCarry := ⟨6616,-17288⟩

private theorem step6400 : IntegerCarry.advance stepPoint Base18.values 256 state6144 = state6400 := by
  decide +kernel

private theorem through6400 : IntegerCarry.advance stepPoint Base18.values 6400 beginState = state6400 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6144 256 beginState).trans
    (by rw [through6144,step6400])

private def state6656 : IntegerCarry := ⟨6872,-11919⟩

private theorem step6656 : IntegerCarry.advance stepPoint Base18.values 256 state6400 = state6656 := by
  decide +kernel

private theorem through6656 : IntegerCarry.advance stepPoint Base18.values 6656 beginState = state6656 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6400 256 beginState).trans
    (by rw [through6400,step6656])

private def state6912 : IntegerCarry := ⟨7128,-9673⟩

private theorem step6912 : IntegerCarry.advance stepPoint Base18.values 256 state6656 = state6912 := by
  decide +kernel

private theorem through6912 : IntegerCarry.advance stepPoint Base18.values 6912 beginState = state6912 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6656 256 beginState).trans
    (by rw [through6656,step6912])

private def state7168 : IntegerCarry := ⟨7384,-10029⟩

private theorem step7168 : IntegerCarry.advance stepPoint Base18.values 256 state6912 = state7168 := by
  decide +kernel

private theorem through7168 : IntegerCarry.advance stepPoint Base18.values 7168 beginState = state7168 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6912 256 beginState).trans
    (by rw [through6912,step7168])

private def state7424 : IntegerCarry := ⟨7643,-7683⟩

private theorem step7424 : IntegerCarry.advance stepPoint Base18.values 256 state7168 = state7424 := by
  decide +kernel

private theorem through7424 : IntegerCarry.advance stepPoint Base18.values 7424 beginState = state7424 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7168 256 beginState).trans
    (by rw [through7168,step7424])

private def state7680 : IntegerCarry := ⟨7917,-6968⟩

private theorem step7680 : IntegerCarry.advance stepPoint Base18.values 256 state7424 = state7680 := by
  decide +kernel

private theorem through7680 : IntegerCarry.advance stepPoint Base18.values 7680 beginState = state7680 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7424 256 beginState).trans
    (by rw [through7424,step7680])

private def state7936 : IntegerCarry := ⟨8211,-12847⟩

private theorem step7936 : IntegerCarry.advance stepPoint Base18.values 256 state7680 = state7936 := by
  decide +kernel

private theorem through7936 : IntegerCarry.advance stepPoint Base18.values 7936 beginState = state7936 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7680 256 beginState).trans
    (by rw [through7680,step7936])

private def state8192 : IntegerCarry := ⟨8528,-17804⟩

private theorem step8192 : IntegerCarry.advance stepPoint Base18.values 256 state7936 = state8192 := by
  decide +kernel

private theorem through8192 : IntegerCarry.advance stepPoint Base18.values 8192 beginState = state8192 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7936 256 beginState).trans
    (by rw [through7936,step8192])

private def state8448 : IntegerCarry := ⟨8871,-23814⟩

private theorem step8448 : IntegerCarry.advance stepPoint Base18.values 256 state8192 = state8448 := by
  decide +kernel

private theorem through8448 : IntegerCarry.advance stepPoint Base18.values 8448 beginState = state8448 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8192 256 beginState).trans
    (by rw [through8192,step8448])

private def state8704 : IntegerCarry := ⟨9242,-27497⟩

private theorem step8704 : IntegerCarry.advance stepPoint Base18.values 256 state8448 = state8704 := by
  decide +kernel

private theorem through8704 : IntegerCarry.advance stepPoint Base18.values 8704 beginState = state8704 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8448 256 beginState).trans
    (by rw [through8448,step8704])

private def state8960 : IntegerCarry := ⟨9646,-28530⟩

private theorem step8960 : IntegerCarry.advance stepPoint Base18.values 256 state8704 = state8960 := by
  decide +kernel

private theorem through8960 : IntegerCarry.advance stepPoint Base18.values 8960 beginState = state8960 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8704 256 beginState).trans
    (by rw [through8704,step8960])

private def state9216 : IntegerCarry := ⟨10087,-25095⟩

private theorem step9216 : IntegerCarry.advance stepPoint Base18.values 256 state8960 = state9216 := by
  decide +kernel

private theorem through9216 : IntegerCarry.advance stepPoint Base18.values 9216 beginState = state9216 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8960 256 beginState).trans
    (by rw [through8960,step9216])

private def state9472 : IntegerCarry := ⟨10570,-21147⟩

private theorem step9472 : IntegerCarry.advance stepPoint Base18.values 256 state9216 = state9472 := by
  decide +kernel

private theorem through9472 : IntegerCarry.advance stepPoint Base18.values 9472 beginState = state9472 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9216 256 beginState).trans
    (by rw [through9216,step9472])

private def state9728 : IntegerCarry := ⟨11101,-21548⟩

private theorem step9728 : IntegerCarry.advance stepPoint Base18.values 256 state9472 = state9728 := by
  decide +kernel

private theorem through9728 : IntegerCarry.advance stepPoint Base18.values 9728 beginState = state9728 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9472 256 beginState).trans
    (by rw [through9472,step9728])

private def state9984 : IntegerCarry := ⟨11689,-16626⟩

private theorem step9984 : IntegerCarry.advance stepPoint Base18.values 256 state9728 = state9984 := by
  decide +kernel

private theorem through9984 : IntegerCarry.advance stepPoint Base18.values 9984 beginState = state9984 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9728 256 beginState).trans
    (by rw [through9728,step9984])

private def state10240 : IntegerCarry := ⟨12342,-15627⟩

private theorem step10240 : IntegerCarry.advance stepPoint Base18.values 256 state9984 = state10240 := by
  decide +kernel

private theorem through10240 : IntegerCarry.advance stepPoint Base18.values 10240 beginState = state10240 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9984 256 beginState).trans
    (by rw [through9984,step10240])

private def state10496 : IntegerCarry := ⟨13073,-20601⟩

private theorem step10496 : IntegerCarry.advance stepPoint Base18.values 256 state10240 = state10496 := by
  decide +kernel

private theorem through10496 : IntegerCarry.advance stepPoint Base18.values 10496 beginState = state10496 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10240 256 beginState).trans
    (by rw [through10240,step10496])

private def state10752 : IntegerCarry := ⟨13896,-31561⟩

private theorem step10752 : IntegerCarry.advance stepPoint Base18.values 256 state10496 = state10752 := by
  decide +kernel

private theorem through10752 : IntegerCarry.advance stepPoint Base18.values 10752 beginState = state10752 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10496 256 beginState).trans
    (by rw [through10496,step10752])

private def state11008 : IntegerCarry := ⟨14829,-41827⟩

private theorem step11008 : IntegerCarry.advance stepPoint Base18.values 256 state10752 = state11008 := by
  decide +kernel

private theorem through11008 : IntegerCarry.advance stepPoint Base18.values 11008 beginState = state11008 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10752 256 beginState).trans
    (by rw [through10752,step11008])

private def state11264 : IntegerCarry := ⟨15897,-46491⟩

private theorem step11264 : IntegerCarry.advance stepPoint Base18.values 256 state11008 = state11264 := by
  decide +kernel

private theorem through11264 : IntegerCarry.advance stepPoint Base18.values 11264 beginState = state11264 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11008 256 beginState).trans
    (by rw [through11008,step11264])

private def state11520 : IntegerCarry := ⟨17131,-29405⟩

private theorem step11520 : IntegerCarry.advance stepPoint Base18.values 256 state11264 = state11520 := by
  decide +kernel

private theorem through11520 : IntegerCarry.advance stepPoint Base18.values 11520 beginState = state11520 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11264 256 beginState).trans
    (by rw [through11264,step11520])

private def state11776 : IntegerCarry := ⟨18572,-18220⟩

private theorem step11776 : IntegerCarry.advance stepPoint Base18.values 256 state11520 = state11776 := by
  decide +kernel

private theorem through11776 : IntegerCarry.advance stepPoint Base18.values 11776 beginState = state11776 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11520 256 beginState).trans
    (by rw [through11520,step11776])

private def state12032 : IntegerCarry := ⟨20278,-46211⟩

private theorem step12032 : IntegerCarry.advance stepPoint Base18.values 256 state11776 = state12032 := by
  decide +kernel

private theorem through12032 : IntegerCarry.advance stepPoint Base18.values 12032 beginState = state12032 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11776 256 beginState).trans
    (by rw [through11776,step12032])

private def state12288 : IntegerCarry := ⟨22329,-49249⟩

private theorem step12288 : IntegerCarry.advance stepPoint Base18.values 256 state12032 = state12288 := by
  decide +kernel

private theorem through12288 : IntegerCarry.advance stepPoint Base18.values 12288 beginState = state12288 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12032 256 beginState).trans
    (by rw [through12032,step12288])

private def state12544 : IntegerCarry := ⟨24841,-61253⟩

private theorem step12544 : IntegerCarry.advance stepPoint Base18.values 256 state12288 = state12544 := by
  decide +kernel

private theorem through12544 : IntegerCarry.advance stepPoint Base18.values 12544 beginState = state12544 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12288 256 beginState).trans
    (by rw [through12288,step12544])

private def state12800 : IntegerCarry := ⟨27991,-47873⟩

private theorem step12800 : IntegerCarry.advance stepPoint Base18.values 256 state12544 = state12800 := by
  decide +kernel

private theorem through12800 : IntegerCarry.advance stepPoint Base18.values 12800 beginState = state12800 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12544 256 beginState).trans
    (by rw [through12544,step12800])

private def state13056 : IntegerCarry := ⟨32055,-55361⟩

private theorem step13056 : IntegerCarry.advance stepPoint Base18.values 256 state12800 = state13056 := by
  decide +kernel

private theorem through13056 : IntegerCarry.advance stepPoint Base18.values 13056 beginState = state13056 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12800 256 beginState).trans
    (by rw [through12800,step13056])

private def state13312 : IntegerCarry := ⟨37501,-96389⟩

private theorem step13312 : IntegerCarry.advance stepPoint Base18.values 256 state13056 = state13312 := by
  decide +kernel

private theorem through13312 : IntegerCarry.advance stepPoint Base18.values 13312 beginState = state13312 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13056 256 beginState).trans
    (by rw [through13056,step13312])

private def state13568 : IntegerCarry := ⟨45175,-70969⟩

private theorem step13568 : IntegerCarry.advance stepPoint Base18.values 256 state13312 = state13568 := by
  decide +kernel

private theorem through13568 : IntegerCarry.advance stepPoint Base18.values 13568 beginState = state13568 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13312 256 beginState).trans
    (by rw [through13312,step13568])

private def state13824 : IntegerCarry := ⟨56797,-136466⟩

private theorem step13824 : IntegerCarry.advance stepPoint Base18.values 256 state13568 = state13824 := by
  decide +kernel

private theorem through13824 : IntegerCarry.advance stepPoint Base18.values 13824 beginState = state13824 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13568 256 beginState).trans
    (by rw [through13568,step13824])

private def state14080 : IntegerCarry := ⟨76472,-138025⟩

private theorem step14080 : IntegerCarry.advance stepPoint Base18.values 256 state13824 = state14080 := by
  decide +kernel

private theorem through14080 : IntegerCarry.advance stepPoint Base18.values 14080 beginState = state14080 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13824 256 beginState).trans
    (by rw [through13824,step14080])

private def state14336 : IntegerCarry := ⟨117004,-215996⟩

private theorem step14336 : IntegerCarry.advance stepPoint Base18.values 256 state14080 = state14336 := by
  decide +kernel

private theorem through14336 : IntegerCarry.advance stepPoint Base18.values 14336 beginState = state14336 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14080 256 beginState).trans
    (by rw [through14080,step14336])

private def state14592 : IntegerCarry := ⟨248955,-494956⟩

private theorem step14592 : IntegerCarry.advance stepPoint Base18.values 256 state14336 = state14592 := by
  decide +kernel

private theorem through14592 : IntegerCarry.advance stepPoint Base18.values 14592 beginState = state14592 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14336 256 beginState).trans
    (by rw [through14336,step14592])

private def state14818 : IntegerCarry := ⟨56512728,-669⟩

private theorem step14818 : IntegerCarry.advance stepPoint Base18.values 226 state14592 = state14818 := by
  decide +kernel

private theorem through14818 : IntegerCarry.advance stepPoint Base18.values 14818 beginState = state14818 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14592 226 beginState).trans
    (by rw [through14592,step14818])

theorem excluded19 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 19 = state14818.value :=
  excluded_of_chunks (rounds:=14818) (by decide) through14818 (by decide)

end term19

namespace term23

private def stepPoint : ℕ := point/23
private def beginState : IntegerCarry := ⟨cutAt point cap/23+1,0⟩

private def state256 : IntegerCarry := ⟨435,655⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨691,620⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨947,-3252⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1203,-2920⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1459,-5033⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨1715,-1302⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨1971,-6717⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨2227,-8528⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2304 : IntegerCarry := ⟨2483,376⟩

private theorem step2304 : IntegerCarry.advance stepPoint Base18.values 256 state2048 = state2304 := by
  decide +kernel

private theorem through2304 : IntegerCarry.advance stepPoint Base18.values 2304 beginState = state2304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 256 beginState).trans
    (by rw [through2048,step2304])

private def state2560 : IntegerCarry := ⟨2739,-3273⟩

private theorem step2560 : IntegerCarry.advance stepPoint Base18.values 256 state2304 = state2560 := by
  decide +kernel

private theorem through2560 : IntegerCarry.advance stepPoint Base18.values 2560 beginState = state2560 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2304 256 beginState).trans
    (by rw [through2304,step2560])

private def state2816 : IntegerCarry := ⟨2995,-9831⟩

private theorem step2816 : IntegerCarry.advance stepPoint Base18.values 256 state2560 = state2816 := by
  decide +kernel

private theorem through2816 : IntegerCarry.advance stepPoint Base18.values 2816 beginState = state2816 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2560 256 beginState).trans
    (by rw [through2560,step2816])

private def state3072 : IntegerCarry := ⟨3251,-10205⟩

private theorem step3072 : IntegerCarry.advance stepPoint Base18.values 256 state2816 = state3072 := by
  decide +kernel

private theorem through3072 : IntegerCarry.advance stepPoint Base18.values 3072 beginState = state3072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2816 256 beginState).trans
    (by rw [through2816,step3072])

private def state3328 : IntegerCarry := ⟨3507,-8836⟩

private theorem step3328 : IntegerCarry.advance stepPoint Base18.values 256 state3072 = state3328 := by
  decide +kernel

private theorem through3328 : IntegerCarry.advance stepPoint Base18.values 3328 beginState = state3328 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3072 256 beginState).trans
    (by rw [through3072,step3328])

private def state3584 : IntegerCarry := ⟨3763,-8891⟩

private theorem step3584 : IntegerCarry.advance stepPoint Base18.values 256 state3328 = state3584 := by
  decide +kernel

private theorem through3584 : IntegerCarry.advance stepPoint Base18.values 3584 beginState = state3584 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3328 256 beginState).trans
    (by rw [through3328,step3584])

private def state3840 : IntegerCarry := ⟨4019,-3280⟩

private theorem step3840 : IntegerCarry.advance stepPoint Base18.values 256 state3584 = state3840 := by
  decide +kernel

private theorem through3840 : IntegerCarry.advance stepPoint Base18.values 3840 beginState = state3840 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3584 256 beginState).trans
    (by rw [through3584,step3840])

private def state4096 : IntegerCarry := ⟨4275,-2634⟩

private theorem step4096 : IntegerCarry.advance stepPoint Base18.values 256 state3840 = state4096 := by
  decide +kernel

private theorem through4096 : IntegerCarry.advance stepPoint Base18.values 4096 beginState = state4096 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3840 256 beginState).trans
    (by rw [through3840,step4096])

private def state4352 : IntegerCarry := ⟨4531,-7957⟩

private theorem step4352 : IntegerCarry.advance stepPoint Base18.values 256 state4096 = state4352 := by
  decide +kernel

private theorem through4352 : IntegerCarry.advance stepPoint Base18.values 4352 beginState = state4352 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4096 256 beginState).trans
    (by rw [through4096,step4352])

private def state4608 : IntegerCarry := ⟨4787,-14872⟩

private theorem step4608 : IntegerCarry.advance stepPoint Base18.values 256 state4352 = state4608 := by
  decide +kernel

private theorem through4608 : IntegerCarry.advance stepPoint Base18.values 4608 beginState = state4608 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4352 256 beginState).trans
    (by rw [through4352,step4608])

private def state4864 : IntegerCarry := ⟨5043,-18782⟩

private theorem step4864 : IntegerCarry.advance stepPoint Base18.values 256 state4608 = state4864 := by
  decide +kernel

private theorem through4864 : IntegerCarry.advance stepPoint Base18.values 4864 beginState = state4864 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4608 256 beginState).trans
    (by rw [through4608,step4864])

private def state5120 : IntegerCarry := ⟨5299,-17923⟩

private theorem step5120 : IntegerCarry.advance stepPoint Base18.values 256 state4864 = state5120 := by
  decide +kernel

private theorem through5120 : IntegerCarry.advance stepPoint Base18.values 5120 beginState = state5120 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4864 256 beginState).trans
    (by rw [through4864,step5120])

private def state5376 : IntegerCarry := ⟨5555,-11991⟩

private theorem step5376 : IntegerCarry.advance stepPoint Base18.values 256 state5120 = state5376 := by
  decide +kernel

private theorem through5376 : IntegerCarry.advance stepPoint Base18.values 5376 beginState = state5376 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5120 256 beginState).trans
    (by rw [through5120,step5376])

private def state5632 : IntegerCarry := ⟨5811,-7722⟩

private theorem step5632 : IntegerCarry.advance stepPoint Base18.values 256 state5376 = state5632 := by
  decide +kernel

private theorem through5632 : IntegerCarry.advance stepPoint Base18.values 5632 beginState = state5632 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5376 256 beginState).trans
    (by rw [through5376,step5632])

private def state5888 : IntegerCarry := ⟨6067,-8306⟩

private theorem step5888 : IntegerCarry.advance stepPoint Base18.values 256 state5632 = state5888 := by
  decide +kernel

private theorem through5888 : IntegerCarry.advance stepPoint Base18.values 5888 beginState = state5888 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5632 256 beginState).trans
    (by rw [through5632,step5888])

private def state6144 : IntegerCarry := ⟨6323,-6255⟩

private theorem step6144 : IntegerCarry.advance stepPoint Base18.values 256 state5888 = state6144 := by
  decide +kernel

private theorem through6144 : IntegerCarry.advance stepPoint Base18.values 6144 beginState = state6144 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5888 256 beginState).trans
    (by rw [through5888,step6144])

private def state6400 : IntegerCarry := ⟨6579,-6255⟩

private theorem step6400 : IntegerCarry.advance stepPoint Base18.values 256 state6144 = state6400 := by
  decide +kernel

private theorem through6400 : IntegerCarry.advance stepPoint Base18.values 6400 beginState = state6400 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6144 256 beginState).trans
    (by rw [through6144,step6400])

private def state6656 : IntegerCarry := ⟨6835,-11493⟩

private theorem step6656 : IntegerCarry.advance stepPoint Base18.values 256 state6400 = state6656 := by
  decide +kernel

private theorem through6656 : IntegerCarry.advance stepPoint Base18.values 6656 beginState = state6656 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6400 256 beginState).trans
    (by rw [through6400,step6656])

private def state6912 : IntegerCarry := ⟨7101,-15812⟩

private theorem step6912 : IntegerCarry.advance stepPoint Base18.values 256 state6656 = state6912 := by
  decide +kernel

private theorem through6912 : IntegerCarry.advance stepPoint Base18.values 6912 beginState = state6912 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6656 256 beginState).trans
    (by rw [through6656,step6912])

private def state7168 : IntegerCarry := ⟨7388,-20832⟩

private theorem step7168 : IntegerCarry.advance stepPoint Base18.values 256 state6912 = state7168 := by
  decide +kernel

private theorem through7168 : IntegerCarry.advance stepPoint Base18.values 7168 beginState = state7168 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6912 256 beginState).trans
    (by rw [through6912,step7168])

private def state7424 : IntegerCarry := ⟨7700,-22808⟩

private theorem step7424 : IntegerCarry.advance stepPoint Base18.values 256 state7168 = state7424 := by
  decide +kernel

private theorem through7424 : IntegerCarry.advance stepPoint Base18.values 7424 beginState = state7424 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7168 256 beginState).trans
    (by rw [through7168,step7424])

private def state7680 : IntegerCarry := ⟨8040,-23324⟩

private theorem step7680 : IntegerCarry.advance stepPoint Base18.values 256 state7424 = state7680 := by
  decide +kernel

private theorem through7680 : IntegerCarry.advance stepPoint Base18.values 7680 beginState = state7680 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7424 256 beginState).trans
    (by rw [through7424,step7680])

private def state7936 : IntegerCarry := ⟨8411,-20209⟩

private theorem step7936 : IntegerCarry.advance stepPoint Base18.values 256 state7680 = state7936 := by
  decide +kernel

private theorem through7936 : IntegerCarry.advance stepPoint Base18.values 7936 beginState = state7936 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7680 256 beginState).trans
    (by rw [through7680,step7936])

private def state8192 : IntegerCarry := ⟨8817,-17517⟩

private theorem step8192 : IntegerCarry.advance stepPoint Base18.values 256 state7936 = state8192 := by
  decide +kernel

private theorem through8192 : IntegerCarry.advance stepPoint Base18.values 8192 beginState = state8192 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7936 256 beginState).trans
    (by rw [through7936,step8192])

private def state8448 : IntegerCarry := ⟨9265,-18192⟩

private theorem step8448 : IntegerCarry.advance stepPoint Base18.values 256 state8192 = state8448 := by
  decide +kernel

private theorem through8448 : IntegerCarry.advance stepPoint Base18.values 8448 beginState = state8448 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8192 256 beginState).trans
    (by rw [through8192,step8448])

private def state8704 : IntegerCarry := ⟨9761,-12790⟩

private theorem step8704 : IntegerCarry.advance stepPoint Base18.values 256 state8448 = state8704 := by
  decide +kernel

private theorem through8704 : IntegerCarry.advance stepPoint Base18.values 8704 beginState = state8704 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8448 256 beginState).trans
    (by rw [through8448,step8704])

private def state8960 : IntegerCarry := ⟨10313,-13348⟩

private theorem step8960 : IntegerCarry.advance stepPoint Base18.values 256 state8704 = state8960 := by
  decide +kernel

private theorem through8960 : IntegerCarry.advance stepPoint Base18.values 8960 beginState = state8960 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8704 256 beginState).trans
    (by rw [through8704,step8960])

private def state9216 : IntegerCarry := ⟨10931,-18458⟩

private theorem step9216 : IntegerCarry.advance stepPoint Base18.values 256 state8960 = state9216 := by
  decide +kernel

private theorem through9216 : IntegerCarry.advance stepPoint Base18.values 9216 beginState = state9216 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8960 256 beginState).trans
    (by rw [through8960,step9216])

private def state9472 : IntegerCarry := ⟨11628,-28038⟩

private theorem step9472 : IntegerCarry.advance stepPoint Base18.values 256 state9216 = state9472 := by
  decide +kernel

private theorem through9472 : IntegerCarry.advance stepPoint Base18.values 9472 beginState = state9472 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9216 256 beginState).trans
    (by rw [through9216,step9472])

private def state9728 : IntegerCarry := ⟨12420,-35694⟩

private theorem step9728 : IntegerCarry.advance stepPoint Base18.values 256 state9472 = state9728 := by
  decide +kernel

private theorem through9728 : IntegerCarry.advance stepPoint Base18.values 9728 beginState = state9728 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9472 256 beginState).trans
    (by rw [through9472,step9728])

private def state9984 : IntegerCarry := ⟨13327,-36687⟩

private theorem step9984 : IntegerCarry.advance stepPoint Base18.values 256 state9728 = state9984 := by
  decide +kernel

private theorem through9984 : IntegerCarry.advance stepPoint Base18.values 9984 beginState = state9984 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9728 256 beginState).trans
    (by rw [through9728,step9984])

private def state10240 : IntegerCarry := ⟨14378,-20136⟩

private theorem step10240 : IntegerCarry.advance stepPoint Base18.values 256 state9984 = state10240 := by
  decide +kernel

private theorem through10240 : IntegerCarry.advance stepPoint Base18.values 10240 beginState = state10240 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9984 256 beginState).trans
    (by rw [through9984,step10240])

private def state10496 : IntegerCarry := ⟨15609,-16709⟩

private theorem step10496 : IntegerCarry.advance stepPoint Base18.values 256 state10240 = state10496 := by
  decide +kernel

private theorem through10496 : IntegerCarry.advance stepPoint Base18.values 10496 beginState = state10496 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10240 256 beginState).trans
    (by rw [through10240,step10496])

private def state10752 : IntegerCarry := ⟨17070,-42994⟩

private theorem step10752 : IntegerCarry.advance stepPoint Base18.values 256 state10496 = state10752 := by
  decide +kernel

private theorem through10752 : IntegerCarry.advance stepPoint Base18.values 10752 beginState = state10752 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10496 256 beginState).trans
    (by rw [through10496,step10752])

private def state11008 : IntegerCarry := ⟨18832,-41502⟩

private theorem step11008 : IntegerCarry.advance stepPoint Base18.values 256 state10752 = state11008 := by
  decide +kernel

private theorem through11008 : IntegerCarry.advance stepPoint Base18.values 11008 beginState = state11008 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10752 256 beginState).trans
    (by rw [through10752,step11008])

private def state11264 : IntegerCarry := ⟨21001,-46543⟩

private theorem step11264 : IntegerCarry.advance stepPoint Base18.values 256 state11008 = state11264 := by
  decide +kernel

private theorem through11264 : IntegerCarry.advance stepPoint Base18.values 11264 beginState = state11264 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11008 256 beginState).trans
    (by rw [through11008,step11264])

private def state11520 : IntegerCarry := ⟨23734,-36577⟩

private theorem step11520 : IntegerCarry.advance stepPoint Base18.values 256 state11264 = state11520 := by
  decide +kernel

private theorem through11520 : IntegerCarry.advance stepPoint Base18.values 11520 beginState = state11520 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11264 256 beginState).trans
    (by rw [through11264,step11520])

private def state11776 : IntegerCarry := ⟨27285,-53497⟩

private theorem step11776 : IntegerCarry.advance stepPoint Base18.values 256 state11520 = state11776 := by
  decide +kernel

private theorem through11776 : IntegerCarry.advance stepPoint Base18.values 11776 beginState = state11776 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11520 256 beginState).trans
    (by rw [through11520,step11776])

private def state12032 : IntegerCarry := ⟨32086,-77860⟩

private theorem step12032 : IntegerCarry.advance stepPoint Base18.values 256 state11776 = state12032 := by
  decide +kernel

private theorem through12032 : IntegerCarry.advance stepPoint Base18.values 12032 beginState = state12032 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11776 256 beginState).trans
    (by rw [through11776,step12032])

private def state12288 : IntegerCarry := ⟨38937,-61867⟩

private theorem step12288 : IntegerCarry.advance stepPoint Base18.values 256 state12032 = state12288 := by
  decide +kernel

private theorem through12288 : IntegerCarry.advance stepPoint Base18.values 12288 beginState = state12288 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12032 256 beginState).trans
    (by rw [through12032,step12288])

private def state12544 : IntegerCarry := ⟨49507,-106401⟩

private theorem step12544 : IntegerCarry.advance stepPoint Base18.values 256 state12288 = state12544 := by
  decide +kernel

private theorem through12544 : IntegerCarry.advance stepPoint Base18.values 12544 beginState = state12544 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12288 256 beginState).trans
    (by rw [through12288,step12544])

private def state12800 : IntegerCarry := ⟨67955,-134216⟩

private theorem step12800 : IntegerCarry.advance stepPoint Base18.values 256 state12544 = state12800 := by
  decide +kernel

private theorem through12800 : IntegerCarry.advance stepPoint Base18.values 12800 beginState = state12800 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12544 256 beginState).trans
    (by rw [through12544,step12800])

private def state13056 : IntegerCarry := ⟨108317,-247486⟩

private theorem step13056 : IntegerCarry.advance stepPoint Base18.values 256 state12800 = state13056 := by
  decide +kernel

private theorem through13056 : IntegerCarry.advance stepPoint Base18.values 13056 beginState = state13056 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12800 256 beginState).trans
    (by rw [through12800,step13056])

private def state13312 : IntegerCarry := ⟨266769,-576799⟩

private theorem step13312 : IntegerCarry.advance stepPoint Base18.values 256 state13056 = state13312 := by
  decide +kernel

private theorem through13312 : IntegerCarry.advance stepPoint Base18.values 13312 beginState = state13312 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13056 256 beginState).trans
    (by rw [through13056,step13312])

private def state13486 : IntegerCarry := ⟨46684428,-523⟩

private theorem step13486 : IntegerCarry.advance stepPoint Base18.values 174 state13312 = state13486 := by
  decide +kernel

private theorem through13486 : IntegerCarry.advance stepPoint Base18.values 13486 beginState = state13486 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13312 174 beginState).trans
    (by rw [through13312,step13486])

theorem excluded23 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 23 = state13486.value :=
  excluded_of_chunks (rounds:=13486) (by decide) through13486 (by decide)

end term23

private def cacheWords : ℕ → ℤ
  | 19 => -669
  | 23 => -523
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 19≤k) (hi : k≤24) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term19.excluded19
  · exact ((by decide +kernel : ¬IsPrimePow 20) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 21) power).elim
  · exact ((by decide +kernel : ¬IsPrimePow 22) power).elim
  · exact term23.excluded23
  · exact ((by decide +kernel : ¬IsPrimePow 24) power).elim

private def cachedStep := cutSmallCached point cap 19 24 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=19) (last:=24)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small24 : PsiCarry := cutState% cachedStep, 6, small18

private theorem checked : walk cachedStep 6 small18 = small24 := by
  decide +kernel

theorem smallCorrect24 : SmallCorrect point cap small24 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 6 smallCorrect18
  rwa [checked] at exactState

#print axioms smallCorrect24

end OppermannP2.MobiusChebyshev.Anchor30.Cut
