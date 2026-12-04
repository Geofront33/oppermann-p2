import OppermannP2.Analytic.MobiusPsiCut30Bank
import OppermannP2.Analytic.MobiusQuotientChunks
import OppermannP2.Analytic.MobiusPsiCut30SmallThrough6

namespace OppermannP2.MobiusChebyshev.Anchor30.Cut

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000


open private OppermannP2.MobiusChebyshev.excluded from OppermannP2.Analytic.MobiusCutReplay

namespace term7

private def stepPoint : ℕ := point/7
private def beginState : IntegerCarry := ⟨cutAt point cap/7+1,0⟩

private def state256 : IntegerCarry := ⟨842,-3950⟩

private theorem step256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 := by
  decide +kernel

private theorem through256 : IntegerCarry.advance stepPoint Base18.values 256 beginState = state256 :=
  step256

private def state512 : IntegerCarry := ⟨1098,-7383⟩

private theorem step512 : IntegerCarry.advance stepPoint Base18.values 256 state256 = state512 := by
  decide +kernel

private theorem through512 : IntegerCarry.advance stepPoint Base18.values 512 beginState = state512 :=
  (IntegerCarry.advance_add stepPoint Base18.values 256 256 beginState).trans
    (by rw [through256,step512])

private def state768 : IntegerCarry := ⟨1354,1004⟩

private theorem step768 : IntegerCarry.advance stepPoint Base18.values 256 state512 = state768 := by
  decide +kernel

private theorem through768 : IntegerCarry.advance stepPoint Base18.values 768 beginState = state768 :=
  (IntegerCarry.advance_add stepPoint Base18.values 512 256 beginState).trans
    (by rw [through512,step768])

private def state1024 : IntegerCarry := ⟨1610,-7151⟩

private theorem step1024 : IntegerCarry.advance stepPoint Base18.values 256 state768 = state1024 := by
  decide +kernel

private theorem through1024 : IntegerCarry.advance stepPoint Base18.values 1024 beginState = state1024 :=
  (IntegerCarry.advance_add stepPoint Base18.values 768 256 beginState).trans
    (by rw [through768,step1024])

private def state1280 : IntegerCarry := ⟨1866,-8528⟩

private theorem step1280 : IntegerCarry.advance stepPoint Base18.values 256 state1024 = state1280 := by
  decide +kernel

private theorem through1280 : IntegerCarry.advance stepPoint Base18.values 1280 beginState = state1280 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1024 256 beginState).trans
    (by rw [through1024,step1280])

private def state1536 : IntegerCarry := ⟨2122,-5043⟩

private theorem step1536 : IntegerCarry.advance stepPoint Base18.values 256 state1280 = state1536 := by
  decide +kernel

private theorem through1536 : IntegerCarry.advance stepPoint Base18.values 1536 beginState = state1536 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1280 256 beginState).trans
    (by rw [through1280,step1536])

private def state1792 : IntegerCarry := ⟨2378,3790⟩

private theorem step1792 : IntegerCarry.advance stepPoint Base18.values 256 state1536 = state1792 := by
  decide +kernel

private theorem through1792 : IntegerCarry.advance stepPoint Base18.values 1792 beginState = state1792 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1536 256 beginState).trans
    (by rw [through1536,step1792])

private def state2048 : IntegerCarry := ⟨2634,-13380⟩

private theorem step2048 : IntegerCarry.advance stepPoint Base18.values 256 state1792 = state2048 := by
  decide +kernel

private theorem through2048 : IntegerCarry.advance stepPoint Base18.values 2048 beginState = state2048 :=
  (IntegerCarry.advance_add stepPoint Base18.values 1792 256 beginState).trans
    (by rw [through1792,step2048])

private def state2304 : IntegerCarry := ⟨2890,-15538⟩

private theorem step2304 : IntegerCarry.advance stepPoint Base18.values 256 state2048 = state2304 := by
  decide +kernel

private theorem through2304 : IntegerCarry.advance stepPoint Base18.values 2304 beginState = state2304 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2048 256 beginState).trans
    (by rw [through2048,step2304])

private def state2560 : IntegerCarry := ⟨3146,-8170⟩

private theorem step2560 : IntegerCarry.advance stepPoint Base18.values 256 state2304 = state2560 := by
  decide +kernel

private theorem through2560 : IntegerCarry.advance stepPoint Base18.values 2560 beginState = state2560 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2304 256 beginState).trans
    (by rw [through2304,step2560])

private def state2816 : IntegerCarry := ⟨3402,2533⟩

private theorem step2816 : IntegerCarry.advance stepPoint Base18.values 256 state2560 = state2816 := by
  decide +kernel

private theorem through2816 : IntegerCarry.advance stepPoint Base18.values 2816 beginState = state2816 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2560 256 beginState).trans
    (by rw [through2560,step2816])

private def state3072 : IntegerCarry := ⟨3658,-6321⟩

private theorem step3072 : IntegerCarry.advance stepPoint Base18.values 256 state2816 = state3072 := by
  decide +kernel

private theorem through3072 : IntegerCarry.advance stepPoint Base18.values 3072 beginState = state3072 :=
  (IntegerCarry.advance_add stepPoint Base18.values 2816 256 beginState).trans
    (by rw [through2816,step3072])

private def state3328 : IntegerCarry := ⟨3914,-9180⟩

private theorem step3328 : IntegerCarry.advance stepPoint Base18.values 256 state3072 = state3328 := by
  decide +kernel

private theorem through3328 : IntegerCarry.advance stepPoint Base18.values 3328 beginState = state3328 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3072 256 beginState).trans
    (by rw [through3072,step3328])

private def state3584 : IntegerCarry := ⟨4170,-14955⟩

private theorem step3584 : IntegerCarry.advance stepPoint Base18.values 256 state3328 = state3584 := by
  decide +kernel

private theorem through3584 : IntegerCarry.advance stepPoint Base18.values 3584 beginState = state3584 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3328 256 beginState).trans
    (by rw [through3328,step3584])

private def state3840 : IntegerCarry := ⟨4426,-18703⟩

private theorem step3840 : IntegerCarry.advance stepPoint Base18.values 256 state3584 = state3840 := by
  decide +kernel

private theorem through3840 : IntegerCarry.advance stepPoint Base18.values 3840 beginState = state3840 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3584 256 beginState).trans
    (by rw [through3584,step3840])

private def state4096 : IntegerCarry := ⟨4682,-21178⟩

private theorem step4096 : IntegerCarry.advance stepPoint Base18.values 256 state3840 = state4096 := by
  decide +kernel

private theorem through4096 : IntegerCarry.advance stepPoint Base18.values 4096 beginState = state4096 :=
  (IntegerCarry.advance_add stepPoint Base18.values 3840 256 beginState).trans
    (by rw [through3840,step4096])

private def state4352 : IntegerCarry := ⟨4938,-9469⟩

private theorem step4352 : IntegerCarry.advance stepPoint Base18.values 256 state4096 = state4352 := by
  decide +kernel

private theorem through4352 : IntegerCarry.advance stepPoint Base18.values 4352 beginState = state4352 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4096 256 beginState).trans
    (by rw [through4096,step4352])

private def state4608 : IntegerCarry := ⟨5194,-3310⟩

private theorem step4608 : IntegerCarry.advance stepPoint Base18.values 256 state4352 = state4608 := by
  decide +kernel

private theorem through4608 : IntegerCarry.advance stepPoint Base18.values 4608 beginState = state4608 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4352 256 beginState).trans
    (by rw [through4352,step4608])

private def state4864 : IntegerCarry := ⟨5450,-5040⟩

private theorem step4864 : IntegerCarry.advance stepPoint Base18.values 256 state4608 = state4864 := by
  decide +kernel

private theorem through4864 : IntegerCarry.advance stepPoint Base18.values 4864 beginState = state4864 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4608 256 beginState).trans
    (by rw [through4608,step4864])

private def state5120 : IntegerCarry := ⟨5706,-5146⟩

private theorem step5120 : IntegerCarry.advance stepPoint Base18.values 256 state4864 = state5120 := by
  decide +kernel

private theorem through5120 : IntegerCarry.advance stepPoint Base18.values 5120 beginState = state5120 :=
  (IntegerCarry.advance_add stepPoint Base18.values 4864 256 beginState).trans
    (by rw [through4864,step5120])

private def state5376 : IntegerCarry := ⟨5962,-5294⟩

private theorem step5376 : IntegerCarry.advance stepPoint Base18.values 256 state5120 = state5376 := by
  decide +kernel

private theorem through5376 : IntegerCarry.advance stepPoint Base18.values 5376 beginState = state5376 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5120 256 beginState).trans
    (by rw [through5120,step5376])

private def state5632 : IntegerCarry := ⟨6218,-8959⟩

private theorem step5632 : IntegerCarry.advance stepPoint Base18.values 256 state5376 = state5632 := by
  decide +kernel

private theorem through5632 : IntegerCarry.advance stepPoint Base18.values 5632 beginState = state5632 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5376 256 beginState).trans
    (by rw [through5376,step5632])

private def state5888 : IntegerCarry := ⟨6474,-21915⟩

private theorem step5888 : IntegerCarry.advance stepPoint Base18.values 256 state5632 = state5888 := by
  decide +kernel

private theorem through5888 : IntegerCarry.advance stepPoint Base18.values 5888 beginState = state5888 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5632 256 beginState).trans
    (by rw [through5632,step5888])

private def state6144 : IntegerCarry := ⟨6730,-29548⟩

private theorem step6144 : IntegerCarry.advance stepPoint Base18.values 256 state5888 = state6144 := by
  decide +kernel

private theorem through6144 : IntegerCarry.advance stepPoint Base18.values 6144 beginState = state6144 :=
  (IntegerCarry.advance_add stepPoint Base18.values 5888 256 beginState).trans
    (by rw [through5888,step6144])

private def state6400 : IntegerCarry := ⟨6986,-34250⟩

private theorem step6400 : IntegerCarry.advance stepPoint Base18.values 256 state6144 = state6400 := by
  decide +kernel

private theorem through6400 : IntegerCarry.advance stepPoint Base18.values 6400 beginState = state6400 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6144 256 beginState).trans
    (by rw [through6144,step6400])

private def state6656 : IntegerCarry := ⟨7242,-30580⟩

private theorem step6656 : IntegerCarry.advance stepPoint Base18.values 256 state6400 = state6656 := by
  decide +kernel

private theorem through6656 : IntegerCarry.advance stepPoint Base18.values 6656 beginState = state6656 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6400 256 beginState).trans
    (by rw [through6400,step6656])

private def state6912 : IntegerCarry := ⟨7498,-21066⟩

private theorem step6912 : IntegerCarry.advance stepPoint Base18.values 256 state6656 = state6912 := by
  decide +kernel

private theorem through6912 : IntegerCarry.advance stepPoint Base18.values 6912 beginState = state6912 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6656 256 beginState).trans
    (by rw [through6656,step6912])

private def state7168 : IntegerCarry := ⟨7754,-13604⟩

private theorem step7168 : IntegerCarry.advance stepPoint Base18.values 256 state6912 = state7168 := by
  decide +kernel

private theorem through7168 : IntegerCarry.advance stepPoint Base18.values 7168 beginState = state7168 :=
  (IntegerCarry.advance_add stepPoint Base18.values 6912 256 beginState).trans
    (by rw [through6912,step7168])

private def state7424 : IntegerCarry := ⟨8010,-3333⟩

private theorem step7424 : IntegerCarry.advance stepPoint Base18.values 256 state7168 = state7424 := by
  decide +kernel

private theorem through7424 : IntegerCarry.advance stepPoint Base18.values 7424 beginState = state7424 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7168 256 beginState).trans
    (by rw [through7168,step7424])

private def state7680 : IntegerCarry := ⟨8266,475⟩

private theorem step7680 : IntegerCarry.advance stepPoint Base18.values 256 state7424 = state7680 := by
  decide +kernel

private theorem through7680 : IntegerCarry.advance stepPoint Base18.values 7680 beginState = state7680 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7424 256 beginState).trans
    (by rw [through7424,step7680])

private def state7936 : IntegerCarry := ⟨8522,-4138⟩

private theorem step7936 : IntegerCarry.advance stepPoint Base18.values 256 state7680 = state7936 := by
  decide +kernel

private theorem through7936 : IntegerCarry.advance stepPoint Base18.values 7936 beginState = state7936 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7680 256 beginState).trans
    (by rw [through7680,step7936])

private def state8192 : IntegerCarry := ⟨8778,-6413⟩

private theorem step8192 : IntegerCarry.advance stepPoint Base18.values 256 state7936 = state8192 := by
  decide +kernel

private theorem through8192 : IntegerCarry.advance stepPoint Base18.values 8192 beginState = state8192 :=
  (IntegerCarry.advance_add stepPoint Base18.values 7936 256 beginState).trans
    (by rw [through7936,step8192])

private def state8448 : IntegerCarry := ⟨9034,-11431⟩

private theorem step8448 : IntegerCarry.advance stepPoint Base18.values 256 state8192 = state8448 := by
  decide +kernel

private theorem through8448 : IntegerCarry.advance stepPoint Base18.values 8448 beginState = state8448 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8192 256 beginState).trans
    (by rw [through8192,step8448])

private def state8704 : IntegerCarry := ⟨9290,-16623⟩

private theorem step8704 : IntegerCarry.advance stepPoint Base18.values 256 state8448 = state8704 := by
  decide +kernel

private theorem through8704 : IntegerCarry.advance stepPoint Base18.values 8704 beginState = state8704 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8448 256 beginState).trans
    (by rw [through8448,step8704])

private def state8960 : IntegerCarry := ⟨9546,-25191⟩

private theorem step8960 : IntegerCarry.advance stepPoint Base18.values 256 state8704 = state8960 := by
  decide +kernel

private theorem through8960 : IntegerCarry.advance stepPoint Base18.values 8960 beginState = state8960 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8704 256 beginState).trans
    (by rw [through8704,step8960])

private def state9216 : IntegerCarry := ⟨9802,-31442⟩

private theorem step9216 : IntegerCarry.advance stepPoint Base18.values 256 state8960 = state9216 := by
  decide +kernel

private theorem through9216 : IntegerCarry.advance stepPoint Base18.values 9216 beginState = state9216 :=
  (IntegerCarry.advance_add stepPoint Base18.values 8960 256 beginState).trans
    (by rw [through8960,step9216])

private def state9472 : IntegerCarry := ⟨10058,-34049⟩

private theorem step9472 : IntegerCarry.advance stepPoint Base18.values 256 state9216 = state9472 := by
  decide +kernel

private theorem through9472 : IntegerCarry.advance stepPoint Base18.values 9472 beginState = state9472 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9216 256 beginState).trans
    (by rw [through9216,step9472])

private def state9728 : IntegerCarry := ⟨10314,-35043⟩

private theorem step9728 : IntegerCarry.advance stepPoint Base18.values 256 state9472 = state9728 := by
  decide +kernel

private theorem through9728 : IntegerCarry.advance stepPoint Base18.values 9728 beginState = state9728 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9472 256 beginState).trans
    (by rw [through9472,step9728])

private def state9984 : IntegerCarry := ⟨10570,-35085⟩

private theorem step9984 : IntegerCarry.advance stepPoint Base18.values 256 state9728 = state9984 := by
  decide +kernel

private theorem through9984 : IntegerCarry.advance stepPoint Base18.values 9984 beginState = state9984 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9728 256 beginState).trans
    (by rw [through9728,step9984])

private def state10240 : IntegerCarry := ⟨10826,-30825⟩

private theorem step10240 : IntegerCarry.advance stepPoint Base18.values 256 state9984 = state10240 := by
  decide +kernel

private theorem through10240 : IntegerCarry.advance stepPoint Base18.values 10240 beginState = state10240 :=
  (IntegerCarry.advance_add stepPoint Base18.values 9984 256 beginState).trans
    (by rw [through9984,step10240])

private def state10496 : IntegerCarry := ⟨11082,-28588⟩

private theorem step10496 : IntegerCarry.advance stepPoint Base18.values 256 state10240 = state10496 := by
  decide +kernel

private theorem through10496 : IntegerCarry.advance stepPoint Base18.values 10496 beginState = state10496 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10240 256 beginState).trans
    (by rw [through10240,step10496])

private def state10752 : IntegerCarry := ⟨11338,-27891⟩

private theorem step10752 : IntegerCarry.advance stepPoint Base18.values 256 state10496 = state10752 := by
  decide +kernel

private theorem through10752 : IntegerCarry.advance stepPoint Base18.values 10752 beginState = state10752 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10496 256 beginState).trans
    (by rw [through10496,step10752])

private def state11008 : IntegerCarry := ⟨11594,-30035⟩

private theorem step11008 : IntegerCarry.advance stepPoint Base18.values 256 state10752 = state11008 := by
  decide +kernel

private theorem through11008 : IntegerCarry.advance stepPoint Base18.values 11008 beginState = state11008 :=
  (IntegerCarry.advance_add stepPoint Base18.values 10752 256 beginState).trans
    (by rw [through10752,step11008])

private def state11264 : IntegerCarry := ⟨11850,-32512⟩

private theorem step11264 : IntegerCarry.advance stepPoint Base18.values 256 state11008 = state11264 := by
  decide +kernel

private theorem through11264 : IntegerCarry.advance stepPoint Base18.values 11264 beginState = state11264 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11008 256 beginState).trans
    (by rw [through11008,step11264])

private def state11520 : IntegerCarry := ⟨12106,-31033⟩

private theorem step11520 : IntegerCarry.advance stepPoint Base18.values 256 state11264 = state11520 := by
  decide +kernel

private theorem through11520 : IntegerCarry.advance stepPoint Base18.values 11520 beginState = state11520 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11264 256 beginState).trans
    (by rw [through11264,step11520])

private def state11776 : IntegerCarry := ⟨12362,-29163⟩

private theorem step11776 : IntegerCarry.advance stepPoint Base18.values 256 state11520 = state11776 := by
  decide +kernel

private theorem through11776 : IntegerCarry.advance stepPoint Base18.values 11776 beginState = state11776 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11520 256 beginState).trans
    (by rw [through11520,step11776])

private def state12032 : IntegerCarry := ⟨12622,-24502⟩

private theorem step12032 : IntegerCarry.advance stepPoint Base18.values 256 state11776 = state12032 := by
  decide +kernel

private theorem through12032 : IntegerCarry.advance stepPoint Base18.values 12032 beginState = state12032 :=
  (IntegerCarry.advance_add stepPoint Base18.values 11776 256 beginState).trans
    (by rw [through11776,step12032])

private def state12288 : IntegerCarry := ⟨12894,-19316⟩

private theorem step12288 : IntegerCarry.advance stepPoint Base18.values 256 state12032 = state12288 := by
  decide +kernel

private theorem through12288 : IntegerCarry.advance stepPoint Base18.values 12288 beginState = state12288 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12032 256 beginState).trans
    (by rw [through12032,step12288])

private def state12544 : IntegerCarry := ⟨13177,-11050⟩

private theorem step12544 : IntegerCarry.advance stepPoint Base18.values 256 state12288 = state12544 := by
  decide +kernel

private theorem through12544 : IntegerCarry.advance stepPoint Base18.values 12544 beginState = state12544 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12288 256 beginState).trans
    (by rw [through12288,step12544])

private def state12800 : IntegerCarry := ⟨13474,-7448⟩

private theorem step12800 : IntegerCarry.advance stepPoint Base18.values 256 state12544 = state12800 := by
  decide +kernel

private theorem through12800 : IntegerCarry.advance stepPoint Base18.values 12800 beginState = state12800 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12544 256 beginState).trans
    (by rw [through12544,step12800])

private def state13056 : IntegerCarry := ⟨13784,-7294⟩

private theorem step13056 : IntegerCarry.advance stepPoint Base18.values 256 state12800 = state13056 := by
  decide +kernel

private theorem through13056 : IntegerCarry.advance stepPoint Base18.values 13056 beginState = state13056 :=
  (IntegerCarry.advance_add stepPoint Base18.values 12800 256 beginState).trans
    (by rw [through12800,step13056])

private def state13312 : IntegerCarry := ⟨14108,-9110⟩

private theorem step13312 : IntegerCarry.advance stepPoint Base18.values 256 state13056 = state13312 := by
  decide +kernel

private theorem through13312 : IntegerCarry.advance stepPoint Base18.values 13312 beginState = state13312 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13056 256 beginState).trans
    (by rw [through13056,step13312])

private def state13568 : IntegerCarry := ⟨14448,-15012⟩

private theorem step13568 : IntegerCarry.advance stepPoint Base18.values 256 state13312 = state13568 := by
  decide +kernel

private theorem through13568 : IntegerCarry.advance stepPoint Base18.values 13568 beginState = state13568 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13312 256 beginState).trans
    (by rw [through13312,step13568])

private def state13824 : IntegerCarry := ⟨14805,-23431⟩

private theorem step13824 : IntegerCarry.advance stepPoint Base18.values 256 state13568 = state13824 := by
  decide +kernel

private theorem through13824 : IntegerCarry.advance stepPoint Base18.values 13824 beginState = state13824 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13568 256 beginState).trans
    (by rw [through13568,step13824])

private def state14080 : IntegerCarry := ⟨15180,-32034⟩

private theorem step14080 : IntegerCarry.advance stepPoint Base18.values 256 state13824 = state14080 := by
  decide +kernel

private theorem through14080 : IntegerCarry.advance stepPoint Base18.values 14080 beginState = state14080 :=
  (IntegerCarry.advance_add stepPoint Base18.values 13824 256 beginState).trans
    (by rw [through13824,step14080])

private def state14336 : IntegerCarry := ⟨15575,-43489⟩

private theorem step14336 : IntegerCarry.advance stepPoint Base18.values 256 state14080 = state14336 := by
  decide +kernel

private theorem through14336 : IntegerCarry.advance stepPoint Base18.values 14336 beginState = state14336 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14080 256 beginState).trans
    (by rw [through14080,step14336])

private def state14592 : IntegerCarry := ⟨15990,-54668⟩

private theorem step14592 : IntegerCarry.advance stepPoint Base18.values 256 state14336 = state14592 := by
  decide +kernel

private theorem through14592 : IntegerCarry.advance stepPoint Base18.values 14592 beginState = state14592 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14336 256 beginState).trans
    (by rw [through14336,step14592])

private def state14848 : IntegerCarry := ⟨16429,-61093⟩

private theorem step14848 : IntegerCarry.advance stepPoint Base18.values 256 state14592 = state14848 := by
  decide +kernel

private theorem through14848 : IntegerCarry.advance stepPoint Base18.values 14848 beginState = state14848 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14592 256 beginState).trans
    (by rw [through14592,step14848])

private def state15104 : IntegerCarry := ⟨16892,-61102⟩

private theorem step15104 : IntegerCarry.advance stepPoint Base18.values 256 state14848 = state15104 := by
  decide +kernel

private theorem through15104 : IntegerCarry.advance stepPoint Base18.values 15104 beginState = state15104 :=
  (IntegerCarry.advance_add stepPoint Base18.values 14848 256 beginState).trans
    (by rw [through14848,step15104])

private def state15360 : IntegerCarry := ⟨17382,-59096⟩

private theorem step15360 : IntegerCarry.advance stepPoint Base18.values 256 state15104 = state15360 := by
  decide +kernel

private theorem through15360 : IntegerCarry.advance stepPoint Base18.values 15360 beginState = state15360 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15104 256 beginState).trans
    (by rw [through15104,step15360])

private def state15616 : IntegerCarry := ⟨17901,-48586⟩

private theorem step15616 : IntegerCarry.advance stepPoint Base18.values 256 state15360 = state15616 := by
  decide +kernel

private theorem through15616 : IntegerCarry.advance stepPoint Base18.values 15616 beginState = state15616 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15360 256 beginState).trans
    (by rw [through15360,step15616])

private def state15872 : IntegerCarry := ⟨18453,-35421⟩

private theorem step15872 : IntegerCarry.advance stepPoint Base18.values 256 state15616 = state15872 := by
  decide +kernel

private theorem through15872 : IntegerCarry.advance stepPoint Base18.values 15872 beginState = state15872 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15616 256 beginState).trans
    (by rw [through15616,step15872])

private def state16128 : IntegerCarry := ⟨19039,-25741⟩

private theorem step16128 : IntegerCarry.advance stepPoint Base18.values 256 state15872 = state16128 := by
  decide +kernel

private theorem through16128 : IntegerCarry.advance stepPoint Base18.values 16128 beginState = state16128 :=
  (IntegerCarry.advance_add stepPoint Base18.values 15872 256 beginState).trans
    (by rw [through15872,step16128])

private def state16384 : IntegerCarry := ⟨19664,-26065⟩

private theorem step16384 : IntegerCarry.advance stepPoint Base18.values 256 state16128 = state16384 := by
  decide +kernel

private theorem through16384 : IntegerCarry.advance stepPoint Base18.values 16384 beginState = state16384 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16128 256 beginState).trans
    (by rw [through16128,step16384])

private def state16640 : IntegerCarry := ⟨20331,-26757⟩

private theorem step16640 : IntegerCarry.advance stepPoint Base18.values 256 state16384 = state16640 := by
  decide +kernel

private theorem through16640 : IntegerCarry.advance stepPoint Base18.values 16640 beginState = state16640 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16384 256 beginState).trans
    (by rw [through16384,step16640])

private def state16896 : IntegerCarry := ⟨21045,-18635⟩

private theorem step16896 : IntegerCarry.advance stepPoint Base18.values 256 state16640 = state16896 := by
  decide +kernel

private theorem through16896 : IntegerCarry.advance stepPoint Base18.values 16896 beginState = state16896 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16640 256 beginState).trans
    (by rw [through16640,step16896])

private def state17152 : IntegerCarry := ⟨21811,-24655⟩

private theorem step17152 : IntegerCarry.advance stepPoint Base18.values 256 state16896 = state17152 := by
  decide +kernel

private theorem through17152 : IntegerCarry.advance stepPoint Base18.values 17152 beginState = state17152 :=
  (IntegerCarry.advance_add stepPoint Base18.values 16896 256 beginState).trans
    (by rw [through16896,step17152])

private def state17408 : IntegerCarry := ⟨22635,-40387⟩

private theorem step17408 : IntegerCarry.advance stepPoint Base18.values 256 state17152 = state17408 := by
  decide +kernel

private theorem through17408 : IntegerCarry.advance stepPoint Base18.values 17408 beginState = state17408 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17152 256 beginState).trans
    (by rw [through17152,step17408])

private def state17664 : IntegerCarry := ⟨23523,-54449⟩

private theorem step17664 : IntegerCarry.advance stepPoint Base18.values 256 state17408 = state17664 := by
  decide +kernel

private theorem through17664 : IntegerCarry.advance stepPoint Base18.values 17664 beginState = state17664 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17408 256 beginState).trans
    (by rw [through17408,step17664])

private def state17920 : IntegerCarry := ⟨24484,-71222⟩

private theorem step17920 : IntegerCarry.advance stepPoint Base18.values 256 state17664 = state17920 := by
  decide +kernel

private theorem through17920 : IntegerCarry.advance stepPoint Base18.values 17920 beginState = state17920 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17664 256 beginState).trans
    (by rw [through17664,step17920])

private def state18176 : IntegerCarry := ⟨25527,-74199⟩

private theorem step18176 : IntegerCarry.advance stepPoint Base18.values 256 state17920 = state18176 := by
  decide +kernel

private theorem through18176 : IntegerCarry.advance stepPoint Base18.values 18176 beginState = state18176 :=
  (IntegerCarry.advance_add stepPoint Base18.values 17920 256 beginState).trans
    (by rw [through17920,step18176])

private def state18432 : IntegerCarry := ⟨26663,-74912⟩

private theorem step18432 : IntegerCarry.advance stepPoint Base18.values 256 state18176 = state18432 := by
  decide +kernel

private theorem through18432 : IntegerCarry.advance stepPoint Base18.values 18432 beginState = state18432 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18176 256 beginState).trans
    (by rw [through18176,step18432])

private def state18688 : IntegerCarry := ⟨27905,-64258⟩

private theorem step18688 : IntegerCarry.advance stepPoint Base18.values 256 state18432 = state18688 := by
  decide +kernel

private theorem through18688 : IntegerCarry.advance stepPoint Base18.values 18688 beginState = state18688 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18432 256 beginState).trans
    (by rw [through18432,step18688])

private def state18944 : IntegerCarry := ⟨29268,-57247⟩

private theorem step18944 : IntegerCarry.advance stepPoint Base18.values 256 state18688 = state18944 := by
  decide +kernel

private theorem through18944 : IntegerCarry.advance stepPoint Base18.values 18944 beginState = state18944 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18688 256 beginState).trans
    (by rw [through18688,step18944])

private def state19200 : IntegerCarry := ⟨30771,-59251⟩

private theorem step19200 : IntegerCarry.advance stepPoint Base18.values 256 state18944 = state19200 := by
  decide +kernel

private theorem through19200 : IntegerCarry.advance stepPoint Base18.values 19200 beginState = state19200 :=
  (IntegerCarry.advance_add stepPoint Base18.values 18944 256 beginState).trans
    (by rw [through18944,step19200])

private def state19456 : IntegerCarry := ⟨32437,-40313⟩

private theorem step19456 : IntegerCarry.advance stepPoint Base18.values 256 state19200 = state19456 := by
  decide +kernel

private theorem through19456 : IntegerCarry.advance stepPoint Base18.values 19456 beginState = state19456 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19200 256 beginState).trans
    (by rw [through19200,step19456])

private def state19712 : IntegerCarry := ⟨34293,-45845⟩

private theorem step19712 : IntegerCarry.advance stepPoint Base18.values 256 state19456 = state19712 := by
  decide +kernel

private theorem through19712 : IntegerCarry.advance stepPoint Base18.values 19712 beginState = state19712 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19456 256 beginState).trans
    (by rw [through19456,step19712])

private def state19968 : IntegerCarry := ⟨36375,-67033⟩

private theorem step19968 : IntegerCarry.advance stepPoint Base18.values 256 state19712 = state19968 := by
  decide +kernel

private theorem through19968 : IntegerCarry.advance stepPoint Base18.values 19968 beginState = state19968 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19712 256 beginState).trans
    (by rw [through19712,step19968])

private def state20224 : IntegerCarry := ⟨38726,-97957⟩

private theorem step20224 : IntegerCarry.advance stepPoint Base18.values 256 state19968 = state20224 := by
  decide +kernel

private theorem through20224 : IntegerCarry.advance stepPoint Base18.values 20224 beginState = state20224 :=
  (IntegerCarry.advance_add stepPoint Base18.values 19968 256 beginState).trans
    (by rw [through19968,step20224])

private def state20480 : IntegerCarry := ⟨41402,-121884⟩

private theorem step20480 : IntegerCarry.advance stepPoint Base18.values 256 state20224 = state20480 := by
  decide +kernel

private theorem through20480 : IntegerCarry.advance stepPoint Base18.values 20480 beginState = state20480 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20224 256 beginState).trans
    (by rw [through20224,step20480])

private def state20736 : IntegerCarry := ⟨44475,-112109⟩

private theorem step20736 : IntegerCarry.advance stepPoint Base18.values 256 state20480 = state20736 := by
  decide +kernel

private theorem through20736 : IntegerCarry.advance stepPoint Base18.values 20736 beginState = state20736 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20480 256 beginState).trans
    (by rw [through20480,step20736])

private def state20992 : IntegerCarry := ⟨48040,-55914⟩

private theorem step20992 : IntegerCarry.advance stepPoint Base18.values 256 state20736 = state20992 := by
  decide +kernel

private theorem through20992 : IntegerCarry.advance stepPoint Base18.values 20992 beginState = state20992 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20736 256 beginState).trans
    (by rw [through20736,step20992])

private def state21248 : IntegerCarry := ⟨52228,-68425⟩

private theorem step21248 : IntegerCarry.advance stepPoint Base18.values 256 state20992 = state21248 := by
  decide +kernel

private theorem through21248 : IntegerCarry.advance stepPoint Base18.values 21248 beginState = state21248 :=
  (IntegerCarry.advance_add stepPoint Base18.values 20992 256 beginState).trans
    (by rw [through20992,step21248])

private def state21504 : IntegerCarry := ⟨57215,-148219⟩

private theorem step21504 : IntegerCarry.advance stepPoint Base18.values 256 state21248 = state21504 := by
  decide +kernel

private theorem through21504 : IntegerCarry.advance stepPoint Base18.values 21504 beginState = state21504 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21248 256 beginState).trans
    (by rw [through21248,step21504])

private def state21760 : IntegerCarry := ⟨63255,-150840⟩

private theorem step21760 : IntegerCarry.advance stepPoint Base18.values 256 state21504 = state21760 := by
  decide +kernel

private theorem through21760 : IntegerCarry.advance stepPoint Base18.values 21760 beginState = state21760 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21504 256 beginState).trans
    (by rw [through21504,step21760])

private def state22016 : IntegerCarry := ⟨70721,-142114⟩

private theorem step22016 : IntegerCarry.advance stepPoint Base18.values 256 state21760 = state22016 := by
  decide +kernel

private theorem through22016 : IntegerCarry.advance stepPoint Base18.values 22016 beginState = state22016 :=
  (IntegerCarry.advance_add stepPoint Base18.values 21760 256 beginState).trans
    (by rw [through21760,step22016])

private def state22272 : IntegerCarry := ⟨80184,-120063⟩

private theorem step22272 : IntegerCarry.advance stepPoint Base18.values 256 state22016 = state22272 := by
  decide +kernel

private theorem through22272 : IntegerCarry.advance stepPoint Base18.values 22272 beginState = state22272 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22016 256 beginState).trans
    (by rw [through22016,step22272])

private def state22528 : IntegerCarry := ⟨92572,-208645⟩

private theorem step22528 : IntegerCarry.advance stepPoint Base18.values 256 state22272 = state22528 := by
  decide +kernel

private theorem through22528 : IntegerCarry.advance stepPoint Base18.values 22528 beginState = state22528 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22272 256 beginState).trans
    (by rw [through22272,step22528])

private def state22784 : IntegerCarry := ⟨109488,-221028⟩

private theorem step22784 : IntegerCarry.advance stepPoint Base18.values 256 state22528 = state22784 := by
  decide +kernel

private theorem through22784 : IntegerCarry.advance stepPoint Base18.values 22784 beginState = state22784 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22528 256 beginState).trans
    (by rw [through22528,step22784])

private def state23040 : IntegerCarry := ⟨133967,-237070⟩

private theorem step23040 : IntegerCarry.advance stepPoint Base18.values 256 state22784 = state23040 := by
  decide +kernel

private theorem through23040 : IntegerCarry.advance stepPoint Base18.values 23040 beginState = state23040 :=
  (IntegerCarry.advance_add stepPoint Base18.values 22784 256 beginState).trans
    (by rw [through22784,step23040])

private def state23296 : IntegerCarry := ⟨172545,-335562⟩

private theorem step23296 : IntegerCarry.advance stepPoint Base18.values 256 state23040 = state23296 := by
  decide +kernel

private theorem through23296 : IntegerCarry.advance stepPoint Base18.values 23296 beginState = state23296 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23040 256 beginState).trans
    (by rw [through23040,step23296])

private def state23552 : IntegerCarry := ⟨242325,-586944⟩

private theorem step23552 : IntegerCarry.advance stepPoint Base18.values 256 state23296 = state23552 := by
  decide +kernel

private theorem through23552 : IntegerCarry.advance stepPoint Base18.values 23552 beginState = state23552 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23296 256 beginState).trans
    (by rw [through23296,step23552])

private def state23808 : IntegerCarry := ⟨406875,-843779⟩

private theorem step23808 : IntegerCarry.advance stepPoint Base18.values 256 state23552 = state23808 := by
  decide +kernel

private theorem through23808 : IntegerCarry.advance stepPoint Base18.values 23808 beginState = state23808 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23552 256 beginState).trans
    (by rw [through23552,step23808])

private def state24064 : IntegerCarry := ⟨1267700,-2420796⟩

private theorem step24064 : IntegerCarry.advance stepPoint Base18.values 256 state23808 = state24064 := by
  decide +kernel

private theorem through24064 : IntegerCarry.advance stepPoint Base18.values 24064 beginState = state24064 :=
  (IntegerCarry.advance_add stepPoint Base18.values 23808 256 beginState).trans
    (by rw [through23808,step24064])

private def state24184 : IntegerCarry := ⟨153391690,-1577⟩

private theorem step24184 : IntegerCarry.advance stepPoint Base18.values 120 state24064 = state24184 := by
  decide +kernel

private theorem through24184 : IntegerCarry.advance stepPoint Base18.values 24184 beginState = state24184 :=
  (IntegerCarry.advance_add stepPoint Base18.values 24064 120 beginState).trans
    (by rw [through24064,step24184])

theorem excluded7 : OppermannP2.MobiusChebyshev.excluded point cap Base18.values 7 = state24184.value :=
  excluded_of_chunks (rounds:=24184) (by decide) through24184 (by decide)

end term7

private def cacheWords : ℕ → ℤ
  | 7 => -1577
  | _ => 0

private theorem cache_valid (k : ℕ) (lo : 7≤k) (hi : k≤7) (power : IsPrimePow k) :
    OppermannP2.MobiusChebyshev.excluded point cap Base18.values k=cacheWords k := by
  interval_cases k
  · exact term7.excluded7

private def cachedStep := cutSmallCached point cap 7 7 cacheWords

private theorem cachedStable {s : PsiCarry} (start : SmallCorrect point cap s) :
    SmallCorrect point cap (cachedStep s) :=
  cutSmallCached_correct (n:=point) (cap:=cap) (first:=7) (last:=7)
    (read:=Base18.values) (weights:=cacheWords) (by decide)
    (fun _ fit => Base18.mertens_through262144 fit) cache_valid start

def small7 : PsiCarry := cutState% cachedStep, 1, small6

private theorem checked : walk cachedStep 1 small6 = small7 := by
  decide +kernel

theorem smallCorrect7 : SmallCorrect point cap small7 := by
  have exactState := walk_correct (step:=cachedStep) (P:=SmallCorrect point cap)
    (fun {s} h => @cachedStable s h) 1 smallCorrect6
  rwa [checked] at exactState

#print axioms smallCorrect7

end OppermannP2.MobiusChebyshev.Anchor30.Cut
