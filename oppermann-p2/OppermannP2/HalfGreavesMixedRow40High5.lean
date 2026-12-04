import OppermannP2.HalfGreavesMixedRow40High4

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (258574059875, 226574212869) = (259704626533, 234311131993) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=176) (n:=16)
    (state:=(258574059875, 226574212869)) (result:=(259704626533, 234311131993)) (by decide) (by decide +kernel)

theorem throughHigh1408 : highAcc rowCost 1408 7808 (0,0) = (259704626533, 234311131993) :=
  @joinHigh rowCost 1408 128 7680 (0,0) (258574059875, 226574212869) (259704626533, 234311131993) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (259704626533, 234311131993) = (260980828071, 242323336679) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=160) (n:=16)
    (state:=(259704626533, 234311131993)) (result:=(260980828071, 242323336679)) (by decide) (by decide +kernel)

theorem throughHigh1280 : highAcc rowCost 1280 7936 (0,0) = (260980828071, 242323336679) :=
  @joinHigh rowCost 1280 128 7808 (0,0) (259704626533, 234311131993) (260980828071, 242323336679) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (260980828071, 242323336679) = (262391645415, 250632755495) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=144) (n:=16)
    (state:=(260980828071, 242323336679)) (result:=(262391645415, 250632755495)) (by decide) (by decide +kernel)

theorem throughHigh1152 : highAcc rowCost 1152 8064 (0,0) = (262391645415, 250632755495) :=
  @joinHigh rowCost 1152 128 7936 (0,0) (260980828071, 242323336679) (262391645415, 250632755495) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (262391645415, 250632755495) = (263927169778, 259263132236) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=128) (n:=16)
    (state:=(262391645415, 250632755495)) (result:=(263927169778, 259263132236)) (by decide) (by decide +kernel)

theorem throughHigh1024 : highAcc rowCost 1024 8192 (0,0) = (263927169778, 259263132236) :=
  @joinHigh rowCost 1024 128 8064 (0,0) (262391645415, 250632755495) (263927169778, 259263132236) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (263927169778, 259263132236) = (265578250822, 268240303653) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=112) (n:=16)
    (state:=(263927169778, 259263132236)) (result:=(265578250822, 268240303653)) (by decide) (by decide +kernel)

theorem throughHigh896 : highAcc rowCost 896 8320 (0,0) = (265578250822, 268240303653) :=
  @joinHigh rowCost 896 128 8192 (0,0) (263927169778, 259263132236) (265578250822, 268240303653) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (265578250822, 268240303653) = (267336547476, 277592520955) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=96) (n:=16)
    (state:=(265578250822, 268240303653)) (result:=(267336547476, 277592520955)) (by decide) (by decide +kernel)

theorem throughHigh768 : highAcc rowCost 768 8448 (0,0) = (267336547476, 277592520955) :=
  @joinHigh rowCost 768 128 8320 (0,0) (265578250822, 268240303653) (267336547476, 277592520955) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (267336547476, 277592520955) = (269194400314, 287350827651) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=80) (n:=16)
    (state:=(267336547476, 277592520955)) (result:=(269194400314, 287350827651)) (by decide) (by decide +kernel)

theorem throughHigh640 : highAcc rowCost 640 8576 (0,0) = (269194400314, 287350827651) :=
  @joinHigh rowCost 640 128 8448 (0,0) (267336547476, 277592520955) (269194400314, 287350827651) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (269194400314, 287350827651) = (271144668964, 297549505786) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=64) (n:=16)
    (state:=(269194400314, 287350827651)) (result:=(271144668964, 297549505786)) (by decide) (by decide +kernel)

theorem throughHigh512 : highAcc rowCost 512 8704 (0,0) = (271144668964, 297549505786) :=
  @joinHigh rowCost 512 128 8576 (0,0) (269194400314, 287350827651) (271144668964, 297549505786) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (271144668964, 297549505786) = (273180703366, 308226601554) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=48) (n:=16)
    (state:=(271144668964, 297549505786)) (result:=(273180703366, 308226601554)) (by decide) (by decide +kernel)

theorem throughHigh384 : highAcc rowCost 384 8832 (0,0) = (273180703366, 308226601554) :=
  @joinHigh rowCost 384 128 8704 (0,0) (271144668964, 297549505786) (273180703366, 308226601554) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (273180703366, 308226601554) = (275296338393, 319424562038) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=32) (n:=16)
    (state:=(273180703366, 308226601554)) (result:=(275296338393, 319424562038)) (by decide) (by decide +kernel)

theorem throughHigh256 : highAcc rowCost 256 8960 (0,0) = (275296338393, 319424562038) :=
  @joinHigh rowCost 256 128 8832 (0,0) (273180703366, 308226601554) (275296338393, 319424562038) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (275296338393, 319424562038) = (280000892489, 331244376124) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=16) (n:=16)
    (state:=(275296338393, 319424562038)) (result:=(280000892489, 331244376124)) (by decide) (by decide +kernel)

theorem throughHigh128 : highAcc rowCost 128 9088 (0,0) = (280000892489, 331244376124) :=
  @joinHigh rowCost 128 128 8960 (0,0) (275296338393, 319424562038) (280000892489, 331244376124) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (280000892489, 331244376124) = (288624477001, 343949272458) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=16)
    (state:=(280000892489, 331244376124)) (result:=(288624477001, 343949272458)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9216 (0,0) = (288624477001, 343949272458) :=
  @joinHigh rowCost 0 128 9088 (0,0) (280000892489, 331244376124) (288624477001, 343949272458) throughHigh128 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
