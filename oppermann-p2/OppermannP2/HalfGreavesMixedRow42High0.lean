import OppermannP2.HalfGreavesMixedRow42Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9344 : highAcc rowCost 9344 128 (0, 0) = (94140730665, 660664752) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1168) (n:=16)
    (state:=(0, 0)) (result:=(94140730665, 660664752)) (by decide) (by decide +kernel)

theorem throughHigh9344 : highAcc rowCost 9344 128 (0,0) = (94140730665, 660664752) :=
  high9344

set_option maxHeartbeats 0 in
private theorem high9216 : highAcc rowCost 9216 128 (94140730665, 660664752) = (99927447695, 1711413130) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1152) (n:=16)
    (state:=(94140730665, 660664752)) (result:=(99927447695, 1711413130)) (by decide) (by decide +kernel)

theorem throughHigh9216 : highAcc rowCost 9216 256 (0,0) = (99927447695, 1711413130) :=
  @joinHigh rowCost 9216 128 128 (0,0) (94140730665, 660664752) (99927447695, 1711413130) throughHigh9344 high9216

set_option maxHeartbeats 0 in
private theorem high9088 : highAcc rowCost 9088 128 (99927447695, 1711413130) = (109761815051, 2843218924) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1136) (n:=16)
    (state:=(99927447695, 1711413130)) (result:=(109761815051, 2843218924)) (by decide) (by decide +kernel)

theorem throughHigh9088 : highAcc rowCost 9088 384 (0,0) = (109761815051, 2843218924) :=
  @joinHigh rowCost 9088 128 256 (0,0) (99927447695, 1711413130) (109761815051, 2843218924) throughHigh9216 high9088

set_option maxHeartbeats 0 in
private theorem high8960 : highAcc rowCost 8960 128 (109761815051, 2843218924) = (128213240665, 4125180978) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1120) (n:=16)
    (state:=(109761815051, 2843218924)) (result:=(128213240665, 4125180978)) (by decide) (by decide +kernel)

theorem throughHigh8960 : highAcc rowCost 8960 512 (0,0) = (128213240665, 4125180978) :=
  @joinHigh rowCost 8960 128 384 (0,0) (109761815051, 2843218924) (128213240665, 4125180978) throughHigh9088 high8960

set_option maxHeartbeats 0 in
private theorem high8832 : highAcc rowCost 8832 128 (128213240665, 4125180978) = (137552739668, 5612399554) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1104) (n:=16)
    (state:=(128213240665, 4125180978)) (result:=(137552739668, 5612399554)) (by decide) (by decide +kernel)

theorem throughHigh8832 : highAcc rowCost 8832 640 (0,0) = (137552739668, 5612399554) :=
  @joinHigh rowCost 8832 128 512 (0,0) (128213240665, 4125180978) (137552739668, 5612399554) throughHigh8960 high8832

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (137552739668, 5612399554) = (148515603387, 7195384239) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1088) (n:=16)
    (state:=(137552739668, 5612399554)) (result:=(148515603387, 7195384239)) (by decide) (by decide +kernel)

theorem throughHigh8704 : highAcc rowCost 8704 768 (0,0) = (148515603387, 7195384239) :=
  @joinHigh rowCost 8704 128 640 (0,0) (137552739668, 5612399554) (148515603387, 7195384239) throughHigh8832 high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (148515603387, 7195384239) = (153839072531, 8874580126) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1072) (n:=16)
    (state:=(148515603387, 7195384239)) (result:=(153839072531, 8874580126)) (by decide) (by decide +kernel)

theorem throughHigh8576 : highAcc rowCost 8576 896 (0,0) = (153839072531, 8874580126) :=
  @joinHigh rowCost 8576 128 768 (0,0) (148515603387, 7195384239) (153839072531, 8874580126) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (153839072531, 8874580126) = (161172441233, 10660548429) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1056) (n:=16)
    (state:=(153839072531, 8874580126)) (result:=(161172441233, 10660548429)) (by decide) (by decide +kernel)

theorem throughHigh8448 : highAcc rowCost 8448 1024 (0,0) = (161172441233, 10660548429) :=
  @joinHigh rowCost 8448 128 896 (0,0) (153839072531, 8874580126) (161172441233, 10660548429) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (161172441233, 10660548429) = (165381383070, 12524380984) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1040) (n:=16)
    (state:=(161172441233, 10660548429)) (result:=(165381383070, 12524380984)) (by decide) (by decide +kernel)

theorem throughHigh8320 : highAcc rowCost 8320 1152 (0,0) = (165381383070, 12524380984) :=
  @joinHigh rowCost 8320 128 1024 (0,0) (161172441233, 10660548429) (165381383070, 12524380984) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (165381383070, 12524380984) = (169482030475, 14459582665) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1024) (n:=16)
    (state:=(165381383070, 12524380984)) (result:=(169482030475, 14459582665)) (by decide) (by decide +kernel)

theorem throughHigh8192 : highAcc rowCost 8192 1280 (0,0) = (169482030475, 14459582665) :=
  @joinHigh rowCost 8192 128 1152 (0,0) (165381383070, 12524380984) (169482030475, 14459582665) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (169482030475, 14459582665) = (174973875641, 16474484270) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1008) (n:=16)
    (state:=(169482030475, 14459582665)) (result:=(174973875641, 16474484270)) (by decide) (by decide +kernel)

theorem throughHigh8064 : highAcc rowCost 8064 1408 (0,0) = (174973875641, 16474484270) :=
  @joinHigh rowCost 8064 128 1280 (0,0) (169482030475, 14459582665) (174973875641, 16474484270) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (174973875641, 16474484270) = (179807838200, 18574695681) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=992) (n:=16)
    (state:=(174973875641, 16474484270)) (result:=(179807838200, 18574695681)) (by decide) (by decide +kernel)

theorem throughHigh7936 : highAcc rowCost 7936 1536 (0,0) = (179807838200, 18574695681) :=
  @joinHigh rowCost 7936 128 1408 (0,0) (174973875641, 16474484270) (179807838200, 18574695681) throughHigh8064 high7936

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
