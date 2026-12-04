import OppermannP2.HalfGreavesMixedRow50Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow50

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9920 : highAcc rowCost 9920 128 (0, 0) = (63586912516, 426138049) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1240) (n:=16)
    (state:=(0, 0)) (result:=(63586912516, 426138049)) (by decide) (by decide +kernel)

theorem throughHigh9920 : highAcc rowCost 9920 128 (0,0) = (63586912516, 426138049) :=
  high9920

set_option maxHeartbeats 0 in
private theorem high9792 : highAcc rowCost 9792 128 (63586912516, 426138049) = (81447266784, 1149267922) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1224) (n:=16)
    (state:=(63586912516, 426138049)) (result:=(81447266784, 1149267922)) (by decide) (by decide +kernel)

theorem throughHigh9792 : highAcc rowCost 9792 256 (0,0) = (81447266784, 1149267922) :=
  @joinHigh rowCost 9792 128 128 (0,0) (63586912516, 426138049) (81447266784, 1149267922) throughHigh9920 high9792

set_option maxHeartbeats 0 in
private theorem high9664 : highAcc rowCost 9664 128 (81447266784, 1149267922) = (96185210285, 2050679964) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1208) (n:=16)
    (state:=(81447266784, 1149267922)) (result:=(96185210285, 2050679964)) (by decide) (by decide +kernel)

theorem throughHigh9664 : highAcc rowCost 9664 384 (0,0) = (96185210285, 2050679964) :=
  @joinHigh rowCost 9664 128 256 (0,0) (81447266784, 1149267922) (96185210285, 2050679964) throughHigh9792 high9664

set_option maxHeartbeats 0 in
private theorem high9536 : highAcc rowCost 9536 128 (96185210285, 2050679964) = (116444951360, 3162724885) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1192) (n:=16)
    (state:=(96185210285, 2050679964)) (result:=(116444951360, 3162724885)) (by decide) (by decide +kernel)

theorem throughHigh9536 : highAcc rowCost 9536 512 (0,0) = (116444951360, 3162724885) :=
  @joinHigh rowCost 9536 128 384 (0,0) (96185210285, 2050679964) (116444951360, 3162724885) throughHigh9664 high9536

set_option maxHeartbeats 0 in
private theorem high9408 : highAcc rowCost 9408 128 (116444951360, 3162724885) = (123799988340, 4400927713) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1176) (n:=16)
    (state:=(116444951360, 3162724885)) (result:=(123799988340, 4400927713)) (by decide) (by decide +kernel)

theorem throughHigh9408 : highAcc rowCost 9408 640 (0,0) = (123799988340, 4400927713) :=
  @joinHigh rowCost 9408 128 512 (0,0) (116444951360, 3162724885) (123799988340, 4400927713) throughHigh9536 high9408

set_option maxHeartbeats 0 in
private theorem high9280 : highAcc rowCost 9280 128 (123799988340, 4400927713) = (131853281716, 5762086379) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1160) (n:=16)
    (state:=(123799988340, 4400927713)) (result:=(131853281716, 5762086379)) (by decide) (by decide +kernel)

theorem throughHigh9280 : highAcc rowCost 9280 768 (0,0) = (131853281716, 5762086379) :=
  @joinHigh rowCost 9280 128 640 (0,0) (123799988340, 4400927713) (131853281716, 5762086379) throughHigh9408 high9280

set_option maxHeartbeats 0 in
private theorem high9152 : highAcc rowCost 9152 128 (131853281716, 5762086379) = (141008269703, 7217939947) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1144) (n:=16)
    (state:=(131853281716, 5762086379)) (result:=(141008269703, 7217939947)) (by decide) (by decide +kernel)

theorem throughHigh9152 : highAcc rowCost 9152 896 (0,0) = (141008269703, 7217939947) :=
  @joinHigh rowCost 9152 128 768 (0,0) (131853281716, 5762086379) (141008269703, 7217939947) throughHigh9280 high9152

set_option maxHeartbeats 0 in
private theorem high9024 : highAcc rowCost 9024 128 (141008269703, 7217939947) = (146133423764, 8764100919) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1128) (n:=16)
    (state:=(141008269703, 7217939947)) (result:=(146133423764, 8764100919)) (by decide) (by decide +kernel)

theorem throughHigh9024 : highAcc rowCost 9024 1024 (0,0) = (146133423764, 8764100919) :=
  @joinHigh rowCost 9024 128 896 (0,0) (141008269703, 7217939947) (146133423764, 8764100919) throughHigh9152 high9024

set_option maxHeartbeats 0 in
private theorem high8896 : highAcc rowCost 8896 128 (146133423764, 8764100919) = (151466353848, 10387522646) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1112) (n:=16)
    (state:=(146133423764, 8764100919)) (result:=(151466353848, 10387522646)) (by decide) (by decide +kernel)

theorem throughHigh8896 : highAcc rowCost 8896 1152 (0,0) = (151466353848, 10387522646) :=
  @joinHigh rowCost 8896 128 1024 (0,0) (146133423764, 8764100919) (151466353848, 10387522646) throughHigh9024 high8896

set_option maxHeartbeats 0 in
private theorem high8768 : highAcc rowCost 8768 128 (151466353848, 10387522646) = (156523457164, 12077909519) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1096) (n:=16)
    (state:=(151466353848, 10387522646)) (result:=(156523457164, 12077909519)) (by decide) (by decide +kernel)

theorem throughHigh8768 : highAcc rowCost 8768 1280 (0,0) = (156523457164, 12077909519) :=
  @joinHigh rowCost 8768 128 1152 (0,0) (151466353848, 10387522646) (156523457164, 12077909519) throughHigh8896 high8768

set_option maxHeartbeats 0 in
private theorem high8640 : highAcc rowCost 8640 128 (156523457164, 12077909519) = (162100196603, 13850958732) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1080) (n:=16)
    (state:=(156523457164, 12077909519)) (result:=(162100196603, 13850958732)) (by decide) (by decide +kernel)

theorem throughHigh8640 : highAcc rowCost 8640 1408 (0,0) = (162100196603, 13850958732) :=
  @joinHigh rowCost 8640 128 1280 (0,0) (156523457164, 12077909519) (162100196603, 13850958732) throughHigh8768 high8640

set_option maxHeartbeats 0 in
private theorem high8512 : highAcc rowCost 8512 128 (162100196603, 13850958732) = (166840467816, 15701421350) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1064) (n:=16)
    (state:=(162100196603, 13850958732)) (result:=(166840467816, 15701421350)) (by decide) (by decide +kernel)

theorem throughHigh8512 : highAcc rowCost 8512 1536 (0,0) = (166840467816, 15701421350) :=
  @joinHigh rowCost 8512 128 1408 (0,0) (162100196603, 13850958732) (166840467816, 15701421350) throughHigh8640 high8512

set_option maxHeartbeats 0 in
private theorem high8384 : highAcc rowCost 8384 128 (166840467816, 15701421350) = (171291043340, 17624251013) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1048) (n:=16)
    (state:=(166840467816, 15701421350)) (result:=(171291043340, 17624251013)) (by decide) (by decide +kernel)

theorem throughHigh8384 : highAcc rowCost 8384 1664 (0,0) = (171291043340, 17624251013) :=
  @joinHigh rowCost 8384 128 1536 (0,0) (166840467816, 15701421350) (171291043340, 17624251013) throughHigh8512 high8384

set_option maxHeartbeats 0 in
private theorem high8256 : highAcc rowCost 8256 128 (171291043340, 17624251013) = (175106055792, 19617189654) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1032) (n:=16)
    (state:=(171291043340, 17624251013)) (result:=(175106055792, 19617189654)) (by decide) (by decide +kernel)

theorem throughHigh8256 : highAcc rowCost 8256 1792 (0,0) = (175106055792, 19617189654) :=
  @joinHigh rowCost 8256 128 1664 (0,0) (171291043340, 17624251013) (175106055792, 19617189654) throughHigh8384 high8256

set_option maxHeartbeats 0 in
private theorem high8128 : highAcc rowCost 8128 128 (175106055792, 19617189654) = (178713076424, 21676021172) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1016) (n:=16)
    (state:=(175106055792, 19617189654)) (result:=(178713076424, 21676021172)) (by decide) (by decide +kernel)

theorem throughHigh8128 : highAcc rowCost 8128 1920 (0,0) = (178713076424, 21676021172) :=
  @joinHigh rowCost 8128 128 1792 (0,0) (175106055792, 19617189654) (178713076424, 21676021172) throughHigh8256 high8128

set_option maxHeartbeats 0 in
private theorem high8000 : highAcc rowCost 8000 128 (178713076424, 21676021172) = (181816621715, 23798199823) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1000) (n:=16)
    (state:=(178713076424, 21676021172)) (result:=(181816621715, 23798199823)) (by decide) (by decide +kernel)

theorem throughHigh8000 : highAcc rowCost 8000 2048 (0,0) = (181816621715, 23798199823) :=
  @joinHigh rowCost 8000 128 1920 (0,0) (178713076424, 21676021172) (181816621715, 23798199823) throughHigh8128 high8000

set_option maxHeartbeats 0 in
private theorem high7872 : highAcc rowCost 7872 128 (181816621715, 23798199823) = (184708340790, 25981398530) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=984) (n:=16)
    (state:=(181816621715, 23798199823)) (result:=(184708340790, 25981398530)) (by decide) (by decide +kernel)

theorem throughHigh7872 : highAcc rowCost 7872 2176 (0,0) = (184708340790, 25981398530) :=
  @joinHigh rowCost 7872 128 2048 (0,0) (181816621715, 23798199823) (184708340790, 25981398530) throughHigh8000 high7872

set_option maxHeartbeats 0 in
private theorem high7744 : highAcc rowCost 7744 128 (184708340790, 25981398530) = (187335007257, 28223885423) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=968) (n:=16)
    (state:=(184708340790, 25981398530)) (result:=(187335007257, 28223885423)) (by decide) (by decide +kernel)

theorem throughHigh7744 : highAcc rowCost 7744 2304 (0,0) = (187335007257, 28223885423) :=
  @joinHigh rowCost 7744 128 2176 (0,0) (184708340790, 25981398530) (187335007257, 28223885423) throughHigh7872 high7744

set_option maxHeartbeats 0 in
private theorem high7616 : highAcc rowCost 7616 128 (187335007257, 28223885423) = (189730228204, 30524441451) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=952) (n:=16)
    (state:=(187335007257, 28223885423)) (result:=(189730228204, 30524441451)) (by decide) (by decide +kernel)

theorem throughHigh7616 : highAcc rowCost 7616 2432 (0,0) = (189730228204, 30524441451) :=
  @joinHigh rowCost 7616 128 2304 (0,0) (187335007257, 28223885423) (189730228204, 30524441451) throughHigh7744 high7616

set_option maxHeartbeats 0 in
private theorem high7488 : highAcc rowCost 7488 128 (189730228204, 30524441451) = (191918096427, 32881459115) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=936) (n:=16)
    (state:=(189730228204, 30524441451)) (result:=(191918096427, 32881459115)) (by decide) (by decide +kernel)

theorem throughHigh7488 : highAcc rowCost 7488 2560 (0,0) = (191918096427, 32881459115) :=
  @joinHigh rowCost 7488 128 2432 (0,0) (189730228204, 30524441451) (191918096427, 32881459115) throughHigh7616 high7488

set_option maxHeartbeats 0 in
private theorem high7360 : highAcc rowCost 7360 128 (191918096427, 32881459115) = (193940295933, 35294207798) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=920) (n:=16)
    (state:=(191918096427, 32881459115)) (result:=(193940295933, 35294207798)) (by decide) (by decide +kernel)

theorem throughHigh7360 : highAcc rowCost 7360 2688 (0,0) = (193940295933, 35294207798) :=
  @joinHigh rowCost 7360 128 2560 (0,0) (191918096427, 32881459115) (193940295933, 35294207798) throughHigh7488 high7360

set_option maxHeartbeats 0 in
private theorem high7232 : highAcc rowCost 7232 128 (193940295933, 35294207798) = (195823386006, 37762054361) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=904) (n:=16)
    (state:=(193940295933, 35294207798)) (result:=(195823386006, 37762054361)) (by decide) (by decide +kernel)

theorem throughHigh7232 : highAcc rowCost 7232 2816 (0,0) = (195823386006, 37762054361) :=
  @joinHigh rowCost 7232 128 2688 (0,0) (193940295933, 35294207798) (195823386006, 37762054361) throughHigh7360 high7232

set_option maxHeartbeats 0 in
private theorem high7104 : highAcc rowCost 7104 128 (195823386006, 37762054361) = (197592363592, 40284966991) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=888) (n:=16)
    (state:=(195823386006, 37762054361)) (result:=(197592363592, 40284966991)) (by decide) (by decide +kernel)

theorem throughHigh7104 : highAcc rowCost 7104 2944 (0,0) = (197592363592, 40284966991) :=
  @joinHigh rowCost 7104 128 2816 (0,0) (195823386006, 37762054361) (197592363592, 40284966991) throughHigh7232 high7104

set_option maxHeartbeats 0 in
private theorem high6976 : highAcc rowCost 6976 128 (197592363592, 40284966991) = (199283835118, 42863035832) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=872) (n:=16)
    (state:=(197592363592, 40284966991)) (result:=(199283835118, 42863035832)) (by decide) (by decide +kernel)

theorem throughHigh6976 : highAcc rowCost 6976 3072 (0,0) = (199283835118, 42863035832) :=
  @joinHigh rowCost 6976 128 2944 (0,0) (197592363592, 40284966991) (199283835118, 42863035832) throughHigh7104 high6976

end OppermannP2.HalfGreaves.MixedFamily.MixedRow50
