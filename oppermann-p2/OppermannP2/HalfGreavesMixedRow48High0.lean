import OppermannP2.HalfGreavesMixedRow48Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow48

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9792 : highAcc rowCost 9792 128 (0, 0) = (64225976963, 434773758) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1224) (n:=16)
    (state:=(0, 0)) (result:=(64225976963, 434773758)) (by decide) (by decide +kernel)

theorem throughHigh9792 : highAcc rowCost 9792 128 (0,0) = (64225976963, 434773758) :=
  high9792

set_option maxHeartbeats 0 in
private theorem high9664 : highAcc rowCost 9664 128 (64225976963, 434773758) = (82265832279, 1172626458) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1208) (n:=16)
    (state:=(64225976963, 434773758)) (result:=(82265832279, 1172626458)) (by decide) (by decide +kernel)

theorem throughHigh9664 : highAcc rowCost 9664 256 (0,0) = (82265832279, 1172626458) :=
  @joinHigh rowCost 9664 128 128 (0,0) (64225976963, 434773758) (82265832279, 1172626458) throughHigh9792 high9664

set_option maxHeartbeats 0 in
private theorem high9536 : highAcc rowCost 9536 128 (82265832279, 1172626458) = (97151895815, 2092486145) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1192) (n:=16)
    (state:=(82265832279, 1172626458)) (result:=(97151895815, 2092486145)) (by decide) (by decide +kernel)

theorem throughHigh9536 : highAcc rowCost 9536 384 (0,0) = (97151895815, 2092486145) :=
  @joinHigh rowCost 9536 128 256 (0,0) (82265832279, 1172626458) (97151895815, 2092486145) throughHigh9664 high9536

set_option maxHeartbeats 0 in
private theorem high9408 : highAcc rowCost 9408 128 (97151895815, 2092486145) = (117615252378, 3227410376) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1176) (n:=16)
    (state:=(97151895815, 2092486145)) (result:=(117615252378, 3227410376)) (by decide) (by decide +kernel)

theorem throughHigh9408 : highAcc rowCost 9408 512 (0,0) = (117615252378, 3227410376) :=
  @joinHigh rowCost 9408 128 384 (0,0) (97151895815, 2092486145) (117615252378, 3227410376) throughHigh9536 high9408

set_option maxHeartbeats 0 in
private theorem high9280 : highAcc rowCost 9280 128 (117615252378, 3227410376) = (125044209328, 4491223736) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1160) (n:=16)
    (state:=(117615252378, 3227410376)) (result:=(125044209328, 4491223736)) (by decide) (by decide +kernel)

theorem throughHigh9280 : highAcc rowCost 9280 640 (0,0) = (125044209328, 4491223736) :=
  @joinHigh rowCost 9280 128 512 (0,0) (117615252378, 3227410376) (125044209328, 4491223736) throughHigh9408 high9280

set_option maxHeartbeats 0 in
private theorem high9152 : highAcc rowCost 9152 128 (125044209328, 4491223736) = (133178440326, 5880689844) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1144) (n:=16)
    (state:=(125044209328, 4491223736)) (result:=(133178440326, 5880689844)) (by decide) (by decide +kernel)

theorem throughHigh9152 : highAcc rowCost 9152 768 (0,0) = (133178440326, 5880689844) :=
  @joinHigh rowCost 9152 128 640 (0,0) (125044209328, 4491223736) (133178440326, 5880689844) throughHigh9280 high9152

set_option maxHeartbeats 0 in
private theorem high9024 : highAcc rowCost 9024 128 (133178440326, 5880689844) = (142425438242, 7366988769) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1128) (n:=16)
    (state:=(133178440326, 5880689844)) (result:=(142425438242, 7366988769)) (by decide) (by decide +kernel)

theorem throughHigh9024 : highAcc rowCost 9024 896 (0,0) = (142425438242, 7366988769) :=
  @joinHigh rowCost 9024 128 768 (0,0) (133178440326, 5880689844) (142425438242, 7366988769) throughHigh9152 high9024

set_option maxHeartbeats 0 in
private theorem high8896 : highAcc rowCost 8896 128 (142425438242, 7366988769) = (147602101389, 8945665672) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1112) (n:=16)
    (state:=(142425438242, 7366988769)) (result:=(147602101389, 8945665672)) (by decide) (by decide +kernel)

theorem throughHigh8896 : highAcc rowCost 8896 1024 (0,0) = (147602101389, 8945665672) :=
  @joinHigh rowCost 8896 128 896 (0,0) (142425438242, 7366988769) (147602101389, 8945665672) throughHigh9024 high8896

set_option maxHeartbeats 0 in
private theorem high8768 : highAcc rowCost 8768 128 (147602101389, 8945665672) = (152988628761, 10603423964) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1096) (n:=16)
    (state:=(147602101389, 8945665672)) (result:=(152988628761, 10603423964)) (by decide) (by decide +kernel)

theorem throughHigh8768 : highAcc rowCost 8768 1152 (0,0) = (152988628761, 10603423964) :=
  @joinHigh rowCost 8768 128 1024 (0,0) (147602101389, 8945665672) (152988628761, 10603423964) throughHigh8896 high8768

set_option maxHeartbeats 0 in
private theorem high8640 : highAcc rowCost 8640 128 (152988628761, 10603423964) = (158096557236, 12329772321) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1080) (n:=16)
    (state:=(152988628761, 10603423964)) (result:=(158096557236, 12329772321)) (by decide) (by decide +kernel)

theorem throughHigh8640 : highAcc rowCost 8640 1280 (0,0) = (158096557236, 12329772321) :=
  @joinHigh rowCost 8640 128 1152 (0,0) (152988628761, 10603423964) (158096557236, 12329772321) throughHigh8768 high8640

set_option maxHeartbeats 0 in
private theorem high8512 : highAcc rowCost 8512 128 (158096557236, 12329772321) = (163729344307, 14140765164) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1064) (n:=16)
    (state:=(158096557236, 12329772321)) (result:=(163729344307, 14140765164)) (by decide) (by decide +kernel)

theorem throughHigh8512 : highAcc rowCost 8512 1408 (0,0) = (163729344307, 14140765164) :=
  @joinHigh rowCost 8512 128 1280 (0,0) (158096557236, 12329772321) (163729344307, 14140765164) throughHigh8640 high8512

set_option maxHeartbeats 0 in
private theorem high8384 : highAcc rowCost 8384 128 (163729344307, 14140765164) = (168517256437, 16031066688) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1048) (n:=16)
    (state:=(163729344307, 14140765164)) (result:=(168517256437, 16031066688)) (by decide) (by decide +kernel)

theorem throughHigh8384 : highAcc rowCost 8384 1536 (0,0) = (168517256437, 16031066688) :=
  @joinHigh rowCost 8384 128 1408 (0,0) (163729344307, 14140765164) (168517256437, 16031066688) throughHigh8512 high8384

set_option maxHeartbeats 0 in
private theorem high8256 : highAcc rowCost 8256 128 (168517256437, 16031066688) = (173012561364, 17995546960) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1032) (n:=16)
    (state:=(168517256437, 16031066688)) (result:=(173012561364, 17995546960)) (by decide) (by decide +kernel)

theorem throughHigh8256 : highAcc rowCost 8256 1664 (0,0) = (173012561364, 17995546960) :=
  @joinHigh rowCost 8256 128 1536 (0,0) (168517256437, 16031066688) (173012561364, 17995546960) throughHigh8384 high8256

set_option maxHeartbeats 0 in
private theorem high8128 : highAcc rowCost 8128 128 (173012561364, 17995546960) = (176865915650, 20031923813) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1016) (n:=16)
    (state:=(173012561364, 17995546960)) (result:=(176865915650, 20031923813)) (by decide) (by decide +kernel)

theorem throughHigh8128 : highAcc rowCost 8128 1792 (0,0) = (176865915650, 20031923813) :=
  @joinHigh rowCost 8128 128 1664 (0,0) (173012561364, 17995546960) (176865915650, 20031923813) throughHigh8256 high8128

set_option maxHeartbeats 0 in
private theorem high8000 : highAcc rowCost 8000 128 (176865915650, 20031923813) = (180509187745, 22135914252) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1000) (n:=16)
    (state:=(176865915650, 20031923813)) (result:=(180509187745, 22135914252)) (by decide) (by decide +kernel)

theorem throughHigh8000 : highAcc rowCost 8000 1920 (0,0) = (180509187745, 22135914252) :=
  @joinHigh rowCost 8000 128 1792 (0,0) (176865915650, 20031923813) (180509187745, 22135914252) throughHigh8128 high8000

set_option maxHeartbeats 0 in
private theorem high7872 : highAcc rowCost 7872 128 (180509187745, 22135914252) = (183643924446, 24304941486) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=984) (n:=16)
    (state:=(180509187745, 22135914252)) (result:=(183643924446, 24304941486)) (by decide) (by decide +kernel)

theorem throughHigh7872 : highAcc rowCost 7872 2048 (0,0) = (183643924446, 24304941486) :=
  @joinHigh rowCost 7872 128 1920 (0,0) (180509187745, 22135914252) (183643924446, 24304941486) throughHigh8000 high7872

set_option maxHeartbeats 0 in
private theorem high7744 : highAcc rowCost 7744 128 (183643924446, 24304941486) = (186564706024, 26536652148) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=968) (n:=16)
    (state:=(183643924446, 24304941486)) (result:=(186564706024, 26536652148)) (by decide) (by decide +kernel)

theorem throughHigh7744 : highAcc rowCost 7744 2176 (0,0) = (186564706024, 26536652148) :=
  @joinHigh rowCost 7744 128 2048 (0,0) (183643924446, 24304941486) (186564706024, 26536652148) throughHigh7872 high7744

set_option maxHeartbeats 0 in
private theorem high7616 : highAcc rowCost 7616 128 (186564706024, 26536652148) = (189217771149, 28829301234) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=952) (n:=16)
    (state:=(186564706024, 26536652148)) (result:=(189217771149, 28829301234)) (by decide) (by decide +kernel)

theorem throughHigh7616 : highAcc rowCost 7616 2304 (0,0) = (189217771149, 28829301234) :=
  @joinHigh rowCost 7616 128 2176 (0,0) (186564706024, 26536652148) (189217771149, 28829301234) throughHigh7744 high7616

set_option maxHeartbeats 0 in
private theorem high7488 : highAcc rowCost 7488 128 (189217771149, 28829301234) = (191637064668, 31181668278) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=936) (n:=16)
    (state:=(189217771149, 28829301234)) (result:=(191637064668, 31181668278)) (by decide) (by decide +kernel)

theorem throughHigh7488 : highAcc rowCost 7488 2432 (0,0) = (191637064668, 31181668278) :=
  @joinHigh rowCost 7488 128 2304 (0,0) (189217771149, 28829301234) (191637064668, 31181668278) throughHigh7616 high7488

set_option maxHeartbeats 0 in
private theorem high7360 : highAcc rowCost 7360 128 (191637064668, 31181668278) = (193846921517, 33592135958) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=920) (n:=16)
    (state:=(191637064668, 31181668278)) (result:=(193846921517, 33592135958)) (by decide) (by decide +kernel)

theorem throughHigh7360 : highAcc rowCost 7360 2560 (0,0) = (193846921517, 33592135958) :=
  @joinHigh rowCost 7360 128 2432 (0,0) (191637064668, 31181668278) (193846921517, 33592135958) throughHigh7488 high7360

set_option maxHeartbeats 0 in
private theorem high7232 : highAcc rowCost 7232 128 (193846921517, 33592135958) = (195889444636, 36059984115) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=904) (n:=16)
    (state:=(193846921517, 33592135958)) (result:=(195889444636, 36059984115)) (by decide) (by decide +kernel)

theorem throughHigh7232 : highAcc rowCost 7232 2688 (0,0) = (195889444636, 36059984115) :=
  @joinHigh rowCost 7232 128 2560 (0,0) (193846921517, 33592135958) (195889444636, 36059984115) throughHigh7360 high7232

set_option maxHeartbeats 0 in
private theorem high7104 : highAcc rowCost 7104 128 (195889444636, 36059984115) = (197791460238, 38584592990) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=888) (n:=16)
    (state:=(195889444636, 36059984115)) (result:=(197791460238, 38584592990)) (by decide) (by decide +kernel)

theorem throughHigh7104 : highAcc rowCost 7104 2816 (0,0) = (197791460238, 38584592990) :=
  @joinHigh rowCost 7104 128 2688 (0,0) (195889444636, 36059984115) (197791460238, 38584592990) throughHigh7232 high7104

set_option maxHeartbeats 0 in
private theorem high6976 : highAcc rowCost 6976 128 (197791460238, 38584592990) = (199578216492, 41165958843) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=872) (n:=16)
    (state:=(197791460238, 38584592990)) (result:=(199578216492, 41165958843)) (by decide) (by decide +kernel)

theorem throughHigh6976 : highAcc rowCost 6976 2944 (0,0) = (199578216492, 41165958843) :=
  @joinHigh rowCost 6976 128 2816 (0,0) (197791460238, 38584592990) (199578216492, 41165958843) throughHigh7104 high6976

set_option maxHeartbeats 0 in
private theorem high6848 : highAcc rowCost 6848 128 (199578216492, 41165958843) = (201286687732, 43804203867) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=856) (n:=16)
    (state:=(199578216492, 41165958843)) (result:=(201286687732, 43804203867)) (by decide) (by decide +kernel)

theorem throughHigh6848 : highAcc rowCost 6848 3072 (0,0) = (201286687732, 43804203867) :=
  @joinHigh rowCost 6848 128 2944 (0,0) (199578216492, 41165958843) (201286687732, 43804203867) throughHigh6976 high6848

end OppermannP2.HalfGreaves.MixedFamily.MixedRow48
