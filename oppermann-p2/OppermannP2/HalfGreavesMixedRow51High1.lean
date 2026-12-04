import OppermannP2.HalfGreavesMixedRow51High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow51

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (198297281479, 42403831763) = (199893039140, 45007310198) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=864) (n:=16)
    (state:=(198297281479, 42403831763)) (result:=(199893039140, 45007310198)) (by decide) (by decide +kernel)

theorem throughHigh6912 : highAcc rowCost 6912 3200 (0,0) = (199893039140, 45007310198) :=
  @joinHigh rowCost 6912 128 3072 (0,0) (198297281479, 42403831763) (199893039140, 45007310198) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (199893039140, 45007310198) = (201420853501, 47665916362) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=848) (n:=16)
    (state:=(199893039140, 45007310198)) (result:=(201420853501, 47665916362)) (by decide) (by decide +kernel)

theorem throughHigh6784 : highAcc rowCost 6784 3328 (0,0) = (201420853501, 47665916362) :=
  @joinHigh rowCost 6784 128 3200 (0,0) (199893039140, 45007310198) (201420853501, 47665916362) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (201420853501, 47665916362) = (202867556132, 50380134386) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=832) (n:=16)
    (state:=(201420853501, 47665916362)) (result:=(202867556132, 50380134386)) (by decide) (by decide +kernel)

theorem throughHigh6656 : highAcc rowCost 6656 3456 (0,0) = (202867556132, 50380134386) :=
  @joinHigh rowCost 6656 128 3328 (0,0) (201420853501, 47665916362) (202867556132, 50380134386) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (202867556132, 50380134386) = (204252882447, 53150539013) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=816) (n:=16)
    (state:=(202867556132, 50380134386)) (result:=(204252882447, 53150539013)) (by decide) (by decide +kernel)

theorem throughHigh6528 : highAcc rowCost 6528 3584 (0,0) = (204252882447, 53150539013) :=
  @joinHigh rowCost 6528 128 3456 (0,0) (202867556132, 50380134386) (204252882447, 53150539013) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (204252882447, 53150539013) = (205572845376, 55977785026) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=800) (n:=16)
    (state:=(204252882447, 53150539013)) (result:=(205572845376, 55977785026)) (by decide) (by decide +kernel)

theorem throughHigh6400 : highAcc rowCost 6400 3712 (0,0) = (205572845376, 55977785026) :=
  @joinHigh rowCost 6400 128 3584 (0,0) (204252882447, 53150539013) (205572845376, 55977785026) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (205572845376, 55977785026) = (206830865243, 58862591777) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=784) (n:=16)
    (state:=(205572845376, 55977785026)) (result:=(206830865243, 58862591777)) (by decide) (by decide +kernel)

theorem throughHigh6272 : highAcc rowCost 6272 3840 (0,0) = (206830865243, 58862591777) :=
  @joinHigh rowCost 6272 128 3712 (0,0) (205572845376, 55977785026) (206830865243, 58862591777) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (206830865243, 58862591777) = (208169176922, 61806645333) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=768) (n:=16)
    (state:=(206830865243, 58862591777)) (result:=(208169176922, 61806645333)) (by decide) (by decide +kernel)

theorem throughHigh6144 : highAcc rowCost 6144 3968 (0,0) = (208169176922, 61806645333) :=
  @joinHigh rowCost 6144 128 3840 (0,0) (206830865243, 58862591777) (208169176922, 61806645333) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (208169176922, 61806645333) = (209520280220, 64812336123) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=752) (n:=16)
    (state:=(208169176922, 61806645333)) (result:=(209520280220, 64812336123)) (by decide) (by decide +kernel)

theorem throughHigh6016 : highAcc rowCost 6016 4096 (0,0) = (209520280220, 64812336123) :=
  @joinHigh rowCost 6016 128 3968 (0,0) (208169176922, 61806645333) (209520280220, 64812336123) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (209520280220, 64812336123) = (210867473546, 67881725182) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=736) (n:=16)
    (state:=(209520280220, 64812336123)) (result:=(210867473546, 67881725182)) (by decide) (by decide +kernel)

theorem throughHigh5888 : highAcc rowCost 5888 4224 (0,0) = (210867473546, 67881725182) :=
  @joinHigh rowCost 5888 128 4096 (0,0) (209520280220, 64812336123) (210867473546, 67881725182) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (210867473546, 67881725182) = (212223601482, 71016699758) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=720) (n:=16)
    (state:=(210867473546, 67881725182)) (result:=(212223601482, 71016699758)) (by decide) (by decide +kernel)

theorem throughHigh5760 : highAcc rowCost 5760 4352 (0,0) = (212223601482, 71016699758) :=
  @joinHigh rowCost 5760 128 4224 (0,0) (210867473546, 67881725182) (212223601482, 71016699758) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (212223601482, 71016699758) = (213578046563, 74219015807) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=704) (n:=16)
    (state:=(212223601482, 71016699758)) (result:=(213578046563, 74219015807)) (by decide) (by decide +kernel)

theorem throughHigh5632 : highAcc rowCost 5632 4480 (0,0) = (213578046563, 74219015807) :=
  @joinHigh rowCost 5632 128 4352 (0,0) (212223601482, 71016699758) (213578046563, 74219015807) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (213578046563, 74219015807) = (214877877796, 77490466262) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=688) (n:=16)
    (state:=(213578046563, 74219015807)) (result:=(214877877796, 77490466262)) (by decide) (by decide +kernel)

theorem throughHigh5504 : highAcc rowCost 5504 4608 (0,0) = (214877877796, 77490466262) :=
  @joinHigh rowCost 5504 128 4480 (0,0) (213578046563, 74219015807) (214877877796, 77490466262) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (214877877796, 77490466262) = (216170423574, 80832887215) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=672) (n:=16)
    (state:=(214877877796, 77490466262)) (result:=(216170423574, 80832887215)) (by decide) (by decide +kernel)

theorem throughHigh5376 : highAcc rowCost 5376 4736 (0,0) = (216170423574, 80832887215) :=
  @joinHigh rowCost 5376 128 4608 (0,0) (214877877796, 77490466262) (216170423574, 80832887215) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (216170423574, 80832887215) = (217452547328, 84248077626) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=656) (n:=16)
    (state:=(216170423574, 80832887215)) (result:=(217452547328, 84248077626)) (by decide) (by decide +kernel)

theorem throughHigh5248 : highAcc rowCost 5248 4864 (0,0) = (217452547328, 84248077626) :=
  @joinHigh rowCost 5248 128 4736 (0,0) (216170423574, 80832887215) (217452547328, 84248077626) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (217452547328, 84248077626) = (218680684588, 87737930651) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=640) (n:=16)
    (state:=(217452547328, 84248077626)) (result:=(218680684588, 87737930651)) (by decide) (by decide +kernel)

theorem throughHigh5120 : highAcc rowCost 5120 4992 (0,0) = (218680684588, 87737930651) :=
  @joinHigh rowCost 5120 128 4864 (0,0) (217452547328, 84248077626) (218680684588, 87737930651) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (218680684588, 87737930651) = (219891691552, 91304483556) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=624) (n:=16)
    (state:=(218680684588, 87737930651)) (result:=(219891691552, 91304483556)) (by decide) (by decide +kernel)

theorem throughHigh4992 : highAcc rowCost 4992 5120 (0,0) = (219891691552, 91304483556) :=
  @joinHigh rowCost 4992 128 4992 (0,0) (218680684588, 87737930651) (219891691552, 91304483556) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (219891691552, 91304483556) = (221089340436, 94949752952) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=608) (n:=16)
    (state:=(219891691552, 91304483556)) (result:=(221089340436, 94949752952)) (by decide) (by decide +kernel)

theorem throughHigh4864 : highAcc rowCost 4864 5248 (0,0) = (221089340436, 94949752952) :=
  @joinHigh rowCost 4864 128 5120 (0,0) (219891691552, 91304483556) (221089340436, 94949752952) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (221089340436, 94949752952) = (222233063705, 98675915257) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=592) (n:=16)
    (state:=(221089340436, 94949752952)) (result:=(222233063705, 98675915257)) (by decide) (by decide +kernel)

theorem throughHigh4736 : highAcc rowCost 4736 5376 (0,0) = (222233063705, 98675915257) :=
  @joinHigh rowCost 4736 128 5248 (0,0) (221089340436, 94949752952) (222233063705, 98675915257) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (222233063705, 98675915257) = (223361017216, 102485300368) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=576) (n:=16)
    (state:=(222233063705, 98675915257)) (result:=(223361017216, 102485300368)) (by decide) (by decide +kernel)

theorem throughHigh4608 : highAcc rowCost 4608 5504 (0,0) = (223361017216, 102485300368) :=
  @joinHigh rowCost 4608 128 5376 (0,0) (222233063705, 98675915257) (223361017216, 102485300368) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (223361017216, 102485300368) = (224472273049, 106380269390) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=560) (n:=16)
    (state:=(223361017216, 102485300368)) (result:=(224472273049, 106380269390)) (by decide) (by decide +kernel)

theorem throughHigh4480 : highAcc rowCost 4480 5632 (0,0) = (224472273049, 106380269390) :=
  @joinHigh rowCost 4480 128 5504 (0,0) (223361017216, 102485300368) (224472273049, 106380269390) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (224472273049, 106380269390) = (225534611537, 110363395654) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=544) (n:=16)
    (state:=(224472273049, 106380269390)) (result:=(225534611537, 110363395654)) (by decide) (by decide +kernel)

theorem throughHigh4352 : highAcc rowCost 4352 5760 (0,0) = (225534611537, 110363395654) :=
  @joinHigh rowCost 4352 128 5632 (0,0) (224472273049, 106380269390) (225534611537, 110363395654) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (225534611537, 110363395654) = (226584692959, 114437399792) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=528) (n:=16)
    (state:=(225534611537, 110363395654)) (result:=(226584692959, 114437399792)) (by decide) (by decide +kernel)

theorem throughHigh4224 : highAcc rowCost 4224 5888 (0,0) = (226584692959, 114437399792) :=
  @joinHigh rowCost 4224 128 5760 (0,0) (225534611537, 110363395654) (226584692959, 114437399792) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (226584692959, 114437399792) = (227609379791, 118605077372) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=512) (n:=16)
    (state:=(226584692959, 114437399792)) (result:=(227609379791, 118605077372)) (by decide) (by decide +kernel)

theorem throughHigh4096 : highAcc rowCost 4096 6016 (0,0) = (227609379791, 118605077372) :=
  @joinHigh rowCost 4096 128 5888 (0,0) (226584692959, 114437399792) (227609379791, 118605077372) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (227609379791, 118605077372) = (228598039732, 122869501076) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=496) (n:=16)
    (state:=(227609379791, 118605077372)) (result:=(228598039732, 122869501076)) (by decide) (by decide +kernel)

theorem throughHigh3968 : highAcc rowCost 3968 6144 (0,0) = (228598039732, 122869501076) :=
  @joinHigh rowCost 3968 128 6016 (0,0) (227609379791, 118605077372) (228598039732, 122869501076) throughHigh4096 high3968

end OppermannP2.HalfGreaves.MixedFamily.MixedRow51
