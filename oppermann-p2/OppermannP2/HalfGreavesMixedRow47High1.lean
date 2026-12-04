import OppermannP2.HalfGreavesMixedRow47High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow47

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (202303287165, 44286505100) = (203931282355, 47013889550) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=832) (n:=16)
    (state:=(202303287165, 44286505100)) (result:=(203931282355, 47013889550)) (by decide) (by decide +kernel)

theorem throughHigh6656 : highAcc rowCost 6656 3200 (0,0) = (203931282355, 47013889550) :=
  @joinHigh rowCost 6656 128 3072 (0,0) (202303287165, 44286505100) (203931282355, 47013889550) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (203931282355, 47013889550) = (205489961653, 49800016228) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=816) (n:=16)
    (state:=(203931282355, 47013889550)) (result:=(205489961653, 49800016228)) (by decide) (by decide +kernel)

theorem throughHigh6528 : highAcc rowCost 6528 3328 (0,0) = (205489961653, 49800016228) :=
  @joinHigh rowCost 6528 128 3200 (0,0) (203931282355, 47013889550) (205489961653, 49800016228) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (205489961653, 49800016228) = (206965890599, 52645461671) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=800) (n:=16)
    (state:=(205489961653, 49800016228)) (result:=(206965890599, 52645461671)) (by decide) (by decide +kernel)

theorem throughHigh6400 : highAcc rowCost 6400 3456 (0,0) = (206965890599, 52645461671) :=
  @joinHigh rowCost 6400 128 3328 (0,0) (205489961653, 49800016228) (206965890599, 52645461671) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (206965890599, 52645461671) = (208379203305, 55550900916) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=784) (n:=16)
    (state:=(206965890599, 52645461671)) (result:=(208379203305, 55550900916)) (by decide) (by decide +kernel)

theorem throughHigh6272 : highAcc rowCost 6272 3584 (0,0) = (208379203305, 55550900916) :=
  @joinHigh rowCost 6272 128 3456 (0,0) (206965890599, 52645461671) (208379203305, 55550900916) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (208379203305, 55550900916) = (209725832151, 58517096747) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=768) (n:=16)
    (state:=(208379203305, 55550900916)) (result:=(209725832151, 58517096747)) (by decide) (by decide +kernel)

theorem throughHigh6144 : highAcc rowCost 6144 3712 (0,0) = (209725832151, 58517096747) :=
  @joinHigh rowCost 6144 128 3584 (0,0) (208379203305, 55550900916) (209725832151, 58517096747) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (209725832151, 58517096747) = (211009266561, 61544883799) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=752) (n:=16)
    (state:=(209725832151, 58517096747)) (result:=(211009266561, 61544883799)) (by decide) (by decide +kernel)

theorem throughHigh6016 : highAcc rowCost 6016 3840 (0,0) = (211009266561, 61544883799) :=
  @joinHigh rowCost 6016 128 3712 (0,0) (209725832151, 58517096747) (211009266561, 61544883799) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (211009266561, 61544883799) = (212374614839, 64636116234) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=736) (n:=16)
    (state:=(211009266561, 61544883799)) (result:=(212374614839, 64636116234)) (by decide) (by decide +kernel)

theorem throughHigh5888 : highAcc rowCost 5888 3968 (0,0) = (212374614839, 64636116234) :=
  @joinHigh rowCost 5888 128 3840 (0,0) (211009266561, 61544883799) (212374614839, 64636116234) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (212374614839, 64636116234) = (213753013154, 67793393948) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=720) (n:=16)
    (state:=(212374614839, 64636116234)) (result:=(213753013154, 67793393948)) (by decide) (by decide +kernel)

theorem throughHigh5760 : highAcc rowCost 5760 4096 (0,0) = (213753013154, 67793393948) :=
  @joinHigh rowCost 5760 128 3968 (0,0) (212374614839, 64636116234) (213753013154, 67793393948) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (213753013154, 67793393948) = (215127422506, 71018978002) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=704) (n:=16)
    (state:=(213753013154, 67793393948)) (result:=(215127422506, 71018978002)) (by decide) (by decide +kernel)

theorem throughHigh5632 : highAcc rowCost 5632 4224 (0,0) = (215127422506, 71018978002) :=
  @joinHigh rowCost 5632 128 4096 (0,0) (213753013154, 67793393948) (215127422506, 71018978002) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (215127422506, 71018978002) = (216510946967, 74314953994) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=688) (n:=16)
    (state:=(215127422506, 71018978002)) (result:=(216510946967, 74314953994)) (by decide) (by decide +kernel)

theorem throughHigh5504 : highAcc rowCost 5504 4352 (0,0) = (216510946967, 74314953994) :=
  @joinHigh rowCost 5504 128 4224 (0,0) (215127422506, 71018978002) (216510946967, 74314953994) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (216510946967, 74314953994) = (217892754575, 77683276860) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=672) (n:=16)
    (state:=(216510946967, 74314953994)) (result:=(217892754575, 77683276860)) (by decide) (by decide +kernel)

theorem throughHigh5376 : highAcc rowCost 5376 4480 (0,0) = (217892754575, 77683276860) :=
  @joinHigh rowCost 5376 128 4352 (0,0) (216510946967, 74314953994) (217892754575, 77683276860) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (217892754575, 77683276860) = (219218845024, 81125948188) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=656) (n:=16)
    (state:=(217892754575, 77683276860)) (result:=(219218845024, 81125948188)) (by decide) (by decide +kernel)

theorem throughHigh5248 : highAcc rowCost 5248 4608 (0,0) = (219218845024, 81125948188) :=
  @joinHigh rowCost 5248 128 4480 (0,0) (217892754575, 77683276860) (219218845024, 81125948188) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (219218845024, 81125948188) = (220537502838, 84645023285) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=640) (n:=16)
    (state:=(219218845024, 81125948188)) (result:=(220537502838, 84645023285)) (by decide) (by decide +kernel)

theorem throughHigh5120 : highAcc rowCost 5120 4736 (0,0) = (220537502838, 84645023285) :=
  @joinHigh rowCost 5120 128 4608 (0,0) (219218845024, 81125948188) (220537502838, 84645023285) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (220537502838, 84645023285) = (221845528082, 88242527254) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=624) (n:=16)
    (state:=(220537502838, 84645023285)) (result:=(221845528082, 88242527254)) (by decide) (by decide +kernel)

theorem throughHigh4992 : highAcc rowCost 4992 4864 (0,0) = (221845528082, 88242527254) :=
  @joinHigh rowCost 4992 128 4736 (0,0) (220537502838, 84645023285) (221845528082, 88242527254) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (221845528082, 88242527254) = (223098476195, 91920593832) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=608) (n:=16)
    (state:=(221845528082, 88242527254)) (result:=(223098476195, 91920593832)) (by decide) (by decide +kernel)

theorem throughHigh4864 : highAcc rowCost 4864 4992 (0,0) = (223098476195, 91920593832) :=
  @joinHigh rowCost 4864 128 4864 (0,0) (221845528082, 88242527254) (223098476195, 91920593832) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (223098476195, 91920593832) = (224333947947, 95681518980) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=592) (n:=16)
    (state:=(223098476195, 91920593832)) (result:=(224333947947, 95681518980)) (by decide) (by decide +kernel)

theorem throughHigh4736 : highAcc rowCost 4736 5120 (0,0) = (224333947947, 95681518980) :=
  @joinHigh rowCost 4736 128 4992 (0,0) (223098476195, 91920593832) (224333947947, 95681518980) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (224333947947, 95681518980) = (225555791758, 99527588001) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=576) (n:=16)
    (state:=(224333947947, 95681518980)) (result:=(225555791758, 99527588001)) (by decide) (by decide +kernel)

theorem throughHigh4608 : highAcc rowCost 4608 5248 (0,0) = (225555791758, 99527588001) :=
  @joinHigh rowCost 4608 128 5120 (0,0) (224333947947, 95681518980) (225555791758, 99527588001) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (225555791758, 99527588001) = (226722620547, 103461266787) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=560) (n:=16)
    (state:=(225555791758, 99527588001)) (result:=(226722620547, 103461266787)) (by decide) (by decide +kernel)

theorem throughHigh4480 : highAcc rowCost 4480 5376 (0,0) = (226722620547, 103461266787) :=
  @joinHigh rowCost 4480 128 5248 (0,0) (225555791758, 99527588001) (226722620547, 103461266787) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (226722620547, 103461266787) = (227873360998, 107485196410) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=544) (n:=16)
    (state:=(226722620547, 103461266787)) (result:=(227873360998, 107485196410)) (by decide) (by decide +kernel)

theorem throughHigh4352 : highAcc rowCost 4352 5504 (0,0) = (227873360998, 107485196410) :=
  @joinHigh rowCost 4352 128 5376 (0,0) (226722620547, 103461266787) (227873360998, 107485196410) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (227873360998, 107485196410) = (229007066444, 111602065214) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=528) (n:=16)
    (state:=(227873360998, 107485196410)) (result:=(229007066444, 111602065214)) (by decide) (by decide +kernel)

theorem throughHigh4224 : highAcc rowCost 4224 5632 (0,0) = (229007066444, 111602065214) :=
  @joinHigh rowCost 4224 128 5504 (0,0) (227873360998, 107485196410) (229007066444, 111602065214) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (229007066444, 111602065214) = (230090866315, 115814801366) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=512) (n:=16)
    (state:=(229007066444, 111602065214)) (result:=(230090866315, 115814801366)) (by decide) (by decide +kernel)

theorem throughHigh4096 : highAcc rowCost 4096 5760 (0,0) = (230090866315, 115814801366) :=
  @joinHigh rowCost 4096 128 5632 (0,0) (229007066444, 111602065214) (230090866315, 115814801366) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (230090866315, 115814801366) = (231162161504, 120126505945) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=496) (n:=16)
    (state:=(230090866315, 115814801366)) (result:=(231162161504, 120126505945)) (by decide) (by decide +kernel)

theorem throughHigh3968 : highAcc rowCost 3968 5888 (0,0) = (231162161504, 120126505945) :=
  @joinHigh rowCost 3968 128 5760 (0,0) (230090866315, 115814801366) (231162161504, 120126505945) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (231162161504, 120126505945) = (232207549080, 124540377980) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=480) (n:=16)
    (state:=(231162161504, 120126505945)) (result:=(232207549080, 124540377980)) (by decide) (by decide +kernel)

theorem throughHigh3840 : highAcc rowCost 3840 6016 (0,0) = (232207549080, 124540377980) :=
  @joinHigh rowCost 3840 128 5888 (0,0) (231162161504, 120126505945) (232207549080, 124540377980) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (232207549080, 124540377980) = (233216181949, 129059930402) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=464) (n:=16)
    (state:=(232207549080, 124540377980)) (result:=(233216181949, 129059930402)) (by decide) (by decide +kernel)

theorem throughHigh3712 : highAcc rowCost 3712 6144 (0,0) = (233216181949, 129059930402) :=
  @joinHigh rowCost 3712 128 6016 (0,0) (232207549080, 124540377980) (233216181949, 129059930402) throughHigh3840 high3712

end OppermannP2.HalfGreaves.MixedFamily.MixedRow47
