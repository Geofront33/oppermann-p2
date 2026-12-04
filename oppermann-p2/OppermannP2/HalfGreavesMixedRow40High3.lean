import OppermannP2.HalfGreavesMixedRow40High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (233400032264, 94047942959) = (234718233532, 98119681957) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=560) (n:=16)
    (state:=(233400032264, 94047942959)) (result:=(234718233532, 98119681957)) (by decide) (by decide +kernel)

theorem throughHigh4480 : highAcc rowCost 4480 4736 (0,0) = (234718233532, 98119681957) :=
  @joinHigh rowCost 4480 128 4608 (0,0) (233400032264, 94047942959) (234718233532, 98119681957) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (234718233532, 98119681957) = (236031998640, 102286754078) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=544) (n:=16)
    (state:=(234718233532, 98119681957)) (result:=(236031998640, 102286754078)) (by decide) (by decide +kernel)

theorem throughHigh4352 : highAcc rowCost 4352 4864 (0,0) = (236031998640, 102286754078) :=
  @joinHigh rowCost 4352 128 4736 (0,0) (234718233532, 98119681957) (236031998640, 102286754078) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (236031998640, 102286754078) = (237309110623, 106552102758) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=528) (n:=16)
    (state:=(236031998640, 102286754078)) (result:=(237309110623, 106552102758)) (by decide) (by decide +kernel)

theorem throughHigh4224 : highAcc rowCost 4224 4992 (0,0) = (237309110623, 106552102758) :=
  @joinHigh rowCost 4224 128 4864 (0,0) (236031998640, 102286754078) (237309110623, 106552102758) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (237309110623, 106552102758) = (238552339787, 110918929339) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=512) (n:=16)
    (state:=(237309110623, 106552102758)) (result:=(238552339787, 110918929339)) (by decide) (by decide +kernel)

theorem throughHigh4096 : highAcc rowCost 4096 5120 (0,0) = (238552339787, 110918929339) :=
  @joinHigh rowCost 4096 128 4992 (0,0) (237309110623, 106552102758) (238552339787, 110918929339) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (238552339787, 110918929339) = (239785747725, 115390494818) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=496) (n:=16)
    (state:=(238552339787, 110918929339)) (result:=(239785747725, 115390494818)) (by decide) (by decide +kernel)

theorem throughHigh3968 : highAcc rowCost 3968 5248 (0,0) = (239785747725, 115390494818) :=
  @joinHigh rowCost 3968 128 5120 (0,0) (238552339787, 110918929339) (239785747725, 115390494818) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (239785747725, 115390494818) = (240978582705, 119970212872) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=480) (n:=16)
    (state:=(239785747725, 115390494818)) (result:=(240978582705, 119970212872)) (by decide) (by decide +kernel)

theorem throughHigh3840 : highAcc rowCost 3840 5376 (0,0) = (240978582705, 119970212872) :=
  @joinHigh rowCost 3840 128 5248 (0,0) (239785747725, 115390494818) (240978582705, 119970212872) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (240978582705, 119970212872) = (242141363574, 124661829714) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=464) (n:=16)
    (state:=(240978582705, 119970212872)) (result:=(242141363574, 124661829714)) (by decide) (by decide +kernel)

theorem throughHigh3712 : highAcc rowCost 3712 5504 (0,0) = (242141363574, 124661829714) :=
  @joinHigh rowCost 3712 128 5376 (0,0) (240978582705, 119970212872) (242141363574, 124661829714) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (242141363574, 124661829714) = (243293290353, 129469175736) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=448) (n:=16)
    (state:=(242141363574, 124661829714)) (result:=(243293290353, 129469175736)) (by decide) (by decide +kernel)

theorem throughHigh3584 : highAcc rowCost 3584 5632 (0,0) = (243293290353, 129469175736) :=
  @joinHigh rowCost 3584 128 5504 (0,0) (242141363574, 124661829714) (243293290353, 129469175736) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (243293290353, 129469175736) = (244398832894, 134396365302) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=432) (n:=16)
    (state:=(243293290353, 129469175736)) (result:=(244398832894, 134396365302)) (by decide) (by decide +kernel)

theorem throughHigh3456 : highAcc rowCost 3456 5760 (0,0) = (244398832894, 134396365302) :=
  @joinHigh rowCost 3456 128 5632 (0,0) (243293290353, 129469175736) (244398832894, 134396365302) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (244398832894, 134396365302) = (245484597494, 139447859114) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=416) (n:=16)
    (state:=(244398832894, 134396365302)) (result:=(245484597494, 139447859114)) (by decide) (by decide +kernel)

theorem throughHigh3328 : highAcc rowCost 3328 5888 (0,0) = (245484597494, 139447859114) :=
  @joinHigh rowCost 3328 128 5760 (0,0) (244398832894, 134396365302) (245484597494, 139447859114) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (245484597494, 139447859114) = (246557422053, 144628266571) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=400) (n:=16)
    (state:=(245484597494, 139447859114)) (result:=(246557422053, 144628266571)) (by decide) (by decide +kernel)

theorem throughHigh3200 : highAcc rowCost 3200 6016 (0,0) = (246557422053, 144628266571) :=
  @joinHigh rowCost 3200 128 5888 (0,0) (245484597494, 139447859114) (246557422053, 144628266571) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (246557422053, 144628266571) = (247579843271, 149942590141) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=384) (n:=16)
    (state:=(246557422053, 144628266571)) (result:=(247579843271, 149942590141)) (by decide) (by decide +kernel)

theorem throughHigh3072 : highAcc rowCost 3072 6144 (0,0) = (247579843271, 149942590141) :=
  @joinHigh rowCost 3072 128 6016 (0,0) (246557422053, 144628266571) (247579843271, 149942590141) throughHigh3200 high3072

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
