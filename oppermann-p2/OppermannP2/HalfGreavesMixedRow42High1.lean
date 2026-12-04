import OppermannP2.HalfGreavesMixedRow42High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (179807838200, 18574695681) = (184050875582, 20755204674) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=976) (n:=16)
    (state:=(179807838200, 18574695681)) (result:=(184050875582, 20755204674)) (by decide) (by decide +kernel)

theorem throughHigh7808 : highAcc rowCost 7808 1664 (0,0) = (184050875582, 20755204674) :=
  @joinHigh rowCost 7808 128 1536 (0,0) (179807838200, 18574695681) (184050875582, 20755204674) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (184050875582, 20755204674) = (188147156322, 23013626499) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=960) (n:=16)
    (state:=(184050875582, 20755204674)) (result:=(188147156322, 23013626499)) (by decide) (by decide +kernel)

theorem throughHigh7680 : highAcc rowCost 7680 1792 (0,0) = (188147156322, 23013626499) :=
  @joinHigh rowCost 7680 128 1664 (0,0) (184050875582, 20755204674) (188147156322, 23013626499) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (188147156322, 23013626499) = (191608286542, 25344804260) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=944) (n:=16)
    (state:=(188147156322, 23013626499)) (result:=(191608286542, 25344804260)) (by decide) (by decide +kernel)

theorem throughHigh7552 : highAcc rowCost 7552 1920 (0,0) = (191608286542, 25344804260) :=
  @joinHigh rowCost 7552 128 1792 (0,0) (188147156322, 23013626499) (191608286542, 25344804260) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (191608286542, 25344804260) = (194822231497, 27747266875) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=928) (n:=16)
    (state:=(191608286542, 25344804260)) (result:=(194822231497, 27747266875)) (by decide) (by decide +kernel)

theorem throughHigh7424 : highAcc rowCost 7424 2048 (0,0) = (194822231497, 27747266875) :=
  @joinHigh rowCost 7424 128 1920 (0,0) (191608286542, 25344804260) (194822231497, 27747266875) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (194822231497, 27747266875) = (197701142925, 30217503170) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=912) (n:=16)
    (state:=(194822231497, 27747266875)) (result:=(197701142925, 30217503170)) (by decide) (by decide +kernel)

theorem throughHigh7296 : highAcc rowCost 7296 2176 (0,0) = (197701142925, 30217503170) :=
  @joinHigh rowCost 7296 128 2048 (0,0) (194822231497, 27747266875) (197701142925, 30217503170) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (197701142925, 30217503170) = (200324105796, 32754230717) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=896) (n:=16)
    (state:=(197701142925, 30217503170)) (result:=(200324105796, 32754230717)) (by decide) (by decide +kernel)

theorem throughHigh7168 : highAcc rowCost 7168 2304 (0,0) = (200324105796, 32754230717) :=
  @joinHigh rowCost 7168 128 2176 (0,0) (197701142925, 30217503170) (200324105796, 32754230717) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (200324105796, 32754230717) = (202737649766, 35356064386) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=880) (n:=16)
    (state:=(200324105796, 32754230717)) (result:=(202737649766, 35356064386)) (by decide) (by decide +kernel)

theorem throughHigh7040 : highAcc rowCost 7040 2432 (0,0) = (202737649766, 35356064386) :=
  @joinHigh rowCost 7040 128 2304 (0,0) (200324105796, 32754230717) (202737649766, 35356064386) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (202737649766, 35356064386) = (204912036606, 38021768168) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=864) (n:=16)
    (state:=(202737649766, 35356064386)) (result:=(204912036606, 38021768168)) (by decide) (by decide +kernel)

theorem throughHigh6912 : highAcc rowCost 6912 2560 (0,0) = (204912036606, 38021768168) :=
  @joinHigh rowCost 6912 128 2432 (0,0) (202737649766, 35356064386) (204912036606, 38021768168) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (204912036606, 38021768168) = (206921721531, 40750350163) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=848) (n:=16)
    (state:=(204912036606, 38021768168)) (result:=(206921721531, 40750350163)) (by decide) (by decide +kernel)

theorem throughHigh6784 : highAcc rowCost 6784 2688 (0,0) = (206921721531, 40750350163) :=
  @joinHigh rowCost 6784 128 2560 (0,0) (204912036606, 38021768168) (206921721531, 40750350163) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (206921721531, 40750350163) = (208768430951, 43541378453) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=832) (n:=16)
    (state:=(206921721531, 40750350163)) (result:=(208768430951, 43541378453)) (by decide) (by decide +kernel)

theorem throughHigh6656 : highAcc rowCost 6656 2816 (0,0) = (208768430951, 43541378453) :=
  @joinHigh rowCost 6656 128 2688 (0,0) (206921721531, 40750350163) (208768430951, 43541378453) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (208768430951, 43541378453) = (210521447254, 46394806184) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=816) (n:=16)
    (state:=(208768430951, 43541378453)) (result:=(210521447254, 46394806184)) (by decide) (by decide +kernel)

theorem throughHigh6528 : highAcc rowCost 6528 2944 (0,0) = (210521447254, 46394806184) :=
  @joinHigh rowCost 6528 128 2816 (0,0) (208768430951, 43541378453) (210521447254, 46394806184) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (210521447254, 46394806184) = (212171460449, 49310898637) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=800) (n:=16)
    (state:=(210521447254, 46394806184)) (result:=(212171460449, 49310898637)) (by decide) (by decide +kernel)

theorem throughHigh6400 : highAcc rowCost 6400 3072 (0,0) = (212171460449, 49310898637) :=
  @joinHigh rowCost 6400 128 2944 (0,0) (210521447254, 46394806184) (212171460449, 49310898637) throughHigh6528 high6400

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
