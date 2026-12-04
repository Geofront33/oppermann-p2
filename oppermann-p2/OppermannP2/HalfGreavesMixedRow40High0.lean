import OppermannP2.HalfGreavesMixedRow40Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9088 : highAcc rowCost 9088 128 (0, 0) = (96143724934, 689172397) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1136) (n:=16)
    (state:=(0, 0)) (result:=(96143724934, 689172397)) (by decide) (by decide +kernel)

theorem throughHigh9088 : highAcc rowCost 9088 128 (0,0) = (96143724934, 689172397) :=
  high9088

set_option maxHeartbeats 0 in
private theorem high8960 : highAcc rowCost 8960 128 (96143724934, 689172397) = (102053563603, 1785481445) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1120) (n:=16)
    (state:=(96143724934, 689172397)) (result:=(102053563603, 1785481445)) (by decide) (by decide +kernel)

theorem throughHigh8960 : highAcc rowCost 8960 256 (0,0) = (102053563603, 1785481445) :=
  @joinHigh rowCost 8960 128 128 (0,0) (96143724934, 689172397) (102053563603, 1785481445) throughHigh9088 high8960

set_option maxHeartbeats 0 in
private theorem high8832 : highAcc rowCost 8832 128 (102053563603, 1785481445) = (112097172818, 2966637186) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1104) (n:=16)
    (state:=(102053563603, 1785481445)) (result:=(112097172818, 2966637186)) (by decide) (by decide +kernel)

theorem throughHigh8832 : highAcc rowCost 8832 384 (0,0) = (112097172818, 2966637186) :=
  @joinHigh rowCost 8832 128 256 (0,0) (102053563603, 1785481445) (112097172818, 2966637186) throughHigh8960 high8832

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (112097172818, 2966637186) = (130941181956, 4304814544) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1088) (n:=16)
    (state:=(112097172818, 2966637186)) (result:=(130941181956, 4304814544)) (by decide) (by decide +kernel)

theorem throughHigh8704 : highAcc rowCost 8704 512 (0,0) = (130941181956, 4304814544) :=
  @joinHigh rowCost 8704 128 384 (0,0) (112097172818, 2966637186) (130941181956, 4304814544) throughHigh8832 high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (130941181956, 4304814544) = (140479393703, 5857620871) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1072) (n:=16)
    (state:=(130941181956, 4304814544)) (result:=(140479393703, 5857620871)) (by decide) (by decide +kernel)

theorem throughHigh8576 : highAcc rowCost 8576 640 (0,0) = (140479393703, 5857620871) :=
  @joinHigh rowCost 8576 128 512 (0,0) (130941181956, 4304814544) (140479393703, 5857620871) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (140479393703, 5857620871) = (151675509842, 7510826424) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1056) (n:=16)
    (state:=(140479393703, 5857620871)) (result:=(151675509842, 7510826424)) (by decide) (by decide +kernel)

theorem throughHigh8448 : highAcc rowCost 8448 768 (0,0) = (151675509842, 7510826424) :=
  @joinHigh rowCost 8448 128 640 (0,0) (140479393703, 5857620871) (151675509842, 7510826424) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (151675509842, 7510826424) = (157112244287, 9264952173) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1040) (n:=16)
    (state:=(151675509842, 7510826424)) (result:=(157112244287, 9264952173)) (by decide) (by decide +kernel)

theorem throughHigh8320 : highAcc rowCost 8320 896 (0,0) = (157112244287, 9264952173) :=
  @joinHigh rowCost 8320 128 768 (0,0) (151675509842, 7510826424) (157112244287, 9264952173) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (157112244287, 9264952173) = (164601642110, 11131096804) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1024) (n:=16)
    (state:=(157112244287, 9264952173)) (result:=(164601642110, 11131096804)) (by decide) (by decide +kernel)

theorem throughHigh8192 : highAcc rowCost 8192 1024 (0,0) = (164601642110, 11131096804) :=
  @joinHigh rowCost 8192 128 896 (0,0) (157112244287, 9264952173) (164601642110, 11131096804) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (164601642110, 11131096804) = (168900135901, 13079115900) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1008) (n:=16)
    (state:=(164601642110, 11131096804)) (result:=(168900135901, 13079115900)) (by decide) (by decide +kernel)

theorem throughHigh8064 : highAcc rowCost 8064 1152 (0,0) = (168900135901, 13079115900) :=
  @joinHigh rowCost 8064 128 1024 (0,0) (164601642110, 11131096804) (168900135901, 13079115900) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (168900135901, 13079115900) = (173088031123, 15102274472) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=992) (n:=16)
    (state:=(168900135901, 13079115900)) (result:=(173088031123, 15102274472)) (by decide) (by decide +kernel)

theorem throughHigh7936 : highAcc rowCost 7936 1280 (0,0) = (173088031123, 15102274472) :=
  @joinHigh rowCost 7936 128 1152 (0,0) (168900135901, 13079115900) (173088031123, 15102274472) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (173088031123, 15102274472) = (178696724059, 17209339419) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=976) (n:=16)
    (state:=(173088031123, 15102274472)) (result:=(178696724059, 17209339419)) (by decide) (by decide +kernel)

theorem throughHigh7808 : highAcc rowCost 7808 1408 (0,0) = (178696724059, 17209339419) :=
  @joinHigh rowCost 7808 128 1280 (0,0) (173088031123, 15102274472) (178696724059, 17209339419) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (178696724059, 17209339419) = (183633536885, 19406238907) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=960) (n:=16)
    (state:=(178696724059, 17209339419)) (result:=(183633536885, 19406238907)) (by decide) (by decide +kernel)

theorem throughHigh7680 : highAcc rowCost 7680 1536 (0,0) = (183633536885, 19406238907) :=
  @joinHigh rowCost 7680 128 1408 (0,0) (178696724059, 17209339419) (183633536885, 19406238907) throughHigh7808 high7680

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
