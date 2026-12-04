import OppermannP2.HalfGreavesMixedRow50High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow50

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3776 : highAcc rowCost 3776 128 (229735343413, 124373586895) = (230717462435, 128801849634) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=472) (n:=16)
    (state:=(229735343413, 124373586895)) (result:=(230717462435, 128801849634)) (by decide) (by decide +kernel)

theorem throughHigh3776 : highAcc rowCost 3776 6272 (0,0) = (230717462435, 128801849634) :=
  @joinHigh rowCost 3776 128 6144 (0,0) (229735343413, 124373586895) (230717462435, 128801849634) throughHigh3904 high3776

set_option maxHeartbeats 0 in
private theorem high3648 : highAcc rowCost 3648 128 (230717462435, 128801849634) = (231666023908, 133335794575) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=456) (n:=16)
    (state:=(230717462435, 128801849634)) (result:=(231666023908, 133335794575)) (by decide) (by decide +kernel)

theorem throughHigh3648 : highAcc rowCost 3648 6400 (0,0) = (231666023908, 133335794575) :=
  @joinHigh rowCost 3648 128 6272 (0,0) (230717462435, 128801849634) (231666023908, 133335794575) throughHigh3776 high3648

set_option maxHeartbeats 0 in
private theorem high3520 : highAcc rowCost 3520 128 (231666023908, 133335794575) = (232591835871, 137979229291) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=440) (n:=16)
    (state:=(231666023908, 133335794575)) (result:=(232591835871, 137979229291)) (by decide) (by decide +kernel)

theorem throughHigh3520 : highAcc rowCost 3520 6528 (0,0) = (232591835871, 137979229291) :=
  @joinHigh rowCost 3520 128 6400 (0,0) (231666023908, 133335794575) (232591835871, 137979229291) throughHigh3648 high3520

set_option maxHeartbeats 0 in
private theorem high3392 : highAcc rowCost 3392 128 (232591835871, 137979229291) = (233507072763, 142736110748) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=424) (n:=16)
    (state:=(232591835871, 137979229291)) (result:=(233507072763, 142736110748)) (by decide) (by decide +kernel)

theorem throughHigh3392 : highAcc rowCost 3392 6656 (0,0) = (233507072763, 142736110748) :=
  @joinHigh rowCost 3392 128 6528 (0,0) (232591835871, 137979229291) (233507072763, 142736110748) throughHigh3520 high3392

set_option maxHeartbeats 0 in
private theorem high3264 : highAcc rowCost 3264 128 (233507072763, 142736110748) = (234380384555, 147610704403) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=408) (n:=16)
    (state:=(233507072763, 142736110748)) (result:=(234380384555, 147610704403)) (by decide) (by decide +kernel)

theorem throughHigh3264 : highAcc rowCost 3264 6784 (0,0) = (234380384555, 147610704403) :=
  @joinHigh rowCost 3264 128 6656 (0,0) (233507072763, 142736110748) (234380384555, 147610704403) throughHigh3392 high3264

set_option maxHeartbeats 0 in
private theorem high3136 : highAcc rowCost 3136 128 (234380384555, 147610704403) = (235244386368, 152607586973) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=392) (n:=16)
    (state:=(234380384555, 147610704403)) (result:=(235244386368, 152607586973)) (by decide) (by decide +kernel)

theorem throughHigh3136 : highAcc rowCost 3136 6912 (0,0) = (235244386368, 152607586973) :=
  @joinHigh rowCost 3136 128 6784 (0,0) (234380384555, 147610704403) (235244386368, 152607586973) throughHigh3264 high3136

set_option maxHeartbeats 0 in
private theorem high3008 : highAcc rowCost 3008 128 (235244386368, 152607586973) = (236136861602, 157731949788) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=376) (n:=16)
    (state:=(235244386368, 152607586973)) (result:=(236136861602, 157731949788)) (by decide) (by decide +kernel)

theorem throughHigh3008 : highAcc rowCost 3008 7040 (0,0) = (236136861602, 157731949788) :=
  @joinHigh rowCost 3008 128 6912 (0,0) (235244386368, 152607586973) (236136861602, 157731949788) throughHigh3136 high3008

set_option maxHeartbeats 0 in
private theorem high2880 : highAcc rowCost 2880 128 (236136861602, 157731949788) = (236974977715, 162989248451) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=360) (n:=16)
    (state:=(236136861602, 157731949788)) (result:=(236974977715, 162989248451)) (by decide) (by decide +kernel)

theorem throughHigh2880 : highAcc rowCost 2880 7168 (0,0) = (236974977715, 162989248451) :=
  @joinHigh rowCost 2880 128 7040 (0,0) (236136861602, 157731949788) (236974977715, 162989248451) throughHigh3008 high2880

set_option maxHeartbeats 0 in
private theorem high2752 : highAcc rowCost 2752 128 (236974977715, 162989248451) = (237793028479, 168385272708) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=344) (n:=16)
    (state:=(236974977715, 162989248451)) (result:=(237793028479, 168385272708)) (by decide) (by decide +kernel)

theorem throughHigh2752 : highAcc rowCost 2752 7296 (0,0) = (237793028479, 168385272708) :=
  @joinHigh rowCost 2752 128 7168 (0,0) (236974977715, 162989248451) (237793028479, 168385272708) throughHigh2880 high2752

set_option maxHeartbeats 0 in
private theorem high2624 : highAcc rowCost 2624 128 (237793028479, 168385272708) = (238605418775, 173925994063) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=328) (n:=16)
    (state:=(237793028479, 168385272708)) (result:=(238605418775, 173925994063)) (by decide) (by decide +kernel)

theorem throughHigh2624 : highAcc rowCost 2624 7424 (0,0) = (238605418775, 173925994063) :=
  @joinHigh rowCost 2624 128 7296 (0,0) (237793028479, 168385272708) (238605418775, 173925994063) throughHigh2752 high2624

set_option maxHeartbeats 0 in
private theorem high2496 : highAcc rowCost 2496 128 (238605418775, 173925994063) = (239411685582, 179617805924) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=312) (n:=16)
    (state:=(238605418775, 173925994063)) (result:=(239411685582, 179617805924)) (by decide) (by decide +kernel)

theorem throughHigh2496 : highAcc rowCost 2496 7552 (0,0) = (239411685582, 179617805924) :=
  @joinHigh rowCost 2496 128 7424 (0,0) (238605418775, 173925994063) (239411685582, 179617805924) throughHigh2624 high2496

set_option maxHeartbeats 0 in
private theorem high2368 : highAcc rowCost 2368 128 (239411685582, 179617805924) = (240220185563, 185467605526) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=296) (n:=16)
    (state:=(239411685582, 179617805924)) (result:=(240220185563, 185467605526)) (by decide) (by decide +kernel)

theorem throughHigh2368 : highAcc rowCost 2368 7680 (0,0) = (240220185563, 185467605526) :=
  @joinHigh rowCost 2368 128 7552 (0,0) (239411685582, 179617805924) (240220185563, 185467605526) throughHigh2496 high2368

set_option maxHeartbeats 0 in
private theorem high2240 : highAcc rowCost 2240 128 (240220185563, 185467605526) = (241176061230, 191485833099) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=280) (n:=16)
    (state:=(240220185563, 185467605526)) (result:=(241176061230, 191485833099)) (by decide) (by decide +kernel)

theorem throughHigh2240 : highAcc rowCost 2240 7808 (0,0) = (241176061230, 191485833099) :=
  @joinHigh rowCost 2240 128 7680 (0,0) (240220185563, 185467605526) (241176061230, 191485833099) throughHigh2368 high2240

set_option maxHeartbeats 0 in
private theorem high2112 : highAcc rowCost 2112 128 (241176061230, 191485833099) = (242268047471, 197684757395) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=264) (n:=16)
    (state:=(241176061230, 191485833099)) (result:=(242268047471, 197684757395)) (by decide) (by decide +kernel)

theorem throughHigh2112 : highAcc rowCost 2112 7936 (0,0) = (242268047471, 197684757395) :=
  @joinHigh rowCost 2112 128 7808 (0,0) (241176061230, 191485833099) (242268047471, 197684757395) throughHigh2240 high2112

set_option maxHeartbeats 0 in
private theorem high1984 : highAcc rowCost 1984 128 (242268047471, 197684757395) = (243486116980, 204077338068) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=248) (n:=16)
    (state:=(242268047471, 197684757395)) (result:=(243486116980, 204077338068)) (by decide) (by decide +kernel)

theorem throughHigh1984 : highAcc rowCost 1984 8064 (0,0) = (243486116980, 204077338068) :=
  @joinHigh rowCost 1984 128 7936 (0,0) (242268047471, 197684757395) (243486116980, 204077338068) throughHigh2112 high1984

set_option maxHeartbeats 0 in
private theorem high1856 : highAcc rowCost 1856 128 (243486116980, 204077338068) = (244820989320, 210677324422) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=232) (n:=16)
    (state:=(243486116980, 204077338068)) (result:=(244820989320, 210677324422)) (by decide) (by decide +kernel)

theorem throughHigh1856 : highAcc rowCost 1856 8192 (0,0) = (244820989320, 210677324422) :=
  @joinHigh rowCost 1856 128 8064 (0,0) (243486116980, 204077338068) (244820989320, 210677324422) throughHigh1984 high1856

set_option maxHeartbeats 0 in
private theorem high1728 : highAcc rowCost 1728 128 (244820989320, 210677324422) = (246264275333, 217499368024) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=216) (n:=16)
    (state:=(244820989320, 210677324422)) (result:=(246264275333, 217499368024)) (by decide) (by decide +kernel)

theorem throughHigh1728 : highAcc rowCost 1728 8320 (0,0) = (246264275333, 217499368024) :=
  @joinHigh rowCost 1728 128 8192 (0,0) (244820989320, 210677324422) (246264275333, 217499368024) throughHigh1856 high1728

set_option maxHeartbeats 0 in
private theorem high1600 : highAcc rowCost 1600 128 (246264275333, 217499368024) = (247808226137, 224559145205) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=200) (n:=16)
    (state:=(246264275333, 217499368024)) (result:=(247808226137, 224559145205)) (by decide) (by decide +kernel)

theorem throughHigh1600 : highAcc rowCost 1600 8448 (0,0) = (247808226137, 224559145205) :=
  @joinHigh rowCost 1600 128 8320 (0,0) (246264275333, 217499368024) (247808226137, 224559145205) throughHigh1728 high1600

set_option maxHeartbeats 0 in
private theorem high1472 : highAcc rowCost 1472 128 (247808226137, 224559145205) = (249445752187, 231873498133) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=184) (n:=16)
    (state:=(247808226137, 224559145205)) (result:=(249445752187, 231873498133)) (by decide) (by decide +kernel)

theorem throughHigh1472 : highAcc rowCost 1472 8576 (0,0) = (249445752187, 231873498133) :=
  @joinHigh rowCost 1472 128 8448 (0,0) (247808226137, 224559145205) (249445752187, 231873498133) throughHigh1600 high1472

set_option maxHeartbeats 0 in
private theorem high1344 : highAcc rowCost 1344 128 (249445752187, 231873498133) = (251170273781, 239460594065) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=168) (n:=16)
    (state:=(249445752187, 231873498133)) (result:=(251170273781, 239460594065)) (by decide) (by decide +kernel)

theorem throughHigh1344 : highAcc rowCost 1344 8704 (0,0) = (251170273781, 239460594065) :=
  @joinHigh rowCost 1344 128 8576 (0,0) (249445752187, 231873498133) (251170273781, 239460594065) throughHigh1472 high1344

set_option maxHeartbeats 0 in
private theorem high1216 : highAcc rowCost 1216 128 (251170273781, 239460594065) = (252975618833, 247340104451) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=152) (n:=16)
    (state:=(251170273781, 239460594065)) (result:=(252975618833, 247340104451)) (by decide) (by decide +kernel)

theorem throughHigh1216 : highAcc rowCost 1216 8832 (0,0) = (252975618833, 247340104451) :=
  @joinHigh rowCost 1216 128 8704 (0,0) (251170273781, 239460594065) (252975618833, 247340104451) throughHigh1344 high1216

set_option maxHeartbeats 0 in
private theorem high1088 : highAcc rowCost 1088 128 (252975618833, 247340104451) = (254856087869, 255533414070) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=136) (n:=16)
    (state:=(252975618833, 247340104451)) (result:=(254856087869, 255533414070)) (by decide) (by decide +kernel)

theorem throughHigh1088 : highAcc rowCost 1088 8960 (0,0) = (254856087869, 255533414070) :=
  @joinHigh rowCost 1088 128 8832 (0,0) (252975618833, 247340104451) (254856087869, 255533414070) throughHigh1216 high1088

set_option maxHeartbeats 0 in
private theorem high960 : highAcc rowCost 960 128 (254856087869, 255533414070) = (256806422835, 264063864757) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=120) (n:=16)
    (state:=(254856087869, 255533414070)) (result:=(256806422835, 264063864757)) (by decide) (by decide +kernel)

theorem throughHigh960 : highAcc rowCost 960 9088 (0,0) = (256806422835, 264063864757) :=
  @joinHigh rowCost 960 128 8960 (0,0) (254856087869, 255533414070) (256806422835, 264063864757) throughHigh1088 high960

set_option maxHeartbeats 0 in
private theorem high832 : highAcc rowCost 832 128 (256806422835, 264063864757) = (258821791328, 272957040453) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=104) (n:=16)
    (state:=(256806422835, 264063864757)) (result:=(258821791328, 272957040453)) (by decide) (by decide +kernel)

theorem throughHigh832 : highAcc rowCost 832 9216 (0,0) = (258821791328, 272957040453) :=
  @joinHigh rowCost 832 128 9088 (0,0) (256806422835, 264063864757) (258821791328, 272957040453) throughHigh960 high832

end OppermannP2.HalfGreaves.MixedFamily.MixedRow50
