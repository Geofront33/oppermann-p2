import OppermannP2.HalfGreavesMixedRow48High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow48

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3648 : highAcc rowCost 3648 128 (232044241336, 127468042872) = (233036230901, 132028524993) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=456) (n:=16)
    (state:=(232044241336, 127468042872)) (result:=(233036230901, 132028524993)) (by decide) (by decide +kernel)

theorem throughHigh3648 : highAcc rowCost 3648 6272 (0,0) = (233036230901, 132028524993) :=
  @joinHigh rowCost 3648 128 6144 (0,0) (232044241336, 127468042872) (233036230901, 132028524993) throughHigh3776 high3648

set_option maxHeartbeats 0 in
private theorem high3520 : highAcc rowCost 3520 128 (233036230901, 132028524993) = (233994325656, 136699641301) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=440) (n:=16)
    (state:=(233036230901, 132028524993)) (result:=(233994325656, 136699641301)) (by decide) (by decide +kernel)

theorem throughHigh3520 : highAcc rowCost 3520 6400 (0,0) = (233994325656, 136699641301) :=
  @joinHigh rowCost 3520 128 6272 (0,0) (233036230901, 132028524993) (233994325656, 136699641301) throughHigh3648 high3520

set_option maxHeartbeats 0 in
private theorem high3392 : highAcc rowCost 3392 128 (233994325656, 136699641301) = (234929442262, 141485474936) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=424) (n:=16)
    (state:=(233994325656, 136699641301)) (result:=(234929442262, 141485474936)) (by decide) (by decide +kernel)

theorem throughHigh3392 : highAcc rowCost 3392 6528 (0,0) = (234929442262, 141485474936) :=
  @joinHigh rowCost 3392 128 6400 (0,0) (233994325656, 136699641301) (234929442262, 141485474936) throughHigh3520 high3392

set_option maxHeartbeats 0 in
private theorem high3264 : highAcc rowCost 3264 128 (234929442262, 141485474936) = (235853877514, 146390277941) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=408) (n:=16)
    (state:=(234929442262, 141485474936)) (result:=(235853877514, 146390277941)) (by decide) (by decide +kernel)

theorem throughHigh3264 : highAcc rowCost 3264 6656 (0,0) = (235853877514, 146390277941) :=
  @joinHigh rowCost 3264 128 6528 (0,0) (234929442262, 141485474936) (235853877514, 146390277941) throughHigh3392 high3264

set_option maxHeartbeats 0 in
private theorem high3136 : highAcc rowCost 3136 128 (235853877514, 146390277941) = (236735966310, 151418636841) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=392) (n:=16)
    (state:=(235853877514, 146390277941)) (result:=(236735966310, 151418636841)) (by decide) (by decide +kernel)

theorem throughHigh3136 : highAcc rowCost 3136 6784 (0,0) = (236735966310, 151418636841) :=
  @joinHigh rowCost 3136 128 6656 (0,0) (235853877514, 146390277941) (236735966310, 151418636841) throughHigh3264 high3136

set_option maxHeartbeats 0 in
private theorem high3008 : highAcc rowCost 3008 128 (236735966310, 151418636841) = (237608651558, 156575477555) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=376) (n:=16)
    (state:=(236735966310, 151418636841)) (result:=(237608651558, 156575477555)) (by decide) (by decide +kernel)

theorem throughHigh3008 : highAcc rowCost 3008 6912 (0,0) = (237608651558, 156575477555) :=
  @joinHigh rowCost 3008 128 6784 (0,0) (236735966310, 151418636841) (237608651558, 156575477555) throughHigh3136 high3008

set_option maxHeartbeats 0 in
private theorem high2880 : highAcc rowCost 2880 128 (237608651558, 156575477555) = (238510096392, 161866380876) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=360) (n:=16)
    (state:=(237608651558, 156575477555)) (result:=(238510096392, 161866380876)) (by decide) (by decide +kernel)

theorem throughHigh2880 : highAcc rowCost 2880 7040 (0,0) = (238510096392, 161866380876) :=
  @joinHigh rowCost 2880 128 6912 (0,0) (237608651558, 156575477555) (238510096392, 161866380876) throughHigh3008 high2880

set_option maxHeartbeats 0 in
private theorem high2752 : highAcc rowCost 2752 128 (238510096392, 161866380876) = (239356635783, 167297223430) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=344) (n:=16)
    (state:=(238510096392, 161866380876)) (result:=(239356635783, 167297223430)) (by decide) (by decide +kernel)

theorem throughHigh2752 : highAcc rowCost 2752 7168 (0,0) = (239356635783, 167297223430) :=
  @joinHigh rowCost 2752 128 7040 (0,0) (238510096392, 161866380876) (239356635783, 167297223430) throughHigh2880 high2752

set_option maxHeartbeats 0 in
private theorem high2624 : highAcc rowCost 2624 128 (239356635783, 167297223430) = (240182908162, 172874252865) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=328) (n:=16)
    (state:=(239356635783, 167297223430)) (result:=(240182908162, 172874252865)) (by decide) (by decide +kernel)

theorem throughHigh2624 : highAcc rowCost 2624 7296 (0,0) = (240182908162, 172874252865) :=
  @joinHigh rowCost 2624 128 7168 (0,0) (239356635783, 167297223430) (240182908162, 172874252865) throughHigh2752 high2624

set_option maxHeartbeats 0 in
private theorem high2496 : highAcc rowCost 2496 128 (240182908162, 172874252865) = (241003463185, 178603933387) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=312) (n:=16)
    (state:=(240182908162, 172874252865)) (result:=(241003463185, 178603933387)) (by decide) (by decide +kernel)

theorem throughHigh2496 : highAcc rowCost 2496 7424 (0,0) = (241003463185, 178603933387) :=
  @joinHigh rowCost 2496 128 7296 (0,0) (240182908162, 172874252865) (241003463185, 178603933387) throughHigh2624 high2496

set_option maxHeartbeats 0 in
private theorem high2368 : highAcc rowCost 2368 128 (241003463185, 178603933387) = (241883515428, 184493476111) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=296) (n:=16)
    (state:=(241003463185, 178603933387)) (result:=(241883515428, 184493476111)) (by decide) (by decide +kernel)

theorem throughHigh2368 : highAcc rowCost 2368 7552 (0,0) = (241883515428, 184493476111) :=
  @joinHigh rowCost 2368 128 7424 (0,0) (241003463185, 178603933387) (241883515428, 184493476111) throughHigh2496 high2368

set_option maxHeartbeats 0 in
private theorem high2240 : highAcc rowCost 2240 128 (241883515428, 184493476111) = (242914939997, 190554284296) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=280) (n:=16)
    (state:=(241883515428, 184493476111)) (result:=(242914939997, 190554284296)) (by decide) (by decide +kernel)

theorem throughHigh2240 : highAcc rowCost 2240 7680 (0,0) = (242914939997, 190554284296) :=
  @joinHigh rowCost 2240 128 7552 (0,0) (241883515428, 184493476111) (242914939997, 190554284296) throughHigh2368 high2240

set_option maxHeartbeats 0 in
private theorem high2112 : highAcc rowCost 2112 128 (242914939997, 190554284296) = (244085949383, 196798866836) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=264) (n:=16)
    (state:=(242914939997, 190554284296)) (result:=(244085949383, 196798866836)) (by decide) (by decide +kernel)

theorem throughHigh2112 : highAcc rowCost 2112 7808 (0,0) = (244085949383, 196798866836) :=
  @joinHigh rowCost 2112 128 7680 (0,0) (242914939997, 190554284296) (244085949383, 196798866836) throughHigh2240 high2112

set_option maxHeartbeats 0 in
private theorem high1984 : highAcc rowCost 1984 128 (244085949383, 196798866836) = (245386177837, 203240432704) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=248) (n:=16)
    (state:=(244085949383, 196798866836)) (result:=(245386177837, 203240432704)) (by decide) (by decide +kernel)

theorem throughHigh1984 : highAcc rowCost 1984 7936 (0,0) = (245386177837, 203240432704) :=
  @joinHigh rowCost 1984 128 7808 (0,0) (244085949383, 196798866836) (245386177837, 203240432704) throughHigh2112 high1984

set_option maxHeartbeats 0 in
private theorem high1856 : highAcc rowCost 1856 128 (245386177837, 203240432704) = (246806037753, 209892991025) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=232) (n:=16)
    (state:=(245386177837, 203240432704)) (result:=(246806037753, 209892991025)) (by decide) (by decide +kernel)

theorem throughHigh1856 : highAcc rowCost 1856 8064 (0,0) = (246806037753, 209892991025) :=
  @joinHigh rowCost 1856 128 7936 (0,0) (245386177837, 203240432704) (246806037753, 209892991025) throughHigh1984 high1856

set_option maxHeartbeats 0 in
private theorem high1728 : highAcc rowCost 1728 128 (246806037753, 209892991025) = (248336811339, 216771466386) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=216) (n:=16)
    (state:=(246806037753, 209892991025)) (result:=(248336811339, 216771466386)) (by decide) (by decide +kernel)

theorem throughHigh1728 : highAcc rowCost 1728 8192 (0,0) = (248336811339, 216771466386) :=
  @joinHigh rowCost 1728 128 8064 (0,0) (246806037753, 209892991025) (248336811339, 216771466386) throughHigh1856 high1728

set_option maxHeartbeats 0 in
private theorem high1600 : highAcc rowCost 1600 128 (248336811339, 216771466386) = (249970511109, 223891823792) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=200) (n:=16)
    (state:=(248336811339, 216771466386)) (result:=(249970511109, 223891823792)) (by decide) (by decide +kernel)

theorem throughHigh1600 : highAcc rowCost 1600 8320 (0,0) = (249970511109, 223891823792) :=
  @joinHigh rowCost 1600 128 8192 (0,0) (248336811339, 216771466386) (249970511109, 223891823792) throughHigh1728 high1600

set_option maxHeartbeats 0 in
private theorem high1472 : highAcc rowCost 1472 128 (249970511109, 223891823792) = (251699785222, 231271211795) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=184) (n:=16)
    (state:=(249970511109, 223891823792)) (result:=(251699785222, 231271211795)) (by decide) (by decide +kernel)

theorem throughHigh1472 : highAcc rowCost 1472 8448 (0,0) = (251699785222, 231271211795) :=
  @joinHigh rowCost 1472 128 8320 (0,0) (249970511109, 223891823792) (251699785222, 231271211795) throughHigh1600 high1472

set_option maxHeartbeats 0 in
private theorem high1344 : highAcc rowCost 1344 128 (251699785222, 231271211795) = (253517883024, 238928125580) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=168) (n:=16)
    (state:=(251699785222, 231271211795)) (result:=(253517883024, 238928125580)) (by decide) (by decide +kernel)

theorem throughHigh1344 : highAcc rowCost 1344 8576 (0,0) = (253517883024, 238928125580) :=
  @joinHigh rowCost 1344 128 8448 (0,0) (251699785222, 231271211795) (253517883024, 238928125580) throughHigh1472 high1344

set_option maxHeartbeats 0 in
private theorem high1216 : highAcc rowCost 1216 128 (253517883024, 238928125580) = (255418442590, 246882589800) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=152) (n:=16)
    (state:=(253517883024, 238928125580)) (result:=(255418442590, 246882589800)) (by decide) (by decide +kernel)

theorem throughHigh1216 : highAcc rowCost 1216 8704 (0,0) = (255418442590, 246882589800) :=
  @joinHigh rowCost 1216 128 8576 (0,0) (253517883024, 238928125580) (255418442590, 246882589800) throughHigh1344 high1216

set_option maxHeartbeats 0 in
private theorem high1088 : highAcc rowCost 1088 128 (255418442590, 246882589800) = (257395575926, 255156370191) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=136) (n:=16)
    (state:=(255418442590, 246882589800)) (result:=(257395575926, 255156370191)) (by decide) (by decide +kernel)

theorem throughHigh1088 : highAcc rowCost 1088 8832 (0,0) = (257395575926, 255156370191) :=
  @joinHigh rowCost 1088 128 8704 (0,0) (255418442590, 246882589800) (257395575926, 255156370191) throughHigh1216 high1088

set_option maxHeartbeats 0 in
private theorem high960 : highAcc rowCost 960 128 (257395575926, 255156370191) = (259443849342, 263773221611) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=120) (n:=16)
    (state:=(257395575926, 255156370191)) (result:=(259443849342, 263773221611)) (by decide) (by decide +kernel)

theorem throughHigh960 : highAcc rowCost 960 8960 (0,0) = (259443849342, 263773221611) :=
  @joinHigh rowCost 960 128 8832 (0,0) (257395575926, 255156370191) (259443849342, 263773221611) throughHigh1088 high960

set_option maxHeartbeats 0 in
private theorem high832 : highAcc rowCost 832 128 (259443849342, 263773221611) = (261558258422, 272759177857) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=104) (n:=16)
    (state:=(259443849342, 263773221611)) (result:=(261558258422, 272759177857)) (by decide) (by decide +kernel)

theorem throughHigh832 : highAcc rowCost 832 9088 (0,0) = (261558258422, 272759177857) :=
  @joinHigh rowCost 832 128 8960 (0,0) (259443849342, 263773221611) (261558258422, 272759177857) throughHigh960 high832

set_option maxHeartbeats 0 in
private theorem high704 : highAcc rowCost 704 128 (261558258422, 272759177857) = (263734218474, 282142892501) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=88) (n:=16)
    (state:=(261558258422, 272759177857)) (result:=(263734218474, 282142892501)) (by decide) (by decide +kernel)

theorem throughHigh704 : highAcc rowCost 704 9216 (0,0) = (263734218474, 282142892501) :=
  @joinHigh rowCost 704 128 9088 (0,0) (261558258422, 272759177857) (263734218474, 282142892501) throughHigh832 high704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow48
