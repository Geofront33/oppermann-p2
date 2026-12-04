import OppermannP2.HalfGreavesMixedRow44High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow44

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3392 : highAcc rowCost 3392 128 (236804123210, 134023888526) = (237816461279, 138867908872) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=424) (n:=16)
    (state:=(236804123210, 134023888526)) (result:=(237816461279, 138867908872)) (by decide) (by decide +kernel)

theorem throughHigh3392 : highAcc rowCost 3392 6272 (0,0) = (237816461279, 138867908872) :=
  @joinHigh rowCost 3392 128 6144 (0,0) (236804123210, 134023888526) (237816461279, 138867908872) throughHigh3520 high3392

set_option maxHeartbeats 0 in
private theorem high3264 : highAcc rowCost 3264 128 (237816461279, 138867908872) = (238794209259, 143833496877) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=408) (n:=16)
    (state:=(237816461279, 138867908872)) (result:=(238794209259, 143833496877)) (by decide) (by decide +kernel)

theorem throughHigh3264 : highAcc rowCost 3264 6400 (0,0) = (238794209259, 143833496877) :=
  @joinHigh rowCost 3264 128 6272 (0,0) (237816461279, 138867908872) (238794209259, 143833496877) throughHigh3392 high3264

set_option maxHeartbeats 0 in
private theorem high3136 : highAcc rowCost 3136 128 (238794209259, 143833496877) = (239748507744, 148925365558) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=392) (n:=16)
    (state:=(238794209259, 143833496877)) (result:=(239748507744, 148925365558)) (by decide) (by decide +kernel)

theorem throughHigh3136 : highAcc rowCost 3136 6528 (0,0) = (239748507744, 148925365558) :=
  @joinHigh rowCost 3136 128 6400 (0,0) (238794209259, 143833496877) (239748507744, 148925365558) throughHigh3264 high3136

set_option maxHeartbeats 0 in
private theorem high3008 : highAcc rowCost 3008 128 (239748507744, 148925365558) = (240691905771, 154148443432) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=376) (n:=16)
    (state:=(239748507744, 148925365558)) (result:=(240691905771, 154148443432)) (by decide) (by decide +kernel)

theorem throughHigh3008 : highAcc rowCost 3008 6656 (0,0) = (240691905771, 154148443432) :=
  @joinHigh rowCost 3008 128 6528 (0,0) (239748507744, 148925365558) (240691905771, 154148443432) throughHigh3136 high3008

set_option maxHeartbeats 0 in
private theorem high2880 : highAcc rowCost 2880 128 (240691905771, 154148443432) = (241592088696, 159508054809) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=360) (n:=16)
    (state:=(240691905771, 154148443432)) (result:=(241592088696, 159508054809)) (by decide) (by decide +kernel)

theorem throughHigh2880 : highAcc rowCost 2880 6784 (0,0) = (241592088696, 159508054809) :=
  @joinHigh rowCost 2880 128 6656 (0,0) (240691905771, 154148443432) (241592088696, 159508054809) throughHigh3008 high2880

set_option maxHeartbeats 0 in
private theorem high2752 : highAcc rowCost 2752 128 (241592088696, 159508054809) = (242482675180, 165009930028) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=344) (n:=16)
    (state:=(241592088696, 159508054809)) (result:=(242482675180, 165009930028)) (by decide) (by decide +kernel)

theorem throughHigh2752 : highAcc rowCost 2752 6912 (0,0) = (242482675180, 165009930028) :=
  @joinHigh rowCost 2752 128 6784 (0,0) (241592088696, 159508054809) (242482675180, 165009930028) throughHigh2880 high2752

set_option maxHeartbeats 0 in
private theorem high2624 : highAcc rowCost 2624 128 (242482675180, 165009930028) = (243402611190, 170660548047) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=328) (n:=16)
    (state:=(242482675180, 165009930028)) (result:=(243402611190, 170660548047)) (by decide) (by decide +kernel)

theorem throughHigh2624 : highAcc rowCost 2624 7040 (0,0) = (243402611190, 170660548047) :=
  @joinHigh rowCost 2624 128 6912 (0,0) (242482675180, 165009930028) (243402611190, 170660548047) throughHigh2752 high2624

set_option maxHeartbeats 0 in
private theorem high2496 : highAcc rowCost 2496 128 (243402611190, 170660548047) = (244266515491, 176466759708) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=312) (n:=16)
    (state:=(243402611190, 170660548047)) (result:=(244266515491, 176466759708)) (by decide) (by decide +kernel)

theorem throughHigh2496 : highAcc rowCost 2496 7168 (0,0) = (244266515491, 176466759708) :=
  @joinHigh rowCost 2496 128 7040 (0,0) (243402611190, 170660548047) (244266515491, 176466759708) throughHigh2624 high2496

set_option maxHeartbeats 0 in
private theorem high2368 : highAcc rowCost 2368 128 (244266515491, 176466759708) = (245109737047, 182435875737) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=296) (n:=16)
    (state:=(244266515491, 176466759708)) (result:=(245109737047, 182435875737)) (by decide) (by decide +kernel)

theorem throughHigh2368 : highAcc rowCost 2368 7296 (0,0) = (245109737047, 182435875737) :=
  @joinHigh rowCost 2368 128 7168 (0,0) (244266515491, 176466759708) (245109737047, 182435875737) throughHigh2496 high2368

set_option maxHeartbeats 0 in
private theorem high2240 : highAcc rowCost 2240 128 (245109737047, 182435875737) = (246075743543, 188576479899) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=280) (n:=16)
    (state:=(245109737047, 182435875737)) (result:=(246075743543, 188576479899)) (by decide) (by decide +kernel)

theorem throughHigh2240 : highAcc rowCost 2240 7424 (0,0) = (246075743543, 188576479899) :=
  @joinHigh rowCost 2240 128 7296 (0,0) (245109737047, 182435875737) (246075743543, 188576479899) throughHigh2368 high2240

set_option maxHeartbeats 0 in
private theorem high2112 : highAcc rowCost 2112 128 (246075743543, 188576479899) = (247198853025, 194901464139) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=264) (n:=16)
    (state:=(246075743543, 188576479899)) (result:=(247198853025, 194901464139)) (by decide) (by decide +kernel)

theorem throughHigh2112 : highAcc rowCost 2112 7552 (0,0) = (247198853025, 194901464139) :=
  @joinHigh rowCost 2112 128 7424 (0,0) (246075743543, 188576479899) (247198853025, 194901464139) throughHigh2240 high2112

set_option maxHeartbeats 0 in
private theorem high1984 : highAcc rowCost 1984 128 (247198853025, 194901464139) = (248466621831, 201424499738) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=248) (n:=16)
    (state:=(247198853025, 194901464139)) (result:=(248466621831, 201424499738)) (by decide) (by decide +kernel)

theorem throughHigh1984 : highAcc rowCost 1984 7680 (0,0) = (248466621831, 201424499738) :=
  @joinHigh rowCost 1984 128 7552 (0,0) (247198853025, 194901464139) (248466621831, 201424499738) throughHigh2112 high1984

set_option maxHeartbeats 0 in
private theorem high1856 : highAcc rowCost 1856 128 (248466621831, 201424499738) = (249868274604, 208160055947) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=232) (n:=16)
    (state:=(248466621831, 201424499738)) (result:=(249868274604, 208160055947)) (by decide) (by decide +kernel)

theorem throughHigh1856 : highAcc rowCost 1856 7808 (0,0) = (249868274604, 208160055947) :=
  @joinHigh rowCost 1856 128 7680 (0,0) (248466621831, 201424499738) (249868274604, 208160055947) throughHigh1984 high1856

set_option maxHeartbeats 0 in
private theorem high1728 : highAcc rowCost 1728 128 (249868274604, 208160055947) = (251393703718, 215123516331) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=216) (n:=16)
    (state:=(249868274604, 208160055947)) (result:=(251393703718, 215123516331)) (by decide) (by decide +kernel)

theorem throughHigh1728 : highAcc rowCost 1728 7936 (0,0) = (251393703718, 215123516331) :=
  @joinHigh rowCost 1728 128 7808 (0,0) (249868274604, 208160055947) (251393703718, 215123516331) throughHigh1856 high1728

set_option maxHeartbeats 0 in
private theorem high1600 : highAcc rowCost 1600 128 (251393703718, 215123516331) = (253033835859, 222331311876) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=200) (n:=16)
    (state:=(251393703718, 215123516331)) (result:=(253033835859, 222331311876)) (by decide) (by decide +kernel)

theorem throughHigh1600 : highAcc rowCost 1600 8064 (0,0) = (253033835859, 222331311876) :=
  @joinHigh rowCost 1600 128 7936 (0,0) (251393703718, 215123516331) (253033835859, 222331311876) throughHigh1728 high1600

set_option maxHeartbeats 0 in
private theorem high1472 : highAcc rowCost 1472 128 (253033835859, 222331311876) = (254780265533, 229801065862) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=184) (n:=16)
    (state:=(253033835859, 222331311876)) (result:=(254780265533, 229801065862)) (by decide) (by decide +kernel)

theorem throughHigh1472 : highAcc rowCost 1472 8192 (0,0) = (254780265533, 229801065862) :=
  @joinHigh rowCost 1472 128 8064 (0,0) (253033835859, 222331311876) (254780265533, 229801065862) throughHigh1600 high1472

set_option maxHeartbeats 0 in
private theorem high1344 : highAcc rowCost 1344 128 (254780265533, 229801065862) = (256625352292, 237551761993) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=168) (n:=16)
    (state:=(254780265533, 229801065862)) (result:=(256625352292, 237551761993)) (by decide) (by decide +kernel)

theorem throughHigh1344 : highAcc rowCost 1344 8320 (0,0) = (256625352292, 237551761993) :=
  @joinHigh rowCost 1344 128 8192 (0,0) (254780265533, 229801065862) (256625352292, 237551761993) throughHigh1472 high1344

set_option maxHeartbeats 0 in
private theorem high1216 : highAcc rowCost 1216 128 (256625352292, 237551761993) = (258562038131, 245603934445) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=152) (n:=16)
    (state:=(256625352292, 237551761993)) (result:=(258562038131, 245603934445)) (by decide) (by decide +kernel)

theorem throughHigh1216 : highAcc rowCost 1216 8448 (0,0) = (258562038131, 245603934445) :=
  @joinHigh rowCost 1216 128 8320 (0,0) (256625352292, 237551761993) (258562038131, 245603934445) throughHigh1344 high1216

set_option maxHeartbeats 0 in
private theorem high1088 : highAcc rowCost 1088 128 (258562038131, 245603934445) = (260583719599, 253979885897) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=136) (n:=16)
    (state:=(258562038131, 245603934445)) (result:=(260583719599, 253979885897)) (by decide) (by decide +kernel)

theorem throughHigh1088 : highAcc rowCost 1088 8576 (0,0) = (260583719599, 253979885897) :=
  @joinHigh rowCost 1088 128 8448 (0,0) (258562038131, 245603934445) (260583719599, 253979885897) throughHigh1216 high1088

set_option maxHeartbeats 0 in
private theorem high960 : highAcc rowCost 960 128 (260583719599, 253979885897) = (262684261939, 262703937251) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=120) (n:=16)
    (state:=(260583719599, 253979885897)) (result:=(262684261939, 262703937251)) (by decide) (by decide +kernel)

theorem throughHigh960 : highAcc rowCost 960 8704 (0,0) = (262684261939, 262703937251) :=
  @joinHigh rowCost 960 128 8576 (0,0) (260583719599, 253979885897) (262684261939, 262703937251) throughHigh1088 high960

set_option maxHeartbeats 0 in
private theorem high832 : highAcc rowCost 832 128 (262684261939, 262703937251) = (264857965920, 271802723003) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=104) (n:=16)
    (state:=(262684261939, 262703937251)) (result:=(264857965920, 271802723003)) (by decide) (by decide +kernel)

theorem throughHigh832 : highAcc rowCost 832 8832 (0,0) = (264857965920, 271802723003) :=
  @joinHigh rowCost 832 128 8704 (0,0) (262684261939, 262703937251) (264857965920, 271802723003) throughHigh960 high832

set_option maxHeartbeats 0 in
private theorem high704 : highAcc rowCost 704 128 (264857965920, 271802723003) = (267099636214, 281305538693) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=88) (n:=16)
    (state:=(264857965920, 271802723003)) (result:=(267099636214, 281305538693)) (by decide) (by decide +kernel)

theorem throughHigh704 : highAcc rowCost 704 8960 (0,0) = (267099636214, 281305538693) :=
  @joinHigh rowCost 704 128 8832 (0,0) (264857965920, 271802723003) (267099636214, 281305538693) throughHigh832 high704

set_option maxHeartbeats 0 in
private theorem high576 : highAcc rowCost 576 128 (267099636214, 281305538693) = (269404464062, 291244751333) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=72) (n:=16)
    (state:=(267099636214, 281305538693)) (result:=(269404464062, 291244751333)) (by decide) (by decide +kernel)

theorem throughHigh576 : highAcc rowCost 576 9088 (0,0) = (269404464062, 291244751333) :=
  @joinHigh rowCost 576 128 8960 (0,0) (267099636214, 281305538693) (269404464062, 291244751333) throughHigh704 high576

set_option maxHeartbeats 0 in
private theorem high448 : highAcc rowCost 448 128 (269404464062, 291244751333) = (271768060818, 301656288595) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=56) (n:=16)
    (state:=(269404464062, 291244751333)) (result:=(271768060818, 301656288595)) (by decide) (by decide +kernel)

theorem throughHigh448 : highAcc rowCost 448 9216 (0,0) = (271768060818, 301656288595) :=
  @joinHigh rowCost 448 128 9088 (0,0) (269404464062, 291244751333) (271768060818, 301656288595) throughHigh576 high448

end OppermannP2.HalfGreaves.MixedFamily.MixedRow44
