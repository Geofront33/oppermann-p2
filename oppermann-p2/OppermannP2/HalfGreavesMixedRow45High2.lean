import OppermannP2.HalfGreavesMixedRow45High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow45

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (235595938908, 132337013682) = (236603111986, 137107632265) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=432) (n:=16)
    (state:=(235595938908, 132337013682)) (result:=(236603111986, 137107632265)) (by decide) (by decide +kernel)

theorem throughHigh3456 : highAcc rowCost 3456 6272 (0,0) = (236603111986, 137107632265) :=
  @joinHigh rowCost 3456 128 6144 (0,0) (235595938908, 132337013682) (236603111986, 137107632265) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (236603111986, 137107632265) = (237575871457, 141996947093) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=416) (n:=16)
    (state:=(236603111986, 137107632265)) (result:=(237575871457, 141996947093)) (by decide) (by decide +kernel)

theorem throughHigh3328 : highAcc rowCost 3328 6400 (0,0) = (237575871457, 141996947093) :=
  @joinHigh rowCost 3328 128 6272 (0,0) (236603111986, 137107632265) (237575871457, 141996947093) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (237575871457, 141996947093) = (238525301072, 147009502970) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=400) (n:=16)
    (state:=(237575871457, 141996947093)) (result:=(238525301072, 147009502970)) (by decide) (by decide +kernel)

theorem throughHigh3200 : highAcc rowCost 3200 6528 (0,0) = (238525301072, 147009502970) :=
  @joinHigh rowCost 3200 128 6400 (0,0) (237575871457, 141996947093) (238525301072, 147009502970) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (238525301072, 147009502970) = (239463885844, 152150047482) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=384) (n:=16)
    (state:=(238525301072, 147009502970)) (result:=(239463885844, 152150047482)) (by decide) (by decide +kernel)

theorem throughHigh3072 : highAcc rowCost 3072 6656 (0,0) = (239463885844, 152150047482) :=
  @joinHigh rowCost 3072 128 6528 (0,0) (238525301072, 147009502970) (239463885844, 152150047482) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (239463885844, 152150047482) = (240359475998, 157423707382) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=368) (n:=16)
    (state:=(239463885844, 152150047482)) (result:=(240359475998, 157423707382)) (by decide) (by decide +kernel)

theorem throughHigh2944 : highAcc rowCost 2944 6784 (0,0) = (240359475998, 157423707382) :=
  @joinHigh rowCost 2944 128 6656 (0,0) (239463885844, 152150047482) (240359475998, 157423707382) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (240359475998, 157423707382) = (241245518674, 162835997357) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=352) (n:=16)
    (state:=(240359475998, 157423707382)) (result:=(241245518674, 162835997357)) (by decide) (by decide +kernel)

theorem throughHigh2816 : highAcc rowCost 2816 6912 (0,0) = (241245518674, 162835997357) :=
  @joinHigh rowCost 2816 128 6784 (0,0) (240359475998, 157423707382) (241245518674, 162835997357) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (241245518674, 162835997357) = (242160761133, 168393155426) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=336) (n:=16)
    (state:=(241245518674, 162835997357)) (result:=(242160761133, 168393155426)) (by decide) (by decide +kernel)

theorem throughHigh2688 : highAcc rowCost 2688 7040 (0,0) = (242160761133, 168393155426) :=
  @joinHigh rowCost 2688 128 6912 (0,0) (241245518674, 162835997357) (242160761133, 168393155426) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (242160761133, 168393155426) = (243020257759, 174101770661) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=320) (n:=16)
    (state:=(242160761133, 168393155426)) (result:=(243020257759, 174101770661)) (by decide) (by decide +kernel)

theorem throughHigh2560 : highAcc rowCost 2560 7168 (0,0) = (243020257759, 174101770661) :=
  @joinHigh rowCost 2560 128 7040 (0,0) (242160761133, 168393155426) (243020257759, 174101770661) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (243020257759, 174101770661) = (243859177165, 179968867692) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=304) (n:=16)
    (state:=(243020257759, 174101770661)) (result:=(243859177165, 179968867692)) (by decide) (by decide +kernel)

theorem throughHigh2432 : highAcc rowCost 2432 7296 (0,0) = (243859177165, 179968867692) :=
  @joinHigh rowCost 2432 128 7168 (0,0) (243020257759, 174101770661) (243859177165, 179968867692) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (243859177165, 179968867692) = (244820255056, 186002703493) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=288) (n:=16)
    (state:=(243859177165, 179968867692)) (result:=(244820255056, 186002703493)) (by decide) (by decide +kernel)

theorem throughHigh2304 : highAcc rowCost 2304 7424 (0,0) = (244820255056, 186002703493) :=
  @joinHigh rowCost 2304 128 7296 (0,0) (243859177165, 179968867692) (244820255056, 186002703493) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (244820255056, 186002703493) = (245937634387, 192215745580) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=272) (n:=16)
    (state:=(244820255056, 186002703493)) (result:=(245937634387, 192215745580)) (by decide) (by decide +kernel)

theorem throughHigh2176 : highAcc rowCost 2176 7552 (0,0) = (245937634387, 192215745580) :=
  @joinHigh rowCost 2176 128 7424 (0,0) (244820255056, 186002703493) (245937634387, 192215745580) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (245937634387, 192215745580) = (247198934985, 198621198816) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=256) (n:=16)
    (state:=(245937634387, 192215745580)) (result:=(247198934985, 198621198816)) (by decide) (by decide +kernel)

theorem throughHigh2048 : highAcc rowCost 2048 7680 (0,0) = (247198934985, 198621198816) :=
  @joinHigh rowCost 2048 128 7552 (0,0) (245937634387, 192215745580) (247198934985, 198621198816) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (247198934985, 198621198816) = (248593436468, 205233019633) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=240) (n:=16)
    (state:=(247198934985, 198621198816)) (result:=(248593436468, 205233019633)) (by decide) (by decide +kernel)

theorem throughHigh1920 : highAcc rowCost 1920 7808 (0,0) = (248593436468, 205233019633) :=
  @joinHigh rowCost 1920 128 7680 (0,0) (247198934985, 198621198816) (248593436468, 205233019633) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (248593436468, 205233019633) = (250111082781, 212066025525) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=224) (n:=16)
    (state:=(248593436468, 205233019633)) (result:=(250111082781, 212066025525)) (by decide) (by decide +kernel)

theorem throughHigh1792 : highAcc rowCost 1792 7936 (0,0) = (250111082781, 212066025525) :=
  @joinHigh rowCost 1792 128 7808 (0,0) (248593436468, 205233019633) (250111082781, 212066025525) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (250111082781, 212066025525) = (251742846901, 219136020175) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=208) (n:=16)
    (state:=(250111082781, 212066025525)) (result:=(251742846901, 219136020175)) (by decide) (by decide +kernel)

theorem throughHigh1664 : highAcc rowCost 1664 8064 (0,0) = (251742846901, 219136020175) :=
  @joinHigh rowCost 1664 128 7936 (0,0) (250111082781, 212066025525) (251742846901, 219136020175) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (251742846901, 219136020175) = (253480366219, 226459929002) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=192) (n:=16)
    (state:=(251742846901, 219136020175)) (result:=(253480366219, 226459929002)) (by decide) (by decide +kernel)

theorem throughHigh1536 : highAcc rowCost 1536 8192 (0,0) = (253480366219, 226459929002) :=
  @joinHigh rowCost 1536 128 8064 (0,0) (251742846901, 219136020175) (253480366219, 226459929002) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (253480366219, 226459929002) = (255316039270, 234055956213) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=176) (n:=16)
    (state:=(253480366219, 226459929002)) (result:=(255316039270, 234055956213)) (by decide) (by decide +kernel)

theorem throughHigh1408 : highAcc rowCost 1408 8320 (0,0) = (255316039270, 234055956213) :=
  @joinHigh rowCost 1408 128 8192 (0,0) (253480366219, 226459929002) (255316039270, 234055956213) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (255316039270, 234055956213) = (257242844059, 241943761790) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=160) (n:=16)
    (state:=(255316039270, 234055956213)) (result:=(257242844059, 241943761790)) (by decide) (by decide +kernel)

theorem throughHigh1280 : highAcc rowCost 1280 8448 (0,0) = (257242844059, 241943761790) :=
  @joinHigh rowCost 1280 128 8320 (0,0) (255316039270, 234055956213) (257242844059, 241943761790) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (257242844059, 241943761790) = (259254210826, 250144663951) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=144) (n:=16)
    (state:=(257242844059, 241943761790)) (result:=(259254210826, 250144663951)) (by decide) (by decide +kernel)

theorem throughHigh1152 : highAcc rowCost 1152 8576 (0,0) = (259254210826, 250144663951) :=
  @joinHigh rowCost 1152 128 8448 (0,0) (257242844059, 241943761790) (259254210826, 250144663951) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (259254210826, 250144663951) = (261344036113, 258681870187) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=128) (n:=16)
    (state:=(259254210826, 250144663951)) (result:=(261344036113, 258681870187)) (by decide) (by decide +kernel)

theorem throughHigh1024 : highAcc rowCost 1024 8704 (0,0) = (261344036113, 258681870187) :=
  @joinHigh rowCost 1024 128 8576 (0,0) (259254210826, 250144663951) (261344036113, 258681870187) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (261344036113, 258681870187) = (263506649767, 267580750103) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=112) (n:=16)
    (state:=(261344036113, 258681870187)) (result:=(263506649767, 267580750103)) (by decide) (by decide +kernel)

theorem throughHigh896 : highAcc rowCost 896 8832 (0,0) = (263506649767, 267580750103) :=
  @joinHigh rowCost 896 128 8704 (0,0) (261344036113, 258681870187) (263506649767, 267580750103) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (263506649767, 267580750103) = (265736882968, 276869155359) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=96) (n:=16)
    (state:=(263506649767, 267580750103)) (result:=(265736882968, 276869155359)) (by decide) (by decide +kernel)

theorem throughHigh768 : highAcc rowCost 768 8960 (0,0) = (265736882968, 276869155359) :=
  @joinHigh rowCost 768 128 8832 (0,0) (263506649767, 267580750103) (265736882968, 276869155359) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (265736882968, 276869155359) = (268029951491, 286577796508) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=80) (n:=16)
    (state:=(265736882968, 276869155359)) (result:=(268029951491, 286577796508)) (by decide) (by decide +kernel)

theorem throughHigh640 : highAcc rowCost 640 9088 (0,0) = (268029951491, 286577796508) :=
  @joinHigh rowCost 640 128 8960 (0,0) (265736882968, 276869155359) (268029951491, 286577796508) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (268029951491, 286577796508) = (270381489079, 296740690764) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=64) (n:=16)
    (state:=(268029951491, 286577796508)) (result:=(270381489079, 296740690764)) (by decide) (by decide +kernel)

theorem throughHigh512 : highAcc rowCost 512 9216 (0,0) = (270381489079, 296740690764) :=
  @joinHigh rowCost 512 128 9088 (0,0) (268029951491, 286577796508) (270381489079, 296740690764) throughHigh640 high512

end OppermannP2.HalfGreaves.MixedFamily.MixedRow45
