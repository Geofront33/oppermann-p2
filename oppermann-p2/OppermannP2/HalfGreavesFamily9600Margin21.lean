import OppermannP2.HalfGreavesFamily9600Transfer
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open Reduced (Y Z lowPart joinLow highAcc joinHigh markWord)
open FullExact (PacketMargin packetCount)

namespace R21

abbrev index : Fin 16 := ⟨0, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19718764699 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19718764699 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18361614806 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38080379505 :=
  @joinLow rowCost 1536 0 64 64 19718764699 18361614806 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17024020935 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55104400440 :=
  @joinLow rowCost 1536 0 128 64 38080379505 17024020935 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16061773495 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 71166173935 :=
  @joinLow rowCost 1536 0 192 64 55104400440 16061773495 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14767242817 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 85933416752 :=
  @joinLow rowCost 1536 0 256 64 71166173935 14767242817 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13683115257 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 99616532009 :=
  @joinLow rowCost 1536 0 320 64 85933416752 13683115257 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 12959231761 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 112575763770 :=
  @joinLow rowCost 1536 0 384 64 99616532009 12959231761 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12149851046 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 124725614816 :=
  @joinLow rowCost 1536 0 448 64 112575763770 12149851046 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11493041300 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 136218656116 :=
  @joinLow rowCost 1536 0 512 64 124725614816 11493041300 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10832810183 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 147051466299 :=
  @joinLow rowCost 1536 0 576 64 136218656116 10832810183 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10259605604 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 157311071903 :=
  @joinLow rowCost 1536 0 640 64 147051466299 10259605604 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9760563207 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 167071635110 :=
  @joinLow rowCost 1536 0 704 64 157311071903 9760563207 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9325905813 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 176397540923 :=
  @joinLow rowCost 1536 0 768 64 167071635110 9325905813 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8915451067 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 185312991990 :=
  @joinLow rowCost 1536 0 832 64 176397540923 8915451067 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8538738539 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 193851730529 :=
  @joinLow rowCost 1536 0 896 64 185312991990 8538738539 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8221373360 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 202073103889 :=
  @joinLow rowCost 1536 0 960 64 193851730529 8221373360 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7946305286 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 210019409175 :=
  @joinLow rowCost 1536 0 1024 64 202073103889 7946305286 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7687607581 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 217707016756 :=
  @joinLow rowCost 1536 0 1088 64 210019409175 7687607581 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7468852647 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 225175869403 :=
  @joinLow rowCost 1536 0 1152 64 217707016756 7468852647 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 7281704804 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 232457574207 :=
  @joinLow rowCost 1536 0 1216 64 225175869403 7281704804 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (0, 0) = (120500135250, 1222344403) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 128 (0,0) = (120500135250, 1222344403) :=
  high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (120500135250, 1222344403) = (127907133049, 2958476822) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 256 (0,0) = (127907133049, 2958476822) :=
  @joinHigh rowCost 6528 128 128 (0,0) (120500135250, 1222344403) (127907133049, 2958476822) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (127907133049, 2958476822) = (140495123265, 4843967033) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 384 (0,0) = (140495123265, 4843967033) :=
  @joinHigh rowCost 6400 128 256 (0,0) (127907133049, 2958476822) (140495123265, 4843967033) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (140495123265, 4843967033) = (164112948051, 6998990455) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 512 (0,0) = (164112948051, 6998990455) :=
  @joinHigh rowCost 6272 128 384 (0,0) (140495123265, 4843967033) (164112948051, 6998990455) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (164112948051, 6998990455) = (176067506775, 9482099770) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 640 (0,0) = (176067506775, 9482099770) :=
  @joinHigh rowCost 6144 128 512 (0,0) (164112948051, 6998990455) (176067506775, 9482099770) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (176067506775, 9482099770) = (190099972335, 12138948871) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 768 (0,0) = (190099972335, 12138948871) :=
  @joinHigh rowCost 6016 128 640 (0,0) (176067506775, 9482099770) (190099972335, 12138948871) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (190099972335, 12138948871) = (196914012839, 14957603872) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 896 (0,0) = (196914012839, 14957603872) :=
  @joinHigh rowCost 5888 128 768 (0,0) (190099972335, 12138948871) (196914012839, 14957603872) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (196914012839, 14957603872) = (206300724778, 17969788776) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 1024 (0,0) = (206300724778, 17969788776) :=
  @joinHigh rowCost 5760 128 896 (0,0) (196914012839, 14957603872) (206300724778, 17969788776) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (206300724778, 17969788776) = (211688170330, 21116083675) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 1152 (0,0) = (211688170330, 21116083675) :=
  @joinHigh rowCost 5632 128 1024 (0,0) (206300724778, 17969788776) (211688170330, 21116083675) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (211688170330, 21116083675) = (216936999008, 24395013046) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 1280 (0,0) = (216936999008, 24395013046) :=
  @joinHigh rowCost 5504 128 1152 (0,0) (211688170330, 21116083675) (216936999008, 24395013046) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (216936999008, 24395013046) = (223966560821, 27824036016) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 1408 (0,0) = (223966560821, 27824036016) :=
  @joinHigh rowCost 5376 128 1280 (0,0) (216936999008, 24395013046) (223966560821, 27824036016) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (223966560821, 27824036016) = (230154032896, 31410936461) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 1536 (0,0) = (230154032896, 31410936461) :=
  @joinHigh rowCost 5248 128 1408 (0,0) (223966560821, 27824036016) (230154032896, 31410936461) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (230154032896, 31410936461) = (235585120744, 35148039454) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 1664 (0,0) = (235585120744, 35148039454) :=
  @joinHigh rowCost 5120 128 1536 (0,0) (230154032896, 31410936461) (235585120744, 35148039454) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (235585120744, 35148039454) = (240828360092, 39034138481) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 1792 (0,0) = (240828360092, 39034138481) :=
  @joinHigh rowCost 4992 128 1664 (0,0) (235585120744, 35148039454) (240828360092, 39034138481) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (240828360092, 39034138481) = (245258606774, 43060771327) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 1920 (0,0) = (245258606774, 43060771327) :=
  @joinHigh rowCost 4864 128 1792 (0,0) (240828360092, 39034138481) (245258606774, 43060771327) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (245258606774, 43060771327) = (249372456316, 47227788731) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 2048 (0,0) = (249372456316, 47227788731) :=
  @joinHigh rowCost 4736 128 1920 (0,0) (245258606774, 43060771327) (249372456316, 47227788731) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (249372456316, 47227788731) = (253057462943, 51530726849) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 2176 (0,0) = (253057462943, 51530726849) :=
  @joinHigh rowCost 4608 128 2048 (0,0) (249372456316, 47227788731) (253057462943, 51530726849) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (253057462943, 51530726849) = (256414855418, 55969190193) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 2304 (0,0) = (256414855418, 55969190193) :=
  @joinHigh rowCost 4480 128 2176 (0,0) (253057462943, 51530726849) (256414855418, 55969190193) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (256414855418, 55969190193) = (259504191701, 60542587472) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 2432 (0,0) = (259504191701, 60542587472) :=
  @joinHigh rowCost 4352 128 2304 (0,0) (256414855418, 55969190193) (259504191701, 60542587472) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (259504191701, 60542587472) = (262287406856, 65250585344) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 2560 (0,0) = (262287406856, 65250585344) :=
  @joinHigh rowCost 4224 128 2432 (0,0) (259504191701, 60542587472) (262287406856, 65250585344) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (262287406856, 65250585344) = (264859803560, 70093523046) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 2688 (0,0) = (264859803560, 70093523046) :=
  @joinHigh rowCost 4096 128 2560 (0,0) (262287406856, 65250585344) (264859803560, 70093523046) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (264859803560, 70093523046) = (267223591617, 75072654998) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 2816 (0,0) = (267223591617, 75072654998) :=
  @joinHigh rowCost 3968 128 2688 (0,0) (264859803560, 70093523046) (267223591617, 75072654998) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (267223591617, 75072654998) = (269467452485, 80190188557) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 2944 (0,0) = (269467452485, 80190188557) :=
  @joinHigh rowCost 3840 128 2816 (0,0) (267223591617, 75072654998) (269467452485, 80190188557) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (269467452485, 80190188557) = (271579469374, 85448866169) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 3072 (0,0) = (271579469374, 85448866169) :=
  @joinHigh rowCost 3712 128 2944 (0,0) (269467452485, 80190188557) (271579469374, 85448866169) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (271579469374, 85448866169) = (273598203846, 90852493756) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 3200 (0,0) = (273598203846, 90852493756) :=
  @joinHigh rowCost 3584 128 3072 (0,0) (271579469374, 85448866169) (273598203846, 90852493756) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (273598203846, 90852493756) = (275524684885, 96404877839) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 3328 (0,0) = (275524684885, 96404877839) :=
  @joinHigh rowCost 3456 128 3200 (0,0) (273598203846, 90852493756) (275524684885, 96404877839) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (275524684885, 96404877839) = (277365643801, 102110479076) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 3456 (0,0) = (277365643801, 102110479076) :=
  @joinHigh rowCost 3328 128 3328 (0,0) (275524684885, 96404877839) (277365643801, 102110479076) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (277365643801, 102110479076) = (279123833683, 107973764583) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 3584 (0,0) = (279123833683, 107973764583) :=
  @joinHigh rowCost 3200 128 3456 (0,0) (277365643801, 102110479076) (279123833683, 107973764583) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (279123833683, 107973764583) = (280800946399, 113999916538) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 3712 (0,0) = (280800946399, 113999916538) :=
  @joinHigh rowCost 3072 128 3584 (0,0) (279123833683, 107973764583) (280800946399, 113999916538) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (280800946399, 113999916538) = (282404521634, 120194359793) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 3840 (0,0) = (282404521634, 120194359793) :=
  @joinHigh rowCost 2944 128 3712 (0,0) (280800946399, 113999916538) (282404521634, 120194359793) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (282404521634, 120194359793) = (284003234686, 126563594587) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 3968 (0,0) = (284003234686, 126563594587) :=
  @joinHigh rowCost 2816 128 3840 (0,0) (282404521634, 120194359793) (284003234686, 126563594587) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (284003234686, 126563594587) = (285719670435, 133117734620) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 4096 (0,0) = (285719670435, 133117734620) :=
  @joinHigh rowCost 2688 128 3968 (0,0) (284003234686, 126563594587) (285719670435, 133117734620) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (285719670435, 133117734620) = (287405767460, 139866082042) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 4224 (0,0) = (287405767460, 139866082042) :=
  @joinHigh rowCost 2560 128 4096 (0,0) (285719670435, 133117734620) (287405767460, 139866082042) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (287405767460, 139866082042) = (289118733644, 146818618305) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 4352 (0,0) = (289118733644, 146818618305) :=
  @joinHigh rowCost 2432 128 4224 (0,0) (287405767460, 139866082042) (289118733644, 146818618305) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (289118733644, 146818618305) = (290844563654, 153985160558) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 4480 (0,0) = (290844563654, 153985160558) :=
  @joinHigh rowCost 2304 128 4352 (0,0) (289118733644, 146818618305) (290844563654, 153985160558) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (290844563654, 153985160558) = (292528040438, 161376095186) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 4608 (0,0) = (292528040438, 161376095186) :=
  @joinHigh rowCost 2176 128 4480 (0,0) (290844563654, 153985160558) (292528040438, 161376095186) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (292528040438, 161376095186) = (294180186027, 169002488322) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 4736 (0,0) = (294180186027, 169002488322) :=
  @joinHigh rowCost 2048 128 4608 (0,0) (292528040438, 161376095186) (294180186027, 169002488322) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (294180186027, 169002488322) = (295826771628, 176876240427) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 4864 (0,0) = (295826771628, 176876240427) :=
  @joinHigh rowCost 1920 128 4736 (0,0) (294180186027, 169002488322) (295826771628, 176876240427) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (295826771628, 176876240427) = (297427418648, 185009982266) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 4992 (0,0) = (297427418648, 185009982266) :=
  @joinHigh rowCost 1792 128 4864 (0,0) (295826771628, 176876240427) (297427418648, 185009982266) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (297427418648, 185009982266) = (298985599200, 193417378486) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 5120 (0,0) = (298985599200, 193417378486) :=
  @joinHigh rowCost 1664 128 4992 (0,0) (297427418648, 185009982266) (298985599200, 193417378486) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (298985599200, 193417378486) = (300531470481, 202113445144) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 5248 (0,0) = (300531470481, 202113445144) :=
  @joinHigh rowCost 1536 128 5120 (0,0) (298985599200, 193417378486) (300531470481, 202113445144) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (300531470481, 202113445144) = (302026490324, 211114266544) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 5376 (0,0) = (302026490324, 211114266544) :=
  @joinHigh rowCost 1408 128 5248 (0,0) (300531470481, 202113445144) (302026490324, 211114266544) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (302026490324, 211114266544) = (303483842346, 220437589541) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 5504 (0,0) = (303483842346, 220437589541) :=
  @joinHigh rowCost 1280 128 5376 (0,0) (302026490324, 211114266544) (303483842346, 220437589541) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (303483842346, 220437589541) = (304927590575, 230102807546) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 5632 (0,0) = (304927590575, 230102807546) :=
  @joinHigh rowCost 1152 128 5504 (0,0) (303483842346, 220437589541) (304927590575, 230102807546) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (304927590575, 230102807546) = (306313203894, 240131118479) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 5760 (0,0) = (306313203894, 240131118479) :=
  @joinHigh rowCost 1024 128 5632 (0,0) (304927590575, 230102807546) (306313203894, 240131118479) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (306313203894, 240131118479) = (307674028859, 250546183771) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 5888 (0,0) = (307674028859, 250546183771) :=
  @joinHigh rowCost 896 128 5760 (0,0) (306313203894, 240131118479) (307674028859, 250546183771) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (307674028859, 250546183771) = (309018635640, 261373940866) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 6016 (0,0) = (309018635640, 261373940866) :=
  @joinHigh rowCost 768 128 5888 (0,0) (307674028859, 250546183771) (309018635640, 261373940866) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (309018635640, 261373940866) = (310300070233, 272643051264) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 6144 (0,0) = (310300070233, 272643051264) :=
  @joinHigh rowCost 640 128 6016 (0,0) (309018635640, 261373940866) (310300070233, 272643051264) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (310300070233, 272643051264) = (311569381645, 284385923316) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 6272 (0,0) = (311569381645, 284385923316) :=
  @joinHigh rowCost 512 128 6144 (0,0) (310300070233, 272643051264) (311569381645, 284385923316) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (311569381645, 284385923316) = (312808429279, 296638337795) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 6400 (0,0) = (312808429279, 296638337795) :=
  @joinHigh rowCost 384 128 6272 (0,0) (311569381645, 284385923316) (312808429279, 296638337795) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (312808429279, 296638337795) = (314005137565, 309440660699) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 6528 (0,0) = (314005137565, 309440660699) :=
  @joinHigh rowCost 256 128 6400 (0,0) (312808429279, 296638337795) (314005137565, 309440660699) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (314005137565, 309440660699) = (315190263486, 322838612103) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 6656 (0,0) = (315190263486, 322838612103) :=
  @joinHigh rowCost 128 128 6528 (0,0) (314005137565, 309440660699) (315190263486, 322838612103) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (315190263486, 322838612103) = (316331378770, 336883720273) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 6784 (0,0) = (316331378770, 336883720273) :=
  @joinHigh rowCost 0 128 6656 (0,0) (315190263486, 322838612103) (316331378770, 336883720273) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592460343097 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 569377467682 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 146144785 := by decide +kernel

theorem net_word : ((592460343097*(Y row-256)/Y row:ℕ):ℤ) - 569377467682 -
    squareWords row.lo row.hi row.bits Grid.Q = 7137788147 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 252) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^75-1 ≤ n) (upper : n ≤ 2^76-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=75) (upper:=76)
    (by omega : 2^75 ≤ n+1) (by omega : n+1 ≤ 2^76)
  have fit : packetCount (profile4096.row index) ≤ 252 := by decide
  exact @row_from_prefix theta root index 252 checked fit positive n score

end R21

end OppermannP2.HalfGreaves.CachedProfile.Family9600
