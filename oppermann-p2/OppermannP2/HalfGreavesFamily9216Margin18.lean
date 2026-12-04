import OppermannP2.HalfGreavesFamily9216Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


open LegendreP2
open Reduced (Y Z lowPart joinLow highAcc joinHigh markWord)

namespace R18
def row := firstFamilyRow ⟨17,by decide⟩
noncomputable def rowCost := boundCost bounds ⟨17,by decide⟩

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1280 0 64 = 28269103946 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1280 0 64 = 28269103946 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1280 64 64 = 26779580146 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1280 0 128 = 55048684092 :=
  @joinLow rowCost 1280 0 64 64 28269103946 26779580146 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1280 128 64 = 24436621494 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1280 0 192 = 79485305586 :=
  @joinLow rowCost 1280 0 128 64 55048684092 24436621494 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1280 192 64 = 22059390196 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1280 0 256 = 101544695782 :=
  @joinLow rowCost 1280 0 192 64 79485305586 22059390196 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1280 256 64 = 20109458244 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1280 0 320 = 121654154026 :=
  @joinLow rowCost 1280 0 256 64 101544695782 20109458244 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1280 320 64 = 18730620905 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1280 0 384 = 140384774931 :=
  @joinLow rowCost 1280 0 320 64 121654154026 18730620905 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1280 384 64 = 17372350163 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1280 0 448 = 157757125094 :=
  @joinLow rowCost 1280 0 384 64 140384774931 17372350163 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1280 448 64 = 16398099230 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1280 0 512 = 174155224324 :=
  @joinLow rowCost 1280 0 448 64 157757125094 16398099230 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1280 512 64 = 15085553673 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1280 0 576 = 189240777997 :=
  @joinLow rowCost 1280 0 512 64 174155224324 15085553673 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1280 576 64 = 13988268666 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1280 0 640 = 203229046663 :=
  @joinLow rowCost 1280 0 576 64 189240777997 13988268666 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1280 640 64 = 13259721157 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1280 0 704 = 216488767820 :=
  @joinLow rowCost 1280 0 640 64 203229046663 13259721157 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1280 704 64 = 12444219134 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1280 0 768 = 228932986954 :=
  @joinLow rowCost 1280 0 704 64 216488767820 12444219134 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1280 768 64 = 11785228729 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1280 0 832 = 240718215683 :=
  @joinLow rowCost 1280 0 768 64 228932986954 11785228729 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1280 832 64 = 11122979168 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1280 0 896 = 251841194851 :=
  @joinLow rowCost 1280 0 832 64 240718215683 11122979168 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1280 896 64 = 10589711551 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1280 0 960 = 262430906402 :=
  @joinLow rowCost 1280 0 896 64 251841194851 10589711551 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1280 960 64 = 10233575108 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1280 0 1024 = 272664481510 :=
  @joinLow rowCost 1280 0 960 64 262430906402 10233575108 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1280 1024 64 = 9910777283 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1280 0 1088 = 282575258793 :=
  @joinLow rowCost 1280 0 1024 64 272664481510 9910777283 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1280 1088 64 = 9582140593 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1280 0 1152 = 292157399386 :=
  @joinLow rowCost 1280 0 1088 64 282575258793 9582140593 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1280 1152 64 = 9260081014 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1280 0 1216 = 301417480400 :=
  @joinLow rowCost 1280 0 1152 64 292157399386 9260081014 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1280 1216 64 = 8975106202 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1280 0 1280 = 310392586602 :=
  @joinLow rowCost 1280 0 1216 64 301417480400 8975106202 throughLow1216 low1216

set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1280 1280 64 = 8711363690 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1280 0 1344 = 319103950292 :=
  @joinLow rowCost 1280 0 1280 64 310392586602 8711363690 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1280 1344 64 = 8442318720 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1280 0 1408 = 327546269012 :=
  @joinLow rowCost 1280 0 1344 64 319103950292 8442318720 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1280 1408 64 = 8195395134 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1280 0 1472 = 335741664146 :=
  @joinLow rowCost 1280 0 1408 64 327546269012 8195395134 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1280 1472 64 = 7963981570 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1280 0 1536 = 343705645716 :=
  @joinLow rowCost 1280 0 1472 64 335741664146 7963981570 throughLow1472 low1472


set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (0, 0) = (125520974219, 1326763559) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 128 (0,0) = (125520974219, 1326763559) :=
  high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (125520974219, 1326763559) = (133236596926, 3212198838) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 256 (0,0) = (133236596926, 3212198838) :=
  @joinHigh rowCost 6144 128 128 (0,0) (125520974219, 1326763559) (133236596926, 3212198838) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (133236596926, 3212198838) = (146349086734, 5261045402) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 384 (0,0) = (146349086734, 5261045402) :=
  @joinHigh rowCost 6016 128 256 (0,0) (133236596926, 3212198838) (146349086734, 5261045402) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (146349086734, 5261045402) = (170950987554, 7604202337) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 512 (0,0) = (170950987554, 7604202337) :=
  @joinHigh rowCost 5888 128 384 (0,0) (146349086734, 5261045402) (170950987554, 7604202337) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (170950987554, 7604202337) = (183403652891, 10305747791) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 640 (0,0) = (183403652891, 10305747791) :=
  @joinHigh rowCost 5760 128 512 (0,0) (170950987554, 7604202337) (183403652891, 10305747791) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (183403652891, 10305747791) = (198020804516, 13198175636) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 768 (0,0) = (198020804516, 13198175636) :=
  @joinHigh rowCost 5632 128 640 (0,0) (183403652891, 10305747791) (198020804516, 13198175636) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (198020804516, 13198175636) = (205118763374, 16268773129) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 896 (0,0) = (205118763374, 16268773129) :=
  @joinHigh rowCost 5504 128 768 (0,0) (198020804516, 13198175636) (205118763374, 16268773129) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (205118763374, 16268773129) = (214896588310, 19552425451) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 1024 (0,0) = (214896588310, 19552425451) :=
  @joinHigh rowCost 5376 128 896 (0,0) (205118763374, 16268773129) (214896588310, 19552425451) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (214896588310, 19552425451) = (220508510760, 22984675586) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 1152 (0,0) = (220508510760, 22984675586) :=
  @joinHigh rowCost 5248 128 1024 (0,0) (214896588310, 19552425451) (220508510760, 22984675586) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (220508510760, 22984675586) = (225976040633, 26564195359) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 1280 (0,0) = (225976040633, 26564195359) :=
  @joinHigh rowCost 5120 128 1152 (0,0) (220508510760, 22984675586) (225976040633, 26564195359) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (225976040633, 26564195359) = (233298500855, 30310359510) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 1408 (0,0) = (233298500855, 30310359510) :=
  @joinHigh rowCost 4992 128 1280 (0,0) (225976040633, 26564195359) (233298500855, 30310359510) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (233298500855, 30310359510) = (239743784267, 34232015026) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 1536 (0,0) = (239743784267, 34232015026) :=
  @joinHigh rowCost 4864 128 1408 (0,0) (233298500855, 30310359510) (239743784267, 34232015026) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (239743784267, 34232015026) = (245401167442, 38321134907) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 1664 (0,0) = (245401167442, 38321134907) :=
  @joinHigh rowCost 4736 128 1536 (0,0) (239743784267, 34232015026) (245401167442, 38321134907) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (245401167442, 38321134907) = (250862875096, 42576775075) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 1792 (0,0) = (250862875096, 42576775075) :=
  @joinHigh rowCost 4608 128 1664 (0,0) (245401167442, 38321134907) (250862875096, 42576775075) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (250862875096, 42576775075) = (255477715389, 46990054104) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 1920 (0,0) = (255477715389, 46990054104) :=
  @joinHigh rowCost 4480 128 1792 (0,0) (250862875096, 42576775075) (255477715389, 46990054104) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (255477715389, 46990054104) = (259762975329, 51561206622) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 2048 (0,0) = (259762975329, 51561206622) :=
  @joinHigh rowCost 4352 128 1920 (0,0) (255477715389, 46990054104) (259762975329, 51561206622) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (259762975329, 51561206622) = (263601523899, 56285751156) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 2176 (0,0) = (263601523899, 56285751156) :=
  @joinHigh rowCost 4224 128 2048 (0,0) (259762975329, 51561206622) (263601523899, 56285751156) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (263601523899, 56285751156) = (267098807727, 61163686396) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 2304 (0,0) = (267098807727, 61163686396) :=
  @joinHigh rowCost 4096 128 2176 (0,0) (263601523899, 56285751156) (267098807727, 61163686396) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (267098807727, 61163686396) = (270316866355, 66194818871) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 2432 (0,0) = (270316866355, 66194818871) :=
  @joinHigh rowCost 3968 128 2304 (0,0) (267098807727, 61163686396) (270316866355, 66194818871) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (270316866355, 66194818871) = (273216048808, 71379262997) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 2560 (0,0) = (273216048808, 71379262997) :=
  @joinHigh rowCost 3840 128 2432 (0,0) (270316866355, 66194818871) (273216048808, 71379262997) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (273216048808, 71379262997) = (275895628708, 76717901916) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 2688 (0,0) = (275895628708, 76717901916) :=
  @joinHigh rowCost 3712 128 2560 (0,0) (273216048808, 71379262997) (275895628708, 76717901916) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (275895628708, 76717901916) = (278357907935, 82212659884) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 2816 (0,0) = (278357907935, 82212659884) :=
  @joinHigh rowCost 3584 128 2688 (0,0) (275895628708, 76717901916) (278357907935, 82212659884) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (278357907935, 82212659884) = (280695263006, 87866551694) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 2944 (0,0) = (280695263006, 87866551694) :=
  @joinHigh rowCost 3456 128 2816 (0,0) (278357907935, 82212659884) (280695263006, 87866551694) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (280695263006, 87866551694) = (282895280598, 93683228039) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 3072 (0,0) = (282895280598, 93683228039) :=
  @joinHigh rowCost 3328 128 2944 (0,0) (280695263006, 87866551694) (282895280598, 93683228039) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (282895280598, 93683228039) = (285059190467, 99667891586) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 3200 (0,0) = (285059190467, 99667891586) :=
  @joinHigh rowCost 3200 128 3072 (0,0) (282895280598, 93683228039) (285059190467, 99667891586) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (285059190467, 99667891586) = (287377080586, 105830183308) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 3328 (0,0) = (287377080586, 105830183308) :=
  @joinHigh rowCost 3072 128 3200 (0,0) (285059190467, 99667891586) (287377080586, 105830183308) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (287377080586, 105830183308) = (289770612203, 112180244703) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 3456 (0,0) = (289770612203, 112180244703) :=
  @joinHigh rowCost 2944 128 3328 (0,0) (287377080586, 105830183308) (289770612203, 112180244703) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (289770612203, 112180244703) = (292210952118, 118726965022) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 3584 (0,0) = (292210952118, 118726965022) :=
  @joinHigh rowCost 2816 128 3456 (0,0) (289770612203, 112180244703) (292210952118, 118726965022) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (292210952118, 118726965022) = (294567584225, 125479011534) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 3712 (0,0) = (294567584225, 125479011534) :=
  @joinHigh rowCost 2688 128 3584 (0,0) (292210952118, 118726965022) (294567584225, 125479011534) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (294567584225, 125479011534) = (296905438869, 132445754381) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 3840 (0,0) = (296905438869, 132445754381) :=
  @joinHigh rowCost 2560 128 3712 (0,0) (294567584225, 125479011534) (296905438869, 132445754381) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (296905438869, 132445754381) = (299226825267, 139636355360) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 3968 (0,0) = (299226825267, 139636355360) :=
  @joinHigh rowCost 2432 128 3840 (0,0) (296905438869, 132445754381) (299226825267, 139636355360) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (299226825267, 139636355360) = (301459685834, 147060311060) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 4096 (0,0) = (301459685834, 147060311060) :=
  @joinHigh rowCost 2304 128 3968 (0,0) (299226825267, 139636355360) (301459685834, 147060311060) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (301459685834, 147060311060) = (303620733870, 154727883624) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 4224 (0,0) = (303620733870, 154727883624) :=
  @joinHigh rowCost 2176 128 4096 (0,0) (301459685834, 147060311060) (303620733870, 154727883624) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (303620733870, 154727883624) = (305748135663, 162650268457) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 4352 (0,0) = (305748135663, 162650268457) :=
  @joinHigh rowCost 2048 128 4224 (0,0) (303620733870, 154727883624) (305748135663, 162650268457) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (305748135663, 162650268457) = (307789642380, 170839081803) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 4480 (0,0) = (307789642380, 170839081803) :=
  @joinHigh rowCost 1920 128 4352 (0,0) (305748135663, 162650268457) (307789642380, 170839081803) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (307789642380, 170839081803) = (309756020387, 179307131381) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 4608 (0,0) = (309756020387, 179307131381) :=
  @joinHigh rowCost 1792 128 4480 (0,0) (307789642380, 170839081803) (309756020387, 179307131381) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (309756020387, 179307131381) = (311690137445, 188068518918) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 4736 (0,0) = (311690137445, 188068518918) :=
  @joinHigh rowCost 1664 128 4608 (0,0) (309756020387, 179307131381) (311690137445, 188068518918) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (311690137445, 188068518918) = (313536417435, 197138295941) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 4864 (0,0) = (313536417435, 197138295941) :=
  @joinHigh rowCost 1536 128 4736 (0,0) (311690137445, 188068518918) (313536417435, 197138295941) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (313536417435, 197138295941) = (315326239920, 206533220681) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 4992 (0,0) = (315326239920, 206533220681) :=
  @joinHigh rowCost 1408 128 4864 (0,0) (313536417435, 197138295941) (315326239920, 206533220681) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (315326239920, 206533220681) = (317085504292, 216271482707) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 5120 (0,0) = (317085504292, 216271482707) :=
  @joinHigh rowCost 1280 128 4992 (0,0) (315326239920, 206533220681) (317085504292, 216271482707) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (317085504292, 216271482707) = (318748850614, 226372903414) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 5248 (0,0) = (318748850614, 226372903414) :=
  @joinHigh rowCost 1152 128 5120 (0,0) (317085504292, 216271482707) (318748850614, 226372903414) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (318748850614, 226372903414) = (320434142965, 236860300935) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 5376 (0,0) = (320434142965, 236860300935) :=
  @joinHigh rowCost 1024 128 5248 (0,0) (318748850614, 226372903414) (320434142965, 236860300935) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (320434142965, 236860300935) = (322470568804, 247767272554) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 5504 (0,0) = (322470568804, 247767272554) :=
  @joinHigh rowCost 896 128 5376 (0,0) (320434142965, 236860300935) (322470568804, 247767272554) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (322470568804, 247767272554) = (324868378210, 259136648051) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 5632 (0,0) = (324868378210, 259136648051) :=
  @joinHigh rowCost 768 128 5504 (0,0) (322470568804, 247767272554) (324868378210, 259136648051) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (324868378210, 259136648051) = (327582017573, 271014153362) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 5760 (0,0) = (327582017573, 271014153362) :=
  @joinHigh rowCost 640 128 5632 (0,0) (324868378210, 259136648051) (327582017573, 271014153362) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (327582017573, 271014153362) = (330579205452, 283449277400) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 5888 (0,0) = (330579205452, 283449277400) :=
  @joinHigh rowCost 512 128 5760 (0,0) (327582017573, 271014153362) (330579205452, 283449277400) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (330579205452, 283449277400) = (333834077570, 296496257824) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 6016 (0,0) = (333834077570, 296496257824) :=
  @joinHigh rowCost 384 128 5888 (0,0) (330579205452, 283449277400) (333834077570, 296496257824) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (333834077570, 296496257824) = (337323147392, 310214982783) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 6144 (0,0) = (337323147392, 310214982783) :=
  @joinHigh rowCost 256 128 6016 (0,0) (333834077570, 296496257824) (337323147392, 310214982783) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (337323147392, 310214982783) = (341025970846, 324672073746) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 6272 (0,0) = (341025970846, 324672073746) :=
  @joinHigh rowCost 128 128 6144 (0,0) (337323147392, 310214982783) (341025970846, 324672073746) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (341025970846, 324672073746) = (344923493056, 339942172975) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 6400 (0,0) = (344923493056, 339942172975) :=
  @joinHigh rowCost 0 128 6272 (0,0) (341025970846, 324672073746) (344923493056, 339942172975) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 709368467999 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 683687261466 :=
  (markWord rowCost (Z row) (Y row) throughLow1536 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 605249536 := by decide +kernel

theorem net_word : ((709368467999*(Y row-256)/Y row:ℕ):ℤ) - 683687261466 -
    squareWords row.lo row.hi row.bits Grid.Q = 5371277330 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

theorem positive : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)
end R18

end OppermannP2.HalfGreaves.FullExact.Family9216
