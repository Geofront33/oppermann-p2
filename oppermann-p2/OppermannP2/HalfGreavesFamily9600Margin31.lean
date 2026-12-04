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

namespace R31

abbrev index : Fin 16 := ⟨10, by decide⟩
def row := profile4096.row index
noncomputable def rowCost := CachedProfile.cost profile4096 bounds index

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20157279517 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20157279517 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18768958591 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38926238108 :=
  @joinLow rowCost 1536 0 64 64 20157279517 18768958591 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17398134215 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56324372323 :=
  @joinLow rowCost 1536 0 128 64 38926238108 17398134215 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16407662424 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72732034747 :=
  @joinLow rowCost 1536 0 192 64 56324372323 16407662424 throughLow192 low192

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15073839880 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 87805874627 :=
  @joinLow rowCost 1536 0 256 64 72732034747 15073839880 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13951269692 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 101757144319 :=
  @joinLow rowCost 1536 0 320 64 87805874627 13951269692 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13192137719 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 114949282038 :=
  @joinLow rowCost 1536 0 384 64 101757144319 13192137719 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12341930570 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 127291212608 :=
  @joinLow rowCost 1536 0 448 64 114949282038 12341930570 throughLow448 low448

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11643459978 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 138934672586 :=
  @joinLow rowCost 1536 0 512 64 127291212608 11643459978 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 10938622209 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 149873294795 :=
  @joinLow rowCost 1536 0 576 64 138934672586 10938622209 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10319449879 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 160192744674 :=
  @joinLow rowCost 1536 0 640 64 149873294795 10319449879 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9772788710 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 169965533384 :=
  @joinLow rowCost 1536 0 704 64 160192744674 9772788710 throughLow704 low704

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9288528154 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 179254061538 :=
  @joinLow rowCost 1536 0 768 64 169965533384 9288528154 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8826541924 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 188080603462 :=
  @joinLow rowCost 1536 0 832 64 179254061538 8826541924 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8396600827 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 196477204289 :=
  @joinLow rowCost 1536 0 896 64 188080603462 8396600827 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8023761196 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 204500965485 :=
  @joinLow rowCost 1536 0 960 64 196477204289 8023761196 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7690731148 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 212191696633 :=
  @joinLow rowCost 1536 0 1024 64 204500965485 7690731148 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7372213011 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 219563909644 :=
  @joinLow rowCost 1536 0 1088 64 212191696633 7372213011 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 7090831877 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 226654741521 :=
  @joinLow rowCost 1536 0 1152 64 219563909644 7090831877 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6839105734 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 233493847255 :=
  @joinLow rowCost 1536 0 1216 64 226654741521 6839105734 throughLow1216 low1216


set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (0, 0) = (106323648750, 950772317) := by decide +kernel

theorem throughHigh7936 : highAcc rowCost 7936 128 (0,0) = (106323648750, 950772317) :=
  high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (106323648750, 950772317) = (112859235044, 2299179736) := by decide +kernel

theorem throughHigh7808 : highAcc rowCost 7808 256 (0,0) = (112859235044, 2299179736) :=
  @joinHigh rowCost 7808 128 128 (0,0) (106323648750, 950772317) (112859235044, 2299179736) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (112859235044, 2299179736) = (123966285234, 3761161194) := by decide +kernel

theorem throughHigh7680 : highAcc rowCost 7680 384 (0,0) = (123966285234, 3761161194) :=
  @joinHigh rowCost 7680 128 256 (0,0) (112859235044, 2299179736) (123966285234, 3761161194) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (123966285234, 3761161194) = (144805542398, 5429285846) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 512 (0,0) = (144805542398, 5429285846) :=
  @joinHigh rowCost 7552 128 384 (0,0) (123966285234, 3761161194) (144805542398, 5429285846) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (144805542398, 5429285846) = (155353682449, 7348065282) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 640 (0,0) = (155353682449, 7348065282) :=
  @joinHigh rowCost 7424 128 512 (0,0) (144805542398, 5429285846) (155353682449, 7348065282) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (155353682449, 7348065282) = (167735269708, 9397417923) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 768 (0,0) = (167735269708, 9397417923) :=
  @joinHigh rowCost 7296 128 640 (0,0) (155353682449, 7348065282) (167735269708, 9397417923) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (167735269708, 9397417923) = (173747658388, 11567605105) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 896 (0,0) = (173747658388, 11567605105) :=
  @joinHigh rowCost 7168 128 768 (0,0) (167735269708, 9397417923) (173747658388, 11567605105) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (173747658388, 11567605105) = (182030051275, 13882432882) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 1024 (0,0) = (182030051275, 13882432882) :=
  @joinHigh rowCost 7040 128 896 (0,0) (173747658388, 11567605105) (182030051275, 13882432882) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (182030051275, 13882432882) = (186783679703, 16295638725) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 1152 (0,0) = (186783679703, 16295638725) :=
  @joinHigh rowCost 6912 128 1024 (0,0) (182030051275, 13882432882) (186783679703, 16295638725) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (186783679703, 16295638725) = (191414999124, 18805568831) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 1280 (0,0) = (191414999124, 18805568831) :=
  @joinHigh rowCost 6784 128 1152 (0,0) (186783679703, 16295638725) (191414999124, 18805568831) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (191414999124, 18805568831) = (197617553666, 21425006149) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 1408 (0,0) = (197617553666, 21425006149) :=
  @joinHigh rowCost 6656 128 1280 (0,0) (191414999124, 18805568831) (197617553666, 21425006149) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (197617553666, 21425006149) = (203077087850, 24159267614) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 1536 (0,0) = (203077087850, 24159267614) :=
  @joinHigh rowCost 6528 128 1408 (0,0) (197617553666, 21425006149) (203077087850, 24159267614) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (203077087850, 24159267614) = (207869224186, 27001840218) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 1664 (0,0) = (207869224186, 27001840218) :=
  @joinHigh rowCost 6400 128 1536 (0,0) (203077087850, 24159267614) (207869224186, 27001840218) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (207869224186, 27001840218) = (212495611846, 29951128973) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 1792 (0,0) = (212495611846, 29951128973) :=
  @joinHigh rowCost 6272 128 1664 (0,0) (207869224186, 27001840218) (212495611846, 29951128973) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (212495611846, 29951128973) = (216404653036, 33000024804) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 1920 (0,0) = (216404653036, 33000024804) :=
  @joinHigh rowCost 6144 128 1792 (0,0) (212495611846, 29951128973) (216404653036, 33000024804) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (216404653036, 33000024804) = (220034520279, 36147712732) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 2048 (0,0) = (220034520279, 36147712732) :=
  @joinHigh rowCost 6016 128 1920 (0,0) (216404653036, 33000024804) (220034520279, 36147712732) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (220034520279, 36147712732) = (223285996715, 39390096432) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 2176 (0,0) = (223285996715, 39390096432) :=
  @joinHigh rowCost 5888 128 2048 (0,0) (220034520279, 36147712732) (223285996715, 39390096432) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (223285996715, 39390096432) = (226248401840, 42726130988) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 2304 (0,0) = (226248401840, 42726130988) :=
  @joinHigh rowCost 5760 128 2176 (0,0) (223285996715, 39390096432) (226248401840, 42726130988) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (226248401840, 42726130988) = (228974286795, 46154592871) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 2432 (0,0) = (228974286795, 46154592871) :=
  @joinHigh rowCost 5632 128 2304 (0,0) (226248401840, 42726130988) (228974286795, 46154592871) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (228974286795, 46154592871) = (231430064873, 49674419882) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 2560 (0,0) = (231430064873, 49674419882) :=
  @joinHigh rowCost 5504 128 2432 (0,0) (228974286795, 46154592871) (231430064873, 49674419882) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (231430064873, 49674419882) = (233699826670, 53285014766) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 2688 (0,0) = (233699826670, 53285014766) :=
  @joinHigh rowCost 5376 128 2560 (0,0) (231430064873, 49674419882) (233699826670, 53285014766) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (233699826670, 53285014766) = (235785522015, 56986418793) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 2816 (0,0) = (235785522015, 56986418793) :=
  @joinHigh rowCost 5248 128 2688 (0,0) (233699826670, 53285014766) (235785522015, 56986418793) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (235785522015, 56986418793) = (237765399252, 60779327864) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 2944 (0,0) = (237765399252, 60779327864) :=
  @joinHigh rowCost 5120 128 2816 (0,0) (235785522015, 56986418793) (237765399252, 60779327864) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (237765399252, 60779327864) = (239628943566, 64664772543) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 3072 (0,0) = (239628943566, 64664772543) :=
  @joinHigh rowCost 4992 128 2944 (0,0) (237765399252, 60779327864) (239628943566, 64664772543) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (239628943566, 64664772543) = (241410179864, 68644497678) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 3200 (0,0) = (241410179864, 68644497678) :=
  @joinHigh rowCost 4864 128 3072 (0,0) (239628943566, 64664772543) (241410179864, 68644497678) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (241410179864, 68644497678) = (243110016075, 72720167186) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 3328 (0,0) = (243110016075, 72720167186) :=
  @joinHigh rowCost 4736 128 3200 (0,0) (241410179864, 68644497678) (243110016075, 72720167186) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (243110016075, 72720167186) = (244734391589, 76893836618) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 3456 (0,0) = (244734391589, 76893836618) :=
  @joinHigh rowCost 4608 128 3328 (0,0) (243110016075, 72720167186) (244734391589, 76893836618) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (244734391589, 76893836618) = (246285735602, 81167467996) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 3584 (0,0) = (246285735602, 81167467996) :=
  @joinHigh rowCost 4480 128 3456 (0,0) (244734391589, 76893836618) (246285735602, 81167467996) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (246285735602, 81167467996) = (247765540940, 85543437588) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 3712 (0,0) = (247765540940, 85543437588) :=
  @joinHigh rowCost 4352 128 3584 (0,0) (246285735602, 81167467996) (247765540940, 85543437588) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (247765540940, 85543437588) = (249180460265, 90024178346) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 3840 (0,0) = (249180460265, 90024178346) :=
  @joinHigh rowCost 4224 128 3712 (0,0) (247765540940, 85543437588) (249180460265, 90024178346) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (249180460265, 90024178346) = (250591089429, 94612767951) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 3968 (0,0) = (250591089429, 94612767951) :=
  @joinHigh rowCost 4096 128 3840 (0,0) (249180460265, 90024178346) (250591089429, 94612767951) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (250591089429, 94612767951) = (252105591560, 99314727374) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 4096 (0,0) = (252105591560, 99314727374) :=
  @joinHigh rowCost 3968 128 3968 (0,0) (250591089429, 94612767951) (252105591560, 99314727374) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (252105591560, 99314727374) = (253593324229, 104134804360) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 4224 (0,0) = (253593324229, 104134804360) :=
  @joinHigh rowCost 3840 128 4096 (0,0) (252105591560, 99314727374) (253593324229, 104134804360) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (253593324229, 104134804360) = (255104764980, 109078027540) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 4352 (0,0) = (255104764980, 109078027540) :=
  @joinHigh rowCost 3712 128 4224 (0,0) (253593324229, 104134804360) (255104764980, 109078027540) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (255104764980, 109078027540) = (256627556166, 114149084666) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 4480 (0,0) = (256627556166, 114149084666) :=
  @joinHigh rowCost 3584 128 4352 (0,0) (255104764980, 109078027540) (256627556166, 114149084666) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (256627556166, 114149084666) = (258112976857, 119352823428) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 4608 (0,0) = (258112976857, 119352823428) :=
  @joinHigh rowCost 3456 128 4480 (0,0) (256627556166, 114149084666) (258112976857, 119352823428) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (258112976857, 119352823428) = (259570752377, 124694300562) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 4736 (0,0) = (259570752377, 124694300562) :=
  @joinHigh rowCost 3328 128 4608 (0,0) (258112976857, 119352823428) (259570752377, 124694300562) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (259570752377, 124694300562) = (261023622025, 130178856397) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 4864 (0,0) = (261023622025, 130178856397) :=
  @joinHigh rowCost 3200 128 4736 (0,0) (259570752377, 124694300562) (261023622025, 130178856397) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (261023622025, 130178856397) = (262435957630, 135812003973) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 4992 (0,0) = (262435957630, 135812003973) :=
  @joinHigh rowCost 3072 128 4864 (0,0) (261023622025, 130178856397) (262435957630, 135812003973) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (262435957630, 135812003973) = (263810822824, 141599596759) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 5120 (0,0) = (263810822824, 141599596759) :=
  @joinHigh rowCost 2944 128 4992 (0,0) (262435957630, 135812003973) (263810822824, 141599596759) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (263810822824, 141599596759) = (265174826895, 147547994120) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 5248 (0,0) = (265174826895, 147547994120) :=
  @joinHigh rowCost 2816 128 5120 (0,0) (263810822824, 141599596759) (265174826895, 147547994120) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (265174826895, 147547994120) = (266493962051, 153663805841) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 5376 (0,0) = (266493962051, 153663805841) :=
  @joinHigh rowCost 2688 128 5248 (0,0) (265174826895, 147547994120) (266493962051, 153663805841) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (266493962051, 153663805841) = (267779860894, 159954228121) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 5504 (0,0) = (267779860894, 159954228121) :=
  @joinHigh rowCost 2560 128 5376 (0,0) (266493962051, 153663805841) (267779860894, 159954228121) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (267779860894, 159954228121) = (269053756390, 166426947587) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 5632 (0,0) = (269053756390, 166426947587) :=
  @joinHigh rowCost 2432 128 5504 (0,0) (267779860894, 159954228121) (269053756390, 166426947587) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (269053756390, 166426947587) = (270276356377, 173090151622) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 5760 (0,0) = (270276356377, 173090151622) :=
  @joinHigh rowCost 2304 128 5632 (0,0) (269053756390, 166426947587) (270276356377, 173090151622) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (270276356377, 173090151622) = (271477084287, 179952851573) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 5888 (0,0) = (271477084287, 179952851573) :=
  @joinHigh rowCost 2176 128 5760 (0,0) (270276356377, 173090151622) (271477084287, 179952851573) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (271477084287, 179952851573) = (272663502035, 187024619828) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 6016 (0,0) = (272663502035, 187024619828) :=
  @joinHigh rowCost 2048 128 5888 (0,0) (271477084287, 179952851573) (272663502035, 187024619828) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (272663502035, 187024619828) = (273794179618, 194315726303) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 6144 (0,0) = (273794179618, 194315726303) :=
  @joinHigh rowCost 1920 128 6016 (0,0) (272663502035, 187024619828) (273794179618, 194315726303) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (273794179618, 194315726303) = (274914160275, 201837605258) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 6272 (0,0) = (274914160275, 201837605258) :=
  @joinHigh rowCost 1792 128 6144 (0,0) (273794179618, 194315726303) (274914160275, 201837605258) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (274914160275, 201837605258) = (276007437599, 209602376510) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 6400 (0,0) = (276007437599, 209602376510) :=
  @joinHigh rowCost 1664 128 6272 (0,0) (274914160275, 201837605258) (276007437599, 209602376510) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (276007437599, 209602376510) = (277063356675, 217623340901) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 6528 (0,0) = (277063356675, 217623340901) :=
  @joinHigh rowCost 1536 128 6400 (0,0) (276007437599, 209602376510) (277063356675, 217623340901) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (277063356675, 217623340901) = (278109056017, 225915112412) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 6656 (0,0) = (278109056017, 225915112412) :=
  @joinHigh rowCost 1408 128 6528 (0,0) (277063356675, 217623340901) (278109056017, 225915112412) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (278109056017, 225915112412) = (279115922444, 234493475990) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 6784 (0,0) = (279115922444, 234493475990) :=
  @joinHigh rowCost 1280 128 6656 (0,0) (278109056017, 225915112412) (279115922444, 234493475990) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (279115922444, 234493475990) = (280103039739, 243375951898) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 6912 (0,0) = (280103039739, 243375951898) :=
  @joinHigh rowCost 1152 128 6784 (0,0) (279115922444, 234493475990) (280103039739, 243375951898) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (280103039739, 243375951898) = (281075699599, 252581676379) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 7040 (0,0) = (281075699599, 252581676379) :=
  @joinHigh rowCost 1024 128 6912 (0,0) (280103039739, 243375951898) (281075699599, 252581676379) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (281075699599, 252581676379) = (282201630880, 262135253414) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 7168 (0,0) = (282201630880, 262135253414) :=
  @joinHigh rowCost 896 128 7040 (0,0) (281075699599, 252581676379) (282201630880, 262135253414) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (282201630880, 262135253414) = (283526957320, 272068116065) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 7296 (0,0) = (283526957320, 272068116065) :=
  @joinHigh rowCost 768 128 7168 (0,0) (282201630880, 262135253414) (283526957320, 272068116065) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (283526957320, 272068116065) = (285035452816, 282414740191) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 7424 (0,0) = (285035452816, 282414740191) :=
  @joinHigh rowCost 640 128 7296 (0,0) (283526957320, 272068116065) (285035452816, 282414740191) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (285035452816, 282414740191) = (286712810692, 293212940117) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 7552 (0,0) = (286712810692, 293212940117) :=
  @joinHigh rowCost 512 128 7424 (0,0) (285035452816, 282414740191) (286712810692, 293212940117) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (286712810692, 293212940117) = (288545778900, 304504447104) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 7680 (0,0) = (288545778900, 304504447104) :=
  @joinHigh rowCost 384 128 7552 (0,0) (286712810692, 293212940117) (288545778900, 304504447104) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (288545778900, 304504447104) = (290522502155, 316335601045) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 7808 (0,0) = (290522502155, 316335601045) :=
  @joinHigh rowCost 256 128 7680 (0,0) (288545778900, 304504447104) (290522502155, 316335601045) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (290522502155, 316335601045) = (292632024318, 328758181375) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 7936 (0,0) = (292632024318, 328758181375) :=
  @joinHigh rowCost 128 128 7808 (0,0) (290522502155, 316335601045) (292632024318, 328758181375) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (292632024318, 328758181375) = (294864394644, 341830417988) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 8064 (0,0) = (294864394644, 341830417988) :=
  @joinHigh rowCost 0 128 7936 (0,0) (292632024318, 328758181375) (294864394644, 341830417988) throughHigh128 high0

theorem base_word : baseWord row.lo row.bits = 592465521437 := by
  rw [Recurrence.baseWord_readout (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

theorem mark_word : replayMarkSum (Z row) (Y row) rowCost = 575357983648 :=
  (markWord rowCost (Z row) (Y row) throughLow1280 throughHigh0).trans (by decide +kernel)

theorem square_word : squareWords row.lo row.hi row.bits Grid.Q = 125774713 := by decide +kernel

theorem net_word : ((592465521437*(Y row-256)/Y row:ℕ):ℤ) - 575357983648 -
    squareWords row.lo row.hi row.bits Grid.Q = 3041397865 := by decide +kernel

private def marginWord (B D : ℕ) : Prop :=
  (0:ℤ) < ((B*(Y row-256)/Y row:ℕ):ℤ)-D-squareWords row.lo row.hi row.bits Grid.Q

private theorem arithmetic : marginWord (baseWord row.lo row.bits) (replayMarkSum (Z row) (Y row) rowCost) :=
  Eq.mpr (congrArg₂ marginWord base_word mark_word) (by unfold marginWord; decide +kernel)

attribute [local irreducible] baseWord replayMarkSum squareWords cost PacketMargin

theorem positive : PacketMargin row rowCost := by
  unfold PacketMargin
  exact arithmetic

theorem from_columns (checked : CheckedColumns 0 292) (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^85-1 ≤ n) (upper : n ≤ 2^86-1) : HoldsAt n := by
  have score := finite_score_in_power_range (lower:=85) (upper:=86)
    (by omega : 2^85 ≤ n+1) (by omega : n+1 ≤ 2^86)
  have fit : packetCount (profile4096.row index) ≤ 292 := by decide
  exact @row_from_prefix theta root index 292 checked fit positive n score

end R31

end OppermannP2.HalfGreaves.CachedProfile.Family9600
