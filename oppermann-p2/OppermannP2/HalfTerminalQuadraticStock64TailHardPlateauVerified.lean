import OppermannP2.HalfTerminalQuadraticStock64TailHardPlateau

namespace OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64

open Rebate800Initial
set_option Elab.async false
set_option maxRecDepth 70000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

open private through1856 through1920 through1984 through2048 through2112 through2176 through2240 through2304 through2368 through2432 through2496 through2560 through2624 through2688 through2752 from OppermannP2.FiniteTerminalHard.OrdinaryThrough1216

private theorem plateau256 : HardPlateauRange 256 288 :=
  HardPlateauRange.of_check (first:=256) (last:=288) (length:=32)
    (leftWords:=HardReplay.Through1856.output) (rightWords:=HardReplay.Through1920.words32)
    (ordinaryHard_scan (first:=0) (length:=256) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1856) (ordinaryHard_scan (first:=256) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=256) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1856) HardReplay.Through1920.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau288 : HardPlateauRange 288 320 :=
  HardPlateauRange.of_check (first:=288) (last:=320) (length:=32)
    (leftWords:=HardReplay.Through1920.words32) (rightWords:=HardReplay.Through1920.output)
    (ordinaryHard_scan (first:=256) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=256) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1856) HardReplay.Through1920.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=320) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1920) (by decide) (by decide +kernel)

private theorem plateau320 : HardPlateauRange 320 352 :=
  HardPlateauRange.of_check (first:=320) (last:=352) (length:=32)
    (leftWords:=HardReplay.Through1920.output) (rightWords:=HardReplay.Through1984.words32)
    (ordinaryHard_scan (first:=0) (length:=320) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1920) (ordinaryHard_scan (first:=320) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=320) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1920) HardReplay.Through1984.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau352 : HardPlateauRange 352 384 :=
  HardPlateauRange.of_check (first:=352) (last:=384) (length:=32)
    (leftWords:=HardReplay.Through1984.words32) (rightWords:=HardReplay.Through1984.output)
    (ordinaryHard_scan (first:=320) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=320) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1920) HardReplay.Through1984.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=384) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1984) (by decide) (by decide +kernel)

private theorem plateau384 : HardPlateauRange 384 416 :=
  HardPlateauRange.of_check (first:=384) (last:=416) (length:=32)
    (leftWords:=HardReplay.Through1984.output) (rightWords:=HardReplay.Through2048.words32)
    (ordinaryHard_scan (first:=0) (length:=384) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1984) (ordinaryHard_scan (first:=384) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=384) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1984) HardReplay.Through2048.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau416 : HardPlateauRange 416 448 :=
  HardPlateauRange.of_check (first:=416) (last:=448) (length:=32)
    (leftWords:=HardReplay.Through2048.words32) (rightWords:=HardReplay.Through2048.output)
    (ordinaryHard_scan (first:=384) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=384) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through1984) HardReplay.Through2048.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=448) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2048) (by decide) (by decide +kernel)

private theorem plateau448 : HardPlateauRange 448 480 :=
  HardPlateauRange.of_check (first:=448) (last:=480) (length:=32)
    (leftWords:=HardReplay.Through2048.output) (rightWords:=HardReplay.Through2112.words32)
    (ordinaryHard_scan (first:=0) (length:=448) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2048) (ordinaryHard_scan (first:=448) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=448) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2048) HardReplay.Through2112.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau480 : HardPlateauRange 480 512 :=
  HardPlateauRange.of_check (first:=480) (last:=512) (length:=32)
    (leftWords:=HardReplay.Through2112.words32) (rightWords:=HardReplay.Through2112.output)
    (ordinaryHard_scan (first:=448) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=448) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2048) HardReplay.Through2112.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=512) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2112) (by decide) (by decide +kernel)

private theorem plateau512 : HardPlateauRange 512 544 :=
  HardPlateauRange.of_check (first:=512) (last:=544) (length:=32)
    (leftWords:=HardReplay.Through2112.output) (rightWords:=HardReplay.Through2176.words32)
    (ordinaryHard_scan (first:=0) (length:=512) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2112) (ordinaryHard_scan (first:=512) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=512) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2112) HardReplay.Through2176.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau544 : HardPlateauRange 544 576 :=
  HardPlateauRange.of_check (first:=544) (last:=576) (length:=32)
    (leftWords:=HardReplay.Through2176.words32) (rightWords:=HardReplay.Through2176.output)
    (ordinaryHard_scan (first:=512) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=512) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2112) HardReplay.Through2176.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=576) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2176) (by decide) (by decide +kernel)

private theorem plateau576 : HardPlateauRange 576 608 :=
  HardPlateauRange.of_check (first:=576) (last:=608) (length:=32)
    (leftWords:=HardReplay.Through2176.output) (rightWords:=HardReplay.Through2240.words32)
    (ordinaryHard_scan (first:=0) (length:=576) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2176) (ordinaryHard_scan (first:=576) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=576) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2176) HardReplay.Through2240.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau608 : HardPlateauRange 608 640 :=
  HardPlateauRange.of_check (first:=608) (last:=640) (length:=32)
    (leftWords:=HardReplay.Through2240.words32) (rightWords:=HardReplay.Through2240.output)
    (ordinaryHard_scan (first:=576) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=576) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2176) HardReplay.Through2240.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=640) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2240) (by decide) (by decide +kernel)

private theorem plateau640 : HardPlateauRange 640 672 :=
  HardPlateauRange.of_check (first:=640) (last:=672) (length:=32)
    (leftWords:=HardReplay.Through2240.output) (rightWords:=HardReplay.Through2304.words32)
    (ordinaryHard_scan (first:=0) (length:=640) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2240) (ordinaryHard_scan (first:=640) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=640) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2240) HardReplay.Through2304.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau672 : HardPlateauRange 672 704 :=
  HardPlateauRange.of_check (first:=672) (last:=704) (length:=32)
    (leftWords:=HardReplay.Through2304.words32) (rightWords:=HardReplay.Through2304.output)
    (ordinaryHard_scan (first:=640) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=640) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2240) HardReplay.Through2304.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=704) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2304) (by decide) (by decide +kernel)

private theorem plateau704 : HardPlateauRange 704 736 :=
  HardPlateauRange.of_check (first:=704) (last:=736) (length:=32)
    (leftWords:=HardReplay.Through2304.output) (rightWords:=HardReplay.Through2368.words32)
    (ordinaryHard_scan (first:=0) (length:=704) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2304) (ordinaryHard_scan (first:=704) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=704) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2304) HardReplay.Through2368.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau736 : HardPlateauRange 736 768 :=
  HardPlateauRange.of_check (first:=736) (last:=768) (length:=32)
    (leftWords:=HardReplay.Through2368.words32) (rightWords:=HardReplay.Through2368.output)
    (ordinaryHard_scan (first:=704) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=704) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2304) HardReplay.Through2368.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=768) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2368) (by decide) (by decide +kernel)

private theorem plateau768 : HardPlateauRange 768 800 :=
  HardPlateauRange.of_check (first:=768) (last:=800) (length:=32)
    (leftWords:=HardReplay.Through2368.output) (rightWords:=HardReplay.Through2432.words32)
    (ordinaryHard_scan (first:=0) (length:=768) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2368) (ordinaryHard_scan (first:=768) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=768) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2368) HardReplay.Through2432.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau800 : HardPlateauRange 800 832 :=
  HardPlateauRange.of_check (first:=800) (last:=832) (length:=32)
    (leftWords:=HardReplay.Through2432.words32) (rightWords:=HardReplay.Through2432.output)
    (ordinaryHard_scan (first:=768) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=768) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2368) HardReplay.Through2432.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=832) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2432) (by decide) (by decide +kernel)

private theorem plateau832 : HardPlateauRange 832 864 :=
  HardPlateauRange.of_check (first:=832) (last:=864) (length:=32)
    (leftWords:=HardReplay.Through2432.output) (rightWords:=HardReplay.Through2496.words32)
    (ordinaryHard_scan (first:=0) (length:=832) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2432) (ordinaryHard_scan (first:=832) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=832) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2432) HardReplay.Through2496.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau864 : HardPlateauRange 864 896 :=
  HardPlateauRange.of_check (first:=864) (last:=896) (length:=32)
    (leftWords:=HardReplay.Through2496.words32) (rightWords:=HardReplay.Through2496.output)
    (ordinaryHard_scan (first:=832) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=832) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2432) HardReplay.Through2496.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=896) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2496) (by decide) (by decide +kernel)

private theorem plateau896 : HardPlateauRange 896 928 :=
  HardPlateauRange.of_check (first:=896) (last:=928) (length:=32)
    (leftWords:=HardReplay.Through2496.output) (rightWords:=HardReplay.Through2560.words32)
    (ordinaryHard_scan (first:=0) (length:=896) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2496) (ordinaryHard_scan (first:=896) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=896) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2496) HardReplay.Through2560.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau928 : HardPlateauRange 928 960 :=
  HardPlateauRange.of_check (first:=928) (last:=960) (length:=32)
    (leftWords:=HardReplay.Through2560.words32) (rightWords:=HardReplay.Through2560.output)
    (ordinaryHard_scan (first:=896) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=896) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2496) HardReplay.Through2560.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=960) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2560) (by decide) (by decide +kernel)

private theorem plateau960 : HardPlateauRange 960 992 :=
  HardPlateauRange.of_check (first:=960) (last:=992) (length:=32)
    (leftWords:=HardReplay.Through2560.output) (rightWords:=HardReplay.Through2624.words32)
    (ordinaryHard_scan (first:=0) (length:=960) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2560) (ordinaryHard_scan (first:=960) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=960) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2560) HardReplay.Through2624.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau992 : HardPlateauRange 992 1024 :=
  HardPlateauRange.of_check (first:=992) (last:=1024) (length:=32)
    (leftWords:=HardReplay.Through2624.words32) (rightWords:=HardReplay.Through2624.output)
    (ordinaryHard_scan (first:=960) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=960) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2560) HardReplay.Through2624.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=1024) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2624) (by decide) (by decide +kernel)

private theorem plateau1024 : HardPlateauRange 1024 1056 :=
  HardPlateauRange.of_check (first:=1024) (last:=1056) (length:=32)
    (leftWords:=HardReplay.Through2624.output) (rightWords:=HardReplay.Through2688.words32)
    (ordinaryHard_scan (first:=0) (length:=1024) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2624) (ordinaryHard_scan (first:=1024) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=1024) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2624) HardReplay.Through2688.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1056 : HardPlateauRange 1056 1088 :=
  HardPlateauRange.of_check (first:=1056) (last:=1088) (length:=32)
    (leftWords:=HardReplay.Through2688.words32) (rightWords:=HardReplay.Through2688.output)
    (ordinaryHard_scan (first:=1024) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=1024) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2624) HardReplay.Through2688.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=1088) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2688) (by decide) (by decide +kernel)

private theorem plateau1088 : HardPlateauRange 1088 1120 :=
  HardPlateauRange.of_check (first:=1088) (last:=1120) (length:=32)
    (leftWords:=HardReplay.Through2688.output) (rightWords:=HardReplay.Through2752.words32)
    (ordinaryHard_scan (first:=0) (length:=1088) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2688) (ordinaryHard_scan (first:=1088) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=1088) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2688) HardReplay.Through2752.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1120 : HardPlateauRange 1120 1152 :=
  HardPlateauRange.of_check (first:=1120) (last:=1152) (length:=32)
    (leftWords:=HardReplay.Through2752.words32) (rightWords:=HardReplay.Through2752.output)
    (ordinaryHard_scan (first:=1088) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=1088) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2688) HardReplay.Through2752.hardPrefix32) (ordinaryHard_scan (first:=0) (length:=1152) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2752) (by decide) (by decide +kernel)

private theorem plateau1152 : HardPlateauRange 1152 1184 :=
  HardPlateauRange.of_check (first:=1152) (last:=1184) (length:=32)
    (leftWords:=HardReplay.Through2752.output) (rightWords:=HardReplay.Through2816.words32)
    (ordinaryHard_scan (first:=0) (length:=1152) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2752) (ordinaryHard_scan (first:=1152) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=1152) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2752) HardReplay.Through2816.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1184 : HardPlateauRange 1184 1216 :=
  HardPlateauRange.of_check (first:=1184) (last:=1216) (length:=32)
    (leftWords:=HardReplay.Through2816.words32) (rightWords:=OrdinaryThrough1216.output)
    (ordinaryHard_scan (first:=1152) (length:=32) (by decide) (fun j _ => ordinary_active j) (ordinaryHard_scan (first:=0) (length:=1152) (by decide) (fun j _ => ordinary_active j) ordinaryHard_seed through2752) HardReplay.Through2816.hardPrefix32) (OrdinaryThrough1216.agrees) (by decide) (by decide +kernel)

private theorem plateau1216 : HardPlateauRange 1216 1248 :=
  HardPlateauRange.of_check (first:=1216) (last:=1248) (length:=32)
    (leftWords:=OrdinaryThrough1216.output) (rightWords:=OrdinaryThrough1280.words32)
    (OrdinaryThrough1216.agrees) (packedHardScan_sound (first:=1216) (length:=32) OrdinaryThrough1216.agrees OrdinaryThrough1280.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1248 : HardPlateauRange 1248 1280 :=
  HardPlateauRange.of_check (first:=1248) (last:=1280) (length:=32)
    (leftWords:=OrdinaryThrough1280.words32) (rightWords:=OrdinaryThrough1280.output)
    (packedHardScan_sound (first:=1216) (length:=32) OrdinaryThrough1216.agrees OrdinaryThrough1280.hardPrefix32) (OrdinaryThrough1280.agrees) (by decide) (by decide +kernel)

private theorem plateau1280 : HardPlateauRange 1280 1312 :=
  HardPlateauRange.of_check (first:=1280) (last:=1312) (length:=32)
    (leftWords:=OrdinaryThrough1280.output) (rightWords:=OrdinaryThrough1344.words32)
    (OrdinaryThrough1280.agrees) (packedHardScan_sound (first:=1280) (length:=32) OrdinaryThrough1280.agrees OrdinaryThrough1344.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1312 : HardPlateauRange 1312 1344 :=
  HardPlateauRange.of_check (first:=1312) (last:=1344) (length:=32)
    (leftWords:=OrdinaryThrough1344.words32) (rightWords:=OrdinaryThrough1344.output)
    (packedHardScan_sound (first:=1280) (length:=32) OrdinaryThrough1280.agrees OrdinaryThrough1344.hardPrefix32) (OrdinaryThrough1344.agrees) (by decide) (by decide +kernel)

private theorem plateau1344 : HardPlateauRange 1344 1376 :=
  HardPlateauRange.of_check (first:=1344) (last:=1376) (length:=32)
    (leftWords:=OrdinaryThrough1344.output) (rightWords:=OrdinaryThrough1408.words32)
    (OrdinaryThrough1344.agrees) (packedHardScan_sound (first:=1344) (length:=32) OrdinaryThrough1344.agrees OrdinaryThrough1408.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1376 : HardPlateauRange 1376 1408 :=
  HardPlateauRange.of_check (first:=1376) (last:=1408) (length:=32)
    (leftWords:=OrdinaryThrough1408.words32) (rightWords:=OrdinaryThrough1408.output)
    (packedHardScan_sound (first:=1344) (length:=32) OrdinaryThrough1344.agrees OrdinaryThrough1408.hardPrefix32) (OrdinaryThrough1408.agrees) (by decide) (by decide +kernel)

private theorem plateau1408 : HardPlateauRange 1408 1440 :=
  HardPlateauRange.of_check (first:=1408) (last:=1440) (length:=32)
    (leftWords:=OrdinaryThrough1408.output) (rightWords:=OrdinaryThrough1472.words32)
    (OrdinaryThrough1408.agrees) (packedHardScan_sound (first:=1408) (length:=32) OrdinaryThrough1408.agrees OrdinaryThrough1472.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1440 : HardPlateauRange 1440 1472 :=
  HardPlateauRange.of_check (first:=1440) (last:=1472) (length:=32)
    (leftWords:=OrdinaryThrough1472.words32) (rightWords:=OrdinaryThrough1472.output)
    (packedHardScan_sound (first:=1408) (length:=32) OrdinaryThrough1408.agrees OrdinaryThrough1472.hardPrefix32) (OrdinaryThrough1472.agrees) (by decide) (by decide +kernel)

private theorem plateau1472 : HardPlateauRange 1472 1504 :=
  HardPlateauRange.of_check (first:=1472) (last:=1504) (length:=32)
    (leftWords:=OrdinaryThrough1472.output) (rightWords:=OrdinaryThrough1536.words32)
    (OrdinaryThrough1472.agrees) (packedHardScan_sound (first:=1472) (length:=32) OrdinaryThrough1472.agrees OrdinaryThrough1536.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1504 : HardPlateauRange 1504 1536 :=
  HardPlateauRange.of_check (first:=1504) (last:=1536) (length:=32)
    (leftWords:=OrdinaryThrough1536.words32) (rightWords:=OrdinaryThrough1536.output)
    (packedHardScan_sound (first:=1472) (length:=32) OrdinaryThrough1472.agrees OrdinaryThrough1536.hardPrefix32) (OrdinaryThrough1536.agrees) (by decide) (by decide +kernel)

private theorem plateau1536 : HardPlateauRange 1536 1568 :=
  HardPlateauRange.of_check (first:=1536) (last:=1568) (length:=32)
    (leftWords:=OrdinaryThrough1536.output) (rightWords:=OrdinaryThrough1600.words32)
    (OrdinaryThrough1536.agrees) (packedHardScan_sound (first:=1536) (length:=32) OrdinaryThrough1536.agrees OrdinaryThrough1600.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1568 : HardPlateauRange 1568 1600 :=
  HardPlateauRange.of_check (first:=1568) (last:=1600) (length:=32)
    (leftWords:=OrdinaryThrough1600.words32) (rightWords:=OrdinaryThrough1600.output)
    (packedHardScan_sound (first:=1536) (length:=32) OrdinaryThrough1536.agrees OrdinaryThrough1600.hardPrefix32) (OrdinaryThrough1600.agrees) (by decide) (by decide +kernel)

private theorem plateau1600 : HardPlateauRange 1600 1632 :=
  HardPlateauRange.of_check (first:=1600) (last:=1632) (length:=32)
    (leftWords:=OrdinaryThrough1600.output) (rightWords:=OrdinaryThrough1664.words32)
    (OrdinaryThrough1600.agrees) (packedHardScan_sound (first:=1600) (length:=32) OrdinaryThrough1600.agrees OrdinaryThrough1664.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1632 : HardPlateauRange 1632 1664 :=
  HardPlateauRange.of_check (first:=1632) (last:=1664) (length:=32)
    (leftWords:=OrdinaryThrough1664.words32) (rightWords:=OrdinaryThrough1664.output)
    (packedHardScan_sound (first:=1600) (length:=32) OrdinaryThrough1600.agrees OrdinaryThrough1664.hardPrefix32) (OrdinaryThrough1664.agrees) (by decide) (by decide +kernel)

private theorem plateau1664 : HardPlateauRange 1664 1696 :=
  HardPlateauRange.of_check (first:=1664) (last:=1696) (length:=32)
    (leftWords:=OrdinaryThrough1664.output) (rightWords:=OrdinaryThrough1728.words32)
    (OrdinaryThrough1664.agrees) (packedHardScan_sound (first:=1664) (length:=32) OrdinaryThrough1664.agrees OrdinaryThrough1728.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1696 : HardPlateauRange 1696 1728 :=
  HardPlateauRange.of_check (first:=1696) (last:=1728) (length:=32)
    (leftWords:=OrdinaryThrough1728.words32) (rightWords:=OrdinaryThrough1728.output)
    (packedHardScan_sound (first:=1664) (length:=32) OrdinaryThrough1664.agrees OrdinaryThrough1728.hardPrefix32) (OrdinaryThrough1728.agrees) (by decide) (by decide +kernel)

private theorem plateau1728 : HardPlateauRange 1728 1760 :=
  HardPlateauRange.of_check (first:=1728) (last:=1760) (length:=32)
    (leftWords:=OrdinaryThrough1728.output) (rightWords:=OrdinaryThrough1792.words32)
    (OrdinaryThrough1728.agrees) (packedHardScan_sound (first:=1728) (length:=32) OrdinaryThrough1728.agrees OrdinaryThrough1792.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1760 : HardPlateauRange 1760 1792 :=
  HardPlateauRange.of_check (first:=1760) (last:=1792) (length:=32)
    (leftWords:=OrdinaryThrough1792.words32) (rightWords:=OrdinaryThrough1792.output)
    (packedHardScan_sound (first:=1728) (length:=32) OrdinaryThrough1728.agrees OrdinaryThrough1792.hardPrefix32) (OrdinaryThrough1792.agrees) (by decide) (by decide +kernel)

private theorem plateau1792 : HardPlateauRange 1792 1824 :=
  HardPlateauRange.of_check (first:=1792) (last:=1824) (length:=32)
    (leftWords:=OrdinaryThrough1792.output) (rightWords:=OrdinaryThrough1856.words32)
    (OrdinaryThrough1792.agrees) (packedHardScan_sound (first:=1792) (length:=32) OrdinaryThrough1792.agrees OrdinaryThrough1856.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1824 : HardPlateauRange 1824 1856 :=
  HardPlateauRange.of_check (first:=1824) (last:=1856) (length:=32)
    (leftWords:=OrdinaryThrough1856.words32) (rightWords:=OrdinaryThrough1856.output)
    (packedHardScan_sound (first:=1792) (length:=32) OrdinaryThrough1792.agrees OrdinaryThrough1856.hardPrefix32) (OrdinaryThrough1856.agrees) (by decide) (by decide +kernel)

private theorem plateau1856 : HardPlateauRange 1856 1888 :=
  HardPlateauRange.of_check (first:=1856) (last:=1888) (length:=32)
    (leftWords:=OrdinaryThrough1856.output) (rightWords:=OrdinaryThrough1920.words32)
    (OrdinaryThrough1856.agrees) (packedHardScan_sound (first:=1856) (length:=32) OrdinaryThrough1856.agrees OrdinaryThrough1920.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1888 : HardPlateauRange 1888 1920 :=
  HardPlateauRange.of_check (first:=1888) (last:=1920) (length:=32)
    (leftWords:=OrdinaryThrough1920.words32) (rightWords:=OrdinaryThrough1920.output)
    (packedHardScan_sound (first:=1856) (length:=32) OrdinaryThrough1856.agrees OrdinaryThrough1920.hardPrefix32) (OrdinaryThrough1920.agrees) (by decide) (by decide +kernel)

private theorem plateau1920 : HardPlateauRange 1920 1952 :=
  HardPlateauRange.of_check (first:=1920) (last:=1952) (length:=32)
    (leftWords:=OrdinaryThrough1920.output) (rightWords:=OrdinaryThrough1984.words32)
    (OrdinaryThrough1920.agrees) (packedHardScan_sound (first:=1920) (length:=32) OrdinaryThrough1920.agrees OrdinaryThrough1984.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau1952 : HardPlateauRange 1952 1984 :=
  HardPlateauRange.of_check (first:=1952) (last:=1984) (length:=32)
    (leftWords:=OrdinaryThrough1984.words32) (rightWords:=OrdinaryThrough1984.output)
    (packedHardScan_sound (first:=1920) (length:=32) OrdinaryThrough1920.agrees OrdinaryThrough1984.hardPrefix32) (OrdinaryThrough1984.agrees) (by decide) (by decide +kernel)

private theorem plateau1984 : HardPlateauRange 1984 2016 :=
  HardPlateauRange.of_check (first:=1984) (last:=2016) (length:=32)
    (leftWords:=OrdinaryThrough1984.output) (rightWords:=OrdinaryThrough2048.words32)
    (OrdinaryThrough1984.agrees) (packedHardScan_sound (first:=1984) (length:=32) OrdinaryThrough1984.agrees OrdinaryThrough2048.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau2016 : HardPlateauRange 2016 2048 :=
  HardPlateauRange.of_check (first:=2016) (last:=2048) (length:=32)
    (leftWords:=OrdinaryThrough2048.words32) (rightWords:=OrdinaryThrough2048.output)
    (packedHardScan_sound (first:=1984) (length:=32) OrdinaryThrough1984.agrees OrdinaryThrough2048.hardPrefix32) (OrdinaryThrough2048.agrees) (by decide) (by decide +kernel)

private theorem plateau2048 : HardPlateauRange 2048 2080 :=
  HardPlateauRange.of_check (first:=2048) (last:=2080) (length:=32)
    (leftWords:=OrdinaryThrough2048.output) (rightWords:=OrdinaryThrough2112.words32)
    (OrdinaryThrough2048.agrees) (packedHardScan_sound (first:=2048) (length:=32) OrdinaryThrough2048.agrees OrdinaryThrough2112.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau2080 : HardPlateauRange 2080 2112 :=
  HardPlateauRange.of_check (first:=2080) (last:=2112) (length:=32)
    (leftWords:=OrdinaryThrough2112.words32) (rightWords:=OrdinaryThrough2112.output)
    (packedHardScan_sound (first:=2048) (length:=32) OrdinaryThrough2048.agrees OrdinaryThrough2112.hardPrefix32) (OrdinaryThrough2112.agrees) (by decide) (by decide +kernel)

private theorem plateau2112 : HardPlateauRange 2112 2144 :=
  HardPlateauRange.of_check (first:=2112) (last:=2144) (length:=32)
    (leftWords:=OrdinaryThrough2112.output) (rightWords:=OrdinaryThrough2176.words32)
    (OrdinaryThrough2112.agrees) (packedHardScan_sound (first:=2112) (length:=32) OrdinaryThrough2112.agrees OrdinaryThrough2176.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau2144 : HardPlateauRange 2144 2176 :=
  HardPlateauRange.of_check (first:=2144) (last:=2176) (length:=32)
    (leftWords:=OrdinaryThrough2176.words32) (rightWords:=OrdinaryThrough2176.output)
    (packedHardScan_sound (first:=2112) (length:=32) OrdinaryThrough2112.agrees OrdinaryThrough2176.hardPrefix32) (OrdinaryThrough2176.agrees) (by decide) (by decide +kernel)

private theorem plateau2176 : HardPlateauRange 2176 2208 :=
  HardPlateauRange.of_check (first:=2176) (last:=2208) (length:=32)
    (leftWords:=OrdinaryThrough2176.output) (rightWords:=OrdinaryThrough2240.words32)
    (OrdinaryThrough2176.agrees) (packedHardScan_sound (first:=2176) (length:=32) OrdinaryThrough2176.agrees OrdinaryThrough2240.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau2208 : HardPlateauRange 2208 2240 :=
  HardPlateauRange.of_check (first:=2208) (last:=2240) (length:=32)
    (leftWords:=OrdinaryThrough2240.words32) (rightWords:=OrdinaryThrough2240.output)
    (packedHardScan_sound (first:=2176) (length:=32) OrdinaryThrough2176.agrees OrdinaryThrough2240.hardPrefix32) (OrdinaryThrough2240.agrees) (by decide) (by decide +kernel)

private theorem plateau2240 : HardPlateauRange 2240 2272 :=
  HardPlateauRange.of_check (first:=2240) (last:=2272) (length:=32)
    (leftWords:=OrdinaryThrough2240.output) (rightWords:=OrdinaryThrough2304.words32)
    (OrdinaryThrough2240.agrees) (packedHardScan_sound (first:=2240) (length:=32) OrdinaryThrough2240.agrees OrdinaryThrough2304.hardPrefix32) (by decide) (by decide +kernel)

private theorem plateau2272 : HardPlateauRange 2272 2304 :=
  HardPlateauRange.of_check (first:=2272) (last:=2304) (length:=32)
    (leftWords:=OrdinaryThrough2304.words32) (rightWords:=OrdinaryThrough2304.output)
    (packedHardScan_sound (first:=2240) (length:=32) OrdinaryThrough2240.agrees OrdinaryThrough2304.hardPrefix32) (OrdinaryThrough2304.agrees) (by decide) (by decide +kernel)

private theorem plateau2304 : HardPlateauRange 2304 2336 :=
  HardPlateauRange.of_check (first:=2304) (last:=2336) (length:=32)
    (leftWords:=OrdinaryThrough2304.output) (rightWords:=OrdinaryThrough2336.output)
    (OrdinaryThrough2304.agrees) (OrdinaryThrough2336.agrees) (by decide) (by decide +kernel)

private theorem plateau2336 : HardPlateauRange 2336 2337 :=
  HardPlateauRange.of_check (first:=2336) (last:=2336) (length:=1)
    (leftWords:=OrdinaryThrough2336.output) (rightWords:=OrdinaryThrough2336.output)
    (OrdinaryThrough2336.agrees) (OrdinaryThrough2336.agrees) (by decide) (by decide +kernel)

theorem plateau256To2337 : HardPlateauRange 256 2337 :=
  ((((((plateau256).append (plateau288)).append ((plateau320).append (plateau352))).append (((plateau384).append (plateau416)).append ((plateau448).append (plateau480)))).append ((((plateau512).append (plateau544)).append ((plateau576).append (plateau608))).append (((plateau640).append (plateau672)).append ((plateau704).append (plateau736))))).append (((((plateau768).append (plateau800)).append ((plateau832).append (plateau864))).append (((plateau896).append (plateau928)).append ((plateau960).append (plateau992)))).append ((((plateau1024).append (plateau1056)).append ((plateau1088).append (plateau1120))).append (((plateau1152).append (plateau1184)).append ((plateau1216).append ((plateau1248).append (plateau1280))))))).append ((((((plateau1312).append (plateau1344)).append ((plateau1376).append (plateau1408))).append (((plateau1440).append (plateau1472)).append ((plateau1504).append (plateau1536)))).append ((((plateau1568).append (plateau1600)).append ((plateau1632).append (plateau1664))).append (((plateau1696).append (plateau1728)).append ((plateau1760).append (plateau1792))))).append (((((plateau1824).append (plateau1856)).append ((plateau1888).append (plateau1920))).append (((plateau1952).append (plateau1984)).append ((plateau2016).append (plateau2048)))).append ((((plateau2080).append (plateau2112)).append ((plateau2144).append (plateau2176))).append (((plateau2208).append (plateau2240)).append ((plateau2272).append ((plateau2304).append (plateau2336)))))))

theorem stockTailHardReadoutsPlateau : TailHardReadouts :=
  tailHardReadouts_of_plateaux plateau256To2337

#print axioms stockTailHardReadoutsPlateau

end OppermannP2.HalfTerminalQuadratic.ExtendedCover.Stock64
