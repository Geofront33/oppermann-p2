import NoPsiA8Replay.Checkpoint1440
import OppermannP2.Analytic.HighMarkedHarmonicNoPsiReadout
import LegendreP2.ProofNumeral

namespace OppermannP2.HighMarkedHarmonicNoPsi

open Finset LegendreP2
open Rosser.Groups.VectorWords (Words)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
set_option Elab.async false

open Lean Elab Term in
elab "provedA8Snapshot%" : term => do
  let declaration ← getConstInfo ``TailA8Repriced.NoFinitePsi.checkpoint1440
  let some (_, _, rhs) := declaration.type.eq?
    | throwError "expected a proof of the score-1440 checkpoint equality"
  return rhs.appArg!

def snapshot : Words := provedA8Snapshot%

theorem snapshot_checked : TailA8Repriced.NoFinitePsi.run 1440 = some snapshot :=
  TailA8Repriced.NoFinitePsi.checkpoint1440

open Lean Elab Term in
elab "provedA8Upper%" : term => do
  let declaration ← getConstInfo ``snapshot
  let some lane := LegendreP2.ProofNumeral.read? declaration.value!.getAppArgs[1]!
    | throwError "expected the literal upper checkpoint lane"
  return mkRawNatLit lane

private def flatUpper : ℕ := provedA8Upper%

private theorem upper_eq : snapshot.side true = flatUpper := rfl

private theorem row0 :
    checkedRowSum flatUpper 359 32 = 597289390912 := by decide +kernel

private theorem prefix32 : checkedRowSum flatUpper 359 32 = 597289390912 := row0

private theorem row32 :
    checkedRowSum flatUpper 391 32 = 538194548879 := by decide +kernel

private theorem prefix64 :
    checkedRowSum flatUpper 359 64 = 1135483939791 :=
  checkedRowSum_append_eq snapshot upper_eq 359 32 32 597289390912 538194548879 1135483939791
    prefix32 row32 (by decide)

private theorem row64 :
    checkedRowSum flatUpper 423 32 = 487756952535 := by decide +kernel

private theorem prefix96 :
    checkedRowSum flatUpper 359 96 = 1623240892326 :=
  checkedRowSum_append_eq snapshot upper_eq 359 64 32 1135483939791 487756952535 1623240892326
    prefix64 row64 (by decide)

private theorem row96 :
    checkedRowSum flatUpper 455 32 = 444206327008 := by decide +kernel

private theorem prefix128 :
    checkedRowSum flatUpper 359 128 = 2067447219334 :=
  checkedRowSum_append_eq snapshot upper_eq 359 96 32 1623240892326 444206327008 2067447219334
    prefix96 row96 (by decide)

private theorem row128 :
    checkedRowSum flatUpper 487 32 = 406217896933 := by decide +kernel

private theorem prefix160 :
    checkedRowSum flatUpper 359 160 = 2473665116267 :=
  checkedRowSum_append_eq snapshot upper_eq 359 128 32 2067447219334 406217896933 2473665116267
    prefix128 row128 (by decide)

private theorem row160 :
    checkedRowSum flatUpper 519 32 = 372818458413 := by decide +kernel

private theorem prefix192 :
    checkedRowSum flatUpper 359 192 = 2846483574680 :=
  checkedRowSum_append_eq snapshot upper_eq 359 160 32 2473665116267 372818458413 2846483574680
    prefix160 row160 (by decide)

private theorem row192 :
    checkedRowSum flatUpper 551 32 = 343235208333 := by decide +kernel

private theorem prefix224 :
    checkedRowSum flatUpper 359 224 = 3189718783013 :=
  checkedRowSum_append_eq snapshot upper_eq 359 192 32 2846483574680 343235208333 3189718783013
    prefix192 row192 (by decide)

private theorem row224 :
    checkedRowSum flatUpper 583 32 = 317475720987 := by decide +kernel

private theorem prefix256 :
    checkedRowSum flatUpper 359 256 = 3507194504000 :=
  checkedRowSum_append_eq snapshot upper_eq 359 224 32 3189718783013 317475720987 3507194504000
    prefix224 row224 (by decide)

private theorem row256 :
    checkedRowSum flatUpper 615 32 = 294895224845 := by decide +kernel

private theorem prefix288 :
    checkedRowSum flatUpper 359 288 = 3802089728845 :=
  checkedRowSum_append_eq snapshot upper_eq 359 256 32 3507194504000 294895224845 3802089728845
    prefix256 row256 (by decide)

private theorem row288 :
    checkedRowSum flatUpper 647 32 = 274831472243 := by decide +kernel

private theorem prefix320 :
    checkedRowSum flatUpper 359 320 = 4076921201088 :=
  checkedRowSum_append_eq snapshot upper_eq 359 288 32 3802089728845 274831472243 4076921201088
    prefix288 row288 (by decide)

private theorem row320 :
    checkedRowSum flatUpper 679 32 = 256993637581 := by decide +kernel

private theorem prefix352 :
    checkedRowSum flatUpper 359 352 = 4333914838669 :=
  checkedRowSum_append_eq snapshot upper_eq 359 320 32 4076921201088 256993637581 4333914838669
    prefix320 row320 (by decide)

private theorem row352 :
    checkedRowSum flatUpper 711 32 = 241147538411 := by decide +kernel

private theorem prefix384 :
    checkedRowSum flatUpper 359 384 = 4575062377080 :=
  checkedRowSum_append_eq snapshot upper_eq 359 352 32 4333914838669 241147538411 4575062377080
    prefix352 row352 (by decide)

private theorem row384 :
    checkedRowSum flatUpper 743 32 = 227143716484 := by decide +kernel

private theorem prefix416 :
    checkedRowSum flatUpper 359 416 = 4802206093564 :=
  checkedRowSum_append_eq snapshot upper_eq 359 384 32 4575062377080 227143716484 4802206093564
    prefix384 row384 (by decide)

private theorem row416 :
    checkedRowSum flatUpper 775 32 = 214829270028 := by decide +kernel

private theorem prefix448 :
    checkedRowSum flatUpper 359 448 = 5017035363592 :=
  checkedRowSum_append_eq snapshot upper_eq 359 416 32 4802206093564 214829270028 5017035363592
    prefix416 row416 (by decide)

private theorem row448 :
    checkedRowSum flatUpper 807 32 = 204147291387 := by decide +kernel

private theorem prefix480 :
    checkedRowSum flatUpper 359 480 = 5221182654979 :=
  checkedRowSum_append_eq snapshot upper_eq 359 448 32 5017035363592 204147291387 5221182654979
    prefix448 row448 (by decide)

private theorem row480 :
    checkedRowSum flatUpper 839 32 = 195036376987 := by decide +kernel

private theorem prefix512 :
    checkedRowSum flatUpper 359 512 = 5416219031966 :=
  checkedRowSum_append_eq snapshot upper_eq 359 480 32 5221182654979 195036376987 5416219031966
    prefix480 row480 (by decide)

private theorem row512 :
    checkedRowSum flatUpper 871 32 = 187477708496 := by decide +kernel

private theorem prefix544 :
    checkedRowSum flatUpper 359 544 = 5603696740462 :=
  checkedRowSum_append_eq snapshot upper_eq 359 512 32 5416219031966 187477708496 5603696740462
    prefix512 row512 (by decide)

private theorem row544 :
    checkedRowSum flatUpper 903 32 = 181002149460 := by decide +kernel

private theorem prefix576 :
    checkedRowSum flatUpper 359 576 = 5784698889922 :=
  checkedRowSum_append_eq snapshot upper_eq 359 544 32 5603696740462 181002149460 5784698889922
    prefix544 row544 (by decide)

private theorem row576 :
    checkedRowSum flatUpper 935 32 = 175013191317 := by decide +kernel

private theorem prefix608 :
    checkedRowSum flatUpper 359 608 = 5959712081239 :=
  checkedRowSum_append_eq snapshot upper_eq 359 576 32 5784698889922 175013191317 5959712081239
    prefix576 row576 (by decide)

private theorem row608 :
    checkedRowSum flatUpper 967 32 = 168983097386 := by decide +kernel

private theorem prefix640 :
    checkedRowSum flatUpper 359 640 = 6128695178625 :=
  checkedRowSum_append_eq snapshot upper_eq 359 608 32 5959712081239 168983097386 6128695178625
    prefix608 row608 (by decide)

private theorem row640 :
    checkedRowSum flatUpper 999 32 = 161428401695 := by decide +kernel

private theorem prefix672 :
    checkedRowSum flatUpper 359 672 = 6290123580320 :=
  checkedRowSum_append_eq snapshot upper_eq 359 640 32 6128695178625 161428401695 6290123580320
    prefix640 row640 (by decide)

private theorem row672 :
    checkedRowSum flatUpper 1031 32 = 154028490605 := by decide +kernel

private theorem prefix704 :
    checkedRowSum flatUpper 359 704 = 6444152070925 :=
  checkedRowSum_append_eq snapshot upper_eq 359 672 32 6290123580320 154028490605 6444152070925
    prefix672 row672 (by decide)

private theorem row704 :
    checkedRowSum flatUpper 1063 32 = 146898106167 := by decide +kernel

private theorem prefix736 :
    checkedRowSum flatUpper 359 736 = 6591050177092 :=
  checkedRowSum_append_eq snapshot upper_eq 359 704 32 6444152070925 146898106167 6591050177092
    prefix704 row704 (by decide)

private theorem row736 :
    checkedRowSum flatUpper 1095 32 = 140067223909 := by decide +kernel

private theorem prefix768 :
    checkedRowSum flatUpper 359 768 = 6731117401001 :=
  checkedRowSum_append_eq snapshot upper_eq 359 736 32 6591050177092 140067223909 6731117401001
    prefix736 row736 (by decide)

private theorem row768 :
    checkedRowSum flatUpper 1127 32 = 133453712870 := by decide +kernel

private theorem prefix800 :
    checkedRowSum flatUpper 359 800 = 6864571113871 :=
  checkedRowSum_append_eq snapshot upper_eq 359 768 32 6731117401001 133453712870 6864571113871
    prefix768 row768 (by decide)

private theorem row800 :
    checkedRowSum flatUpper 1159 32 = 127015283584 := by decide +kernel

private theorem prefix832 :
    checkedRowSum flatUpper 359 832 = 6991586397455 :=
  checkedRowSum_append_eq snapshot upper_eq 359 800 32 6864571113871 127015283584 6991586397455
    prefix800 row800 (by decide)

private theorem row832 :
    checkedRowSum flatUpper 1191 32 = 120745973845 := by decide +kernel

private theorem prefix864 :
    checkedRowSum flatUpper 359 864 = 7112332371300 :=
  checkedRowSum_append_eq snapshot upper_eq 359 832 32 6991586397455 120745973845 7112332371300
    prefix832 row832 (by decide)

private theorem row864 :
    checkedRowSum flatUpper 1223 32 = 114624748751 := by decide +kernel

private theorem prefix896 :
    checkedRowSum flatUpper 359 896 = 7226957120051 :=
  checkedRowSum_append_eq snapshot upper_eq 359 864 32 7112332371300 114624748751 7226957120051
    prefix864 row864 (by decide)

private theorem row896 :
    checkedRowSum flatUpper 1255 32 = 109562200335 := by decide +kernel

private theorem prefix928 :
    checkedRowSum flatUpper 359 928 = 7336519320386 :=
  checkedRowSum_append_eq snapshot upper_eq 359 896 32 7226957120051 109562200335 7336519320386
    prefix896 row896 (by decide)

private theorem row928 :
    checkedRowSum flatUpper 1287 32 = 106881325442 := by decide +kernel

private theorem prefix960 :
    checkedRowSum flatUpper 359 960 = 7443400645828 :=
  checkedRowSum_append_eq snapshot upper_eq 359 928 32 7336519320386 106881325442 7443400645828
    prefix928 row928 (by decide)

private theorem row960 :
    checkedRowSum flatUpper 1319 32 = 102428507842 := by decide +kernel

private theorem prefix992 :
    checkedRowSum flatUpper 359 992 = 7545829153670 :=
  checkedRowSum_append_eq snapshot upper_eq 359 960 32 7443400645828 102428507842 7545829153670
    prefix960 row960 (by decide)

private theorem row992 :
    checkedRowSum flatUpper 1351 32 = 94977349701 := by decide +kernel

private theorem prefix1024 :
    checkedRowSum flatUpper 359 1024 = 7640806503371 :=
  checkedRowSum_append_eq snapshot upper_eq 359 992 32 7545829153670 94977349701 7640806503371
    prefix992 row992 (by decide)

private theorem row1024 :
    checkedRowSum flatUpper 1383 32 = 87583452320 := by decide +kernel

private theorem prefix1056 :
    checkedRowSum flatUpper 359 1056 = 7728389955691 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1024 32 7640806503371 87583452320 7728389955691
    prefix1024 row1024 (by decide)

private theorem row1056 :
    checkedRowSum flatUpper 1415 32 = 80246095151 := by decide +kernel

private theorem prefix1088 :
    checkedRowSum flatUpper 359 1088 = 7808636050842 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1056 32 7728389955691 80246095151 7808636050842
    prefix1056 row1056 (by decide)

private theorem row1088 :
    checkedRowSum flatUpper 1447 32 = 73364672978 := by decide +kernel

private theorem prefix1120 :
    checkedRowSum flatUpper 359 1120 = 7882000723820 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1088 32 7808636050842 73364672978 7882000723820
    prefix1088 row1088 (by decide)

private theorem row1120 :
    checkedRowSum flatUpper 1479 32 = 70788966209 := by decide +kernel

private theorem prefix1152 :
    checkedRowSum flatUpper 359 1152 = 7952789690029 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1120 32 7882000723820 70788966209 7952789690029
    prefix1120 row1120 (by decide)

private theorem row1152 :
    checkedRowSum flatUpper 1511 32 = 69530902466 := by decide +kernel

private theorem prefix1184 :
    checkedRowSum flatUpper 359 1184 = 8022320592495 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1152 32 7952789690029 69530902466 8022320592495
    prefix1152 row1152 (by decide)

private theorem row1184 :
    checkedRowSum flatUpper 1543 32 = 68374634443 := by decide +kernel

private theorem prefix1216 :
    checkedRowSum flatUpper 359 1216 = 8090695226938 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1184 32 8022320592495 68374634443 8090695226938
    prefix1184 row1184 (by decide)

private theorem row1216 :
    checkedRowSum flatUpper 1575 32 = 67320033413 := by decide +kernel

private theorem prefix1248 :
    checkedRowSum flatUpper 359 1248 = 8158015260351 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1216 32 8090695226938 67320033413 8158015260351
    prefix1216 row1216 (by decide)

private theorem row1248 :
    checkedRowSum flatUpper 1607 32 = 66396072526 := by decide +kernel

private theorem prefix1280 :
    checkedRowSum flatUpper 359 1280 = 8224411332877 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1248 32 8158015260351 66396072526 8224411332877
    prefix1248 row1248 (by decide)

private theorem row1280 :
    checkedRowSum flatUpper 1639 32 = 65641014572 := by decide +kernel

private theorem prefix1312 :
    checkedRowSum flatUpper 359 1312 = 8290052347449 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1280 32 8224411332877 65641014572 8290052347449
    prefix1280 row1280 (by decide)

private theorem row1312 :
    checkedRowSum flatUpper 1671 32 = 65106415966 := by decide +kernel

private theorem prefix1344 :
    checkedRowSum flatUpper 359 1344 = 8355158763415 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1312 32 8290052347449 65106415966 8355158763415
    prefix1312 row1312 (by decide)

private theorem row1344 :
    checkedRowSum flatUpper 1703 32 = 64687485669 := by decide +kernel

private theorem prefix1376 :
    checkedRowSum flatUpper 359 1376 = 8419846249084 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1344 32 8355158763415 64687485669 8419846249084
    prefix1344 row1344 (by decide)

private theorem row1376 :
    checkedRowSum flatUpper 1735 10 = 19975571614 := by decide +kernel

private theorem prefix1386 :
    checkedRowSum flatUpper 359 1386 = 8439821820698 :=
  checkedRowSum_append_eq snapshot upper_eq 359 1376 10 8419846249084 19975571614 8439821820698
    prefix1376 row1376 (by decide)

theorem exact_total :
    (∑ i ∈ Ico 359 1745, mainWord snapshot i) = 8439821820698 :=
  (checkedRowSum_eq snapshot upper_eq 359 1386).symm.trans prefix1386

#print axioms snapshot_checked
#print axioms exact_total

end OppermannP2.HighMarkedHarmonicNoPsi
