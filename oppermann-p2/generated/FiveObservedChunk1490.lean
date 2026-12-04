import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1444
import Through1446
import Through1448
import Through1450
import Through1452
import Through1454
import Through1456
import Through1458
import Through1460
import Through1462
import Through1464
import Through1466
import Through1468
import Through1470
import Through1472
import Through1474
import Through1476
import Through1478
import Through1480
import Through1482
import Through1484
import Through1486
import Through1488
import Through1490
import Through8
import BankObserved1456

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1490

private noncomputable def Through1444Caps : ℕ → Limits
  | 1442 => FivePackedReplay.Through1444.caps1442
  | 1443 => FivePackedReplay.Through1444.caps1443
  | _ => ⟨0, 0⟩

private theorem Through1444Agreement (i : ℕ) (lower : 1442 ≤ i) (upper : i < 1444) :
    FivePackedReplay.Through1444.observe i = (Through1444Caps i).check := by
  have whereAt : i = 1442 ∨ i = 1443 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1444Segment : ObservedSegment Through1444Caps 1442 1444 FivePackedReplay.Through1444.initial FivePackedReplay.Through1444.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1444.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1444.replay Through1444Agreement

private noncomputable def Through1446Caps : ℕ → Limits
  | 1444 => FivePackedReplay.Through1446.caps1444
  | 1445 => FivePackedReplay.Through1446.caps1445
  | _ => ⟨0, 0⟩

private theorem Through1446Agreement (i : ℕ) (lower : 1444 ≤ i) (upper : i < 1446) :
    FivePackedReplay.Through1446.observe i = (Through1446Caps i).check := by
  have whereAt : i = 1444 ∨ i = 1445 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1446Segment : ObservedSegment Through1446Caps 1444 1446 FivePackedReplay.Through1446.initial FivePackedReplay.Through1446.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1446.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1446.replay Through1446Agreement

private noncomputable def Through1448Caps : ℕ → Limits
  | 1446 => FivePackedReplay.Through1448.caps1446
  | 1447 => FivePackedReplay.Through1448.caps1447
  | _ => ⟨0, 0⟩

private theorem Through1448Agreement (i : ℕ) (lower : 1446 ≤ i) (upper : i < 1448) :
    FivePackedReplay.Through1448.observe i = (Through1448Caps i).check := by
  have whereAt : i = 1446 ∨ i = 1447 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1448Segment : ObservedSegment Through1448Caps 1446 1448 FivePackedReplay.Through1448.initial FivePackedReplay.Through1448.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1448.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1448.replay Through1448Agreement

private noncomputable def Through1450Caps : ℕ → Limits
  | 1448 => FivePackedReplay.Through1450.caps1448
  | 1449 => FivePackedReplay.Through1450.caps1449
  | _ => ⟨0, 0⟩

private theorem Through1450Agreement (i : ℕ) (lower : 1448 ≤ i) (upper : i < 1450) :
    FivePackedReplay.Through1450.observe i = (Through1450Caps i).check := by
  have whereAt : i = 1448 ∨ i = 1449 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1450Segment : ObservedSegment Through1450Caps 1448 1450 FivePackedReplay.Through1450.initial FivePackedReplay.Through1450.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1450.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1450.replay Through1450Agreement

private noncomputable def Through1452Caps : ℕ → Limits
  | 1450 => FivePackedReplay.Through1452.caps1450
  | 1451 => FivePackedReplay.Through1452.caps1451
  | _ => ⟨0, 0⟩

private theorem Through1452Agreement (i : ℕ) (lower : 1450 ≤ i) (upper : i < 1452) :
    FivePackedReplay.Through1452.observe i = (Through1452Caps i).check := by
  have whereAt : i = 1450 ∨ i = 1451 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1452Segment : ObservedSegment Through1452Caps 1450 1452 FivePackedReplay.Through1452.initial FivePackedReplay.Through1452.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1452.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1452.replay Through1452Agreement

private noncomputable def Through1454Caps : ℕ → Limits
  | 1452 => FivePackedReplay.Through1454.caps1452
  | 1453 => FivePackedReplay.Through1454.caps1453
  | _ => ⟨0, 0⟩

private theorem Through1454Agreement (i : ℕ) (lower : 1452 ≤ i) (upper : i < 1454) :
    FivePackedReplay.Through1454.observe i = (Through1454Caps i).check := by
  have whereAt : i = 1452 ∨ i = 1453 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1454Segment : ObservedSegment Through1454Caps 1452 1454 FivePackedReplay.Through1454.initial FivePackedReplay.Through1454.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1454.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1454.replay Through1454Agreement

private theorem Through1456Segment : ObservedSegment LimitArchive.limits 1454 1456 FivePackedReplay.Through1456.initial FivePackedReplay.Through1456.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1456.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1456.replay BankObserved1456.agreement

private noncomputable def Through1458Caps : ℕ → Limits
  | 1456 => FivePackedReplay.Through1458.caps1456
  | 1457 => FivePackedReplay.Through1458.caps1457
  | _ => ⟨0, 0⟩

private theorem Through1458Agreement (i : ℕ) (lower : 1456 ≤ i) (upper : i < 1458) :
    FivePackedReplay.Through1458.observe i = (Through1458Caps i).check := by
  have whereAt : i = 1456 ∨ i = 1457 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1458Segment : ObservedSegment Through1458Caps 1456 1458 FivePackedReplay.Through1458.initial FivePackedReplay.Through1458.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1458.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1458.replay Through1458Agreement

private noncomputable def Through1460Caps : ℕ → Limits
  | 1458 => FivePackedReplay.Through1460.caps1458
  | 1459 => FivePackedReplay.Through1460.caps1459
  | _ => ⟨0, 0⟩

private theorem Through1460Agreement (i : ℕ) (lower : 1458 ≤ i) (upper : i < 1460) :
    FivePackedReplay.Through1460.observe i = (Through1460Caps i).check := by
  have whereAt : i = 1458 ∨ i = 1459 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1460Segment : ObservedSegment Through1460Caps 1458 1460 FivePackedReplay.Through1460.initial FivePackedReplay.Through1460.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1460.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1460.replay Through1460Agreement

private noncomputable def Through1462Caps : ℕ → Limits
  | 1460 => FivePackedReplay.Through1462.caps1460
  | 1461 => FivePackedReplay.Through1462.caps1461
  | _ => ⟨0, 0⟩

private theorem Through1462Agreement (i : ℕ) (lower : 1460 ≤ i) (upper : i < 1462) :
    FivePackedReplay.Through1462.observe i = (Through1462Caps i).check := by
  have whereAt : i = 1460 ∨ i = 1461 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1462Segment : ObservedSegment Through1462Caps 1460 1462 FivePackedReplay.Through1462.initial FivePackedReplay.Through1462.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1462.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1462.replay Through1462Agreement

private noncomputable def Through1464Caps : ℕ → Limits
  | 1462 => FivePackedReplay.Through1464.caps1462
  | 1463 => FivePackedReplay.Through1464.caps1463
  | _ => ⟨0, 0⟩

private theorem Through1464Agreement (i : ℕ) (lower : 1462 ≤ i) (upper : i < 1464) :
    FivePackedReplay.Through1464.observe i = (Through1464Caps i).check := by
  have whereAt : i = 1462 ∨ i = 1463 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1464Segment : ObservedSegment Through1464Caps 1462 1464 FivePackedReplay.Through1464.initial FivePackedReplay.Through1464.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1464.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1464.replay Through1464Agreement

private noncomputable def Through1466Caps : ℕ → Limits
  | 1464 => FivePackedReplay.Through1466.caps1464
  | 1465 => FivePackedReplay.Through1466.caps1465
  | _ => ⟨0, 0⟩

private theorem Through1466Agreement (i : ℕ) (lower : 1464 ≤ i) (upper : i < 1466) :
    FivePackedReplay.Through1466.observe i = (Through1466Caps i).check := by
  have whereAt : i = 1464 ∨ i = 1465 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1466Segment : ObservedSegment Through1466Caps 1464 1466 FivePackedReplay.Through1466.initial FivePackedReplay.Through1466.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1466.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1466.replay Through1466Agreement

private noncomputable def Through1468Caps : ℕ → Limits
  | 1466 => FivePackedReplay.Through1468.caps1466
  | 1467 => FivePackedReplay.Through1468.caps1467
  | _ => ⟨0, 0⟩

private theorem Through1468Agreement (i : ℕ) (lower : 1466 ≤ i) (upper : i < 1468) :
    FivePackedReplay.Through1468.observe i = (Through1468Caps i).check := by
  have whereAt : i = 1466 ∨ i = 1467 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1468Segment : ObservedSegment Through1468Caps 1466 1468 FivePackedReplay.Through1468.initial FivePackedReplay.Through1468.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1468.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1468.replay Through1468Agreement

private noncomputable def Through1470Caps : ℕ → Limits
  | 1468 => FivePackedReplay.Through1470.caps1468
  | 1469 => FivePackedReplay.Through1470.caps1469
  | _ => ⟨0, 0⟩

private theorem Through1470Agreement (i : ℕ) (lower : 1468 ≤ i) (upper : i < 1470) :
    FivePackedReplay.Through1470.observe i = (Through1470Caps i).check := by
  have whereAt : i = 1468 ∨ i = 1469 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1470Segment : ObservedSegment Through1470Caps 1468 1470 FivePackedReplay.Through1470.initial FivePackedReplay.Through1470.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1470.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1470.replay Through1470Agreement

private noncomputable def Through1472Caps : ℕ → Limits
  | 1470 => FivePackedReplay.Through1472.caps1470
  | 1471 => FivePackedReplay.Through1472.caps1471
  | _ => ⟨0, 0⟩

private theorem Through1472Agreement (i : ℕ) (lower : 1470 ≤ i) (upper : i < 1472) :
    FivePackedReplay.Through1472.observe i = (Through1472Caps i).check := by
  have whereAt : i = 1470 ∨ i = 1471 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1472Segment : ObservedSegment Through1472Caps 1470 1472 FivePackedReplay.Through1472.initial FivePackedReplay.Through1472.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1472.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1472.replay Through1472Agreement

private noncomputable def Through1474Caps : ℕ → Limits
  | 1472 => FivePackedReplay.Through1474.caps1472
  | 1473 => FivePackedReplay.Through1474.caps1473
  | _ => ⟨0, 0⟩

private theorem Through1474Agreement (i : ℕ) (lower : 1472 ≤ i) (upper : i < 1474) :
    FivePackedReplay.Through1474.observe i = (Through1474Caps i).check := by
  have whereAt : i = 1472 ∨ i = 1473 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1474Segment : ObservedSegment Through1474Caps 1472 1474 FivePackedReplay.Through1474.initial FivePackedReplay.Through1474.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1474.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1474.replay Through1474Agreement

private noncomputable def Through1476Caps : ℕ → Limits
  | 1474 => FivePackedReplay.Through1476.caps1474
  | 1475 => FivePackedReplay.Through1476.caps1475
  | _ => ⟨0, 0⟩

private theorem Through1476Agreement (i : ℕ) (lower : 1474 ≤ i) (upper : i < 1476) :
    FivePackedReplay.Through1476.observe i = (Through1476Caps i).check := by
  have whereAt : i = 1474 ∨ i = 1475 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1476Segment : ObservedSegment Through1476Caps 1474 1476 FivePackedReplay.Through1476.initial FivePackedReplay.Through1476.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1476.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1476.replay Through1476Agreement

private noncomputable def Through1478Caps : ℕ → Limits
  | 1476 => FivePackedReplay.Through1478.caps1476
  | 1477 => FivePackedReplay.Through1478.caps1477
  | _ => ⟨0, 0⟩

private theorem Through1478Agreement (i : ℕ) (lower : 1476 ≤ i) (upper : i < 1478) :
    FivePackedReplay.Through1478.observe i = (Through1478Caps i).check := by
  have whereAt : i = 1476 ∨ i = 1477 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1478Segment : ObservedSegment Through1478Caps 1476 1478 FivePackedReplay.Through1478.initial FivePackedReplay.Through1478.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1478.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1478.replay Through1478Agreement

private noncomputable def Through1480Caps : ℕ → Limits
  | 1478 => FivePackedReplay.Through1480.caps1478
  | 1479 => FivePackedReplay.Through1480.caps1479
  | _ => ⟨0, 0⟩

private theorem Through1480Agreement (i : ℕ) (lower : 1478 ≤ i) (upper : i < 1480) :
    FivePackedReplay.Through1480.observe i = (Through1480Caps i).check := by
  have whereAt : i = 1478 ∨ i = 1479 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1480Segment : ObservedSegment Through1480Caps 1478 1480 FivePackedReplay.Through1480.initial FivePackedReplay.Through1480.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1480.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1480.replay Through1480Agreement

private noncomputable def Through1482Caps : ℕ → Limits
  | 1480 => FivePackedReplay.Through1482.caps1480
  | 1481 => FivePackedReplay.Through1482.caps1481
  | _ => ⟨0, 0⟩

private theorem Through1482Agreement (i : ℕ) (lower : 1480 ≤ i) (upper : i < 1482) :
    FivePackedReplay.Through1482.observe i = (Through1482Caps i).check := by
  have whereAt : i = 1480 ∨ i = 1481 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1482Segment : ObservedSegment Through1482Caps 1480 1482 FivePackedReplay.Through1482.initial FivePackedReplay.Through1482.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1482.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1482.replay Through1482Agreement

private noncomputable def Through1484Caps : ℕ → Limits
  | 1482 => FivePackedReplay.Through1484.caps1482
  | 1483 => FivePackedReplay.Through1484.caps1483
  | _ => ⟨0, 0⟩

private theorem Through1484Agreement (i : ℕ) (lower : 1482 ≤ i) (upper : i < 1484) :
    FivePackedReplay.Through1484.observe i = (Through1484Caps i).check := by
  have whereAt : i = 1482 ∨ i = 1483 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1484Segment : ObservedSegment Through1484Caps 1482 1484 FivePackedReplay.Through1484.initial FivePackedReplay.Through1484.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1484.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1484.replay Through1484Agreement

private noncomputable def Through1486Caps : ℕ → Limits
  | 1484 => FivePackedReplay.Through1486.caps1484
  | 1485 => FivePackedReplay.Through1486.caps1485
  | _ => ⟨0, 0⟩

private theorem Through1486Agreement (i : ℕ) (lower : 1484 ≤ i) (upper : i < 1486) :
    FivePackedReplay.Through1486.observe i = (Through1486Caps i).check := by
  have whereAt : i = 1484 ∨ i = 1485 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1486Segment : ObservedSegment Through1486Caps 1484 1486 FivePackedReplay.Through1486.initial FivePackedReplay.Through1486.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1486.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1486.replay Through1486Agreement

private noncomputable def Through1488Caps : ℕ → Limits
  | 1486 => FivePackedReplay.Through1488.caps1486
  | 1487 => FivePackedReplay.Through1488.caps1487
  | _ => ⟨0, 0⟩

private theorem Through1488Agreement (i : ℕ) (lower : 1486 ≤ i) (upper : i < 1488) :
    FivePackedReplay.Through1488.observe i = (Through1488Caps i).check := by
  have whereAt : i = 1486 ∨ i = 1487 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1488Segment : ObservedSegment Through1488Caps 1486 1488 FivePackedReplay.Through1488.initial FivePackedReplay.Through1488.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1488.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1488.replay Through1488Agreement

private noncomputable def Through1490Caps : ℕ → Limits
  | 1488 => FivePackedReplay.Through1490.caps1488
  | 1489 => FivePackedReplay.Through1490.caps1489
  | _ => ⟨0, 0⟩

private theorem Through1490Agreement (i : ℕ) (lower : 1488 ≤ i) (upper : i < 1490) :
    FivePackedReplay.Through1490.observe i = (Through1490Caps i).check := by
  have whereAt : i = 1488 ∨ i = 1489 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1490Segment : ObservedSegment Through1490Caps 1488 1490 FivePackedReplay.Through1490.initial FivePackedReplay.Through1490.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1490.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1490.replay Through1490Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1466 (splitLimits 1454 (splitLimits 1448 (splitLimits 1444 Through1444Caps (splitLimits 1446 Through1446Caps Through1448Caps)) (splitLimits 1450 Through1450Caps (splitLimits 1452 Through1452Caps Through1454Caps))) (splitLimits 1460 (splitLimits 1456 LimitArchive.limits (splitLimits 1458 Through1458Caps Through1460Caps)) (splitLimits 1462 Through1462Caps (splitLimits 1464 Through1464Caps Through1466Caps)))) (splitLimits 1478 (splitLimits 1472 (splitLimits 1468 Through1468Caps (splitLimits 1470 Through1470Caps Through1472Caps)) (splitLimits 1474 Through1474Caps (splitLimits 1476 Through1476Caps Through1478Caps))) (splitLimits 1484 (splitLimits 1480 Through1480Caps (splitLimits 1482 Through1482Caps Through1484Caps)) (splitLimits 1486 Through1486Caps (splitLimits 1488 Through1488Caps Through1490Caps)))))

theorem segment : ObservedSegment limits 1442 1490
    FivePackedReplay.Through1444.initial FivePackedReplay.Through1490.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1444Segment (ObservedSegment.join Through1446Segment Through1448Segment)) (ObservedSegment.join Through1450Segment (ObservedSegment.join Through1452Segment Through1454Segment))) (ObservedSegment.join (ObservedSegment.join Through1456Segment (ObservedSegment.join Through1458Segment Through1460Segment)) (ObservedSegment.join Through1462Segment (ObservedSegment.join Through1464Segment Through1466Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1468Segment (ObservedSegment.join Through1470Segment Through1472Segment)) (ObservedSegment.join Through1474Segment (ObservedSegment.join Through1476Segment Through1478Segment))) (ObservedSegment.join (ObservedSegment.join Through1480Segment (ObservedSegment.join Through1482Segment Through1484Segment)) (ObservedSegment.join Through1486Segment (ObservedSegment.join Through1488Segment Through1490Segment)))))

end FiveObservedChunk1490
