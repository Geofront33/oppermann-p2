import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1492
import Through1494
import Through1496
import Through1498
import Through1500
import Through1502
import Through1504
import Through1506
import Through1508
import Through1510
import Through1512
import Through1514
import Through1516
import Through1518
import Through1520
import Through1522
import Through1524
import Through1526
import Through1528
import Through1530
import Through1532
import Through1534
import Through1536
import Through1538
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1538

private noncomputable def Through1492Caps : ℕ → Limits
  | 1490 => FivePackedReplay.Through1492.caps1490
  | 1491 => FivePackedReplay.Through1492.caps1491
  | _ => ⟨0, 0⟩

private theorem Through1492Agreement (i : ℕ) (lower : 1490 ≤ i) (upper : i < 1492) :
    FivePackedReplay.Through1492.observe i = (Through1492Caps i).check := by
  have whereAt : i = 1490 ∨ i = 1491 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1492Segment : ObservedSegment Through1492Caps 1490 1492 FivePackedReplay.Through1492.initial FivePackedReplay.Through1492.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1492.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1492.replay Through1492Agreement

private noncomputable def Through1494Caps : ℕ → Limits
  | 1492 => FivePackedReplay.Through1494.caps1492
  | 1493 => FivePackedReplay.Through1494.caps1493
  | _ => ⟨0, 0⟩

private theorem Through1494Agreement (i : ℕ) (lower : 1492 ≤ i) (upper : i < 1494) :
    FivePackedReplay.Through1494.observe i = (Through1494Caps i).check := by
  have whereAt : i = 1492 ∨ i = 1493 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1494Segment : ObservedSegment Through1494Caps 1492 1494 FivePackedReplay.Through1494.initial FivePackedReplay.Through1494.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1494.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1494.replay Through1494Agreement

private noncomputable def Through1496Caps : ℕ → Limits
  | 1494 => FivePackedReplay.Through1496.caps1494
  | 1495 => FivePackedReplay.Through1496.caps1495
  | _ => ⟨0, 0⟩

private theorem Through1496Agreement (i : ℕ) (lower : 1494 ≤ i) (upper : i < 1496) :
    FivePackedReplay.Through1496.observe i = (Through1496Caps i).check := by
  have whereAt : i = 1494 ∨ i = 1495 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1496Segment : ObservedSegment Through1496Caps 1494 1496 FivePackedReplay.Through1496.initial FivePackedReplay.Through1496.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1496.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1496.replay Through1496Agreement

private noncomputable def Through1498Caps : ℕ → Limits
  | 1496 => FivePackedReplay.Through1498.caps1496
  | 1497 => FivePackedReplay.Through1498.caps1497
  | _ => ⟨0, 0⟩

private theorem Through1498Agreement (i : ℕ) (lower : 1496 ≤ i) (upper : i < 1498) :
    FivePackedReplay.Through1498.observe i = (Through1498Caps i).check := by
  have whereAt : i = 1496 ∨ i = 1497 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1498Segment : ObservedSegment Through1498Caps 1496 1498 FivePackedReplay.Through1498.initial FivePackedReplay.Through1498.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1498.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1498.replay Through1498Agreement

private noncomputable def Through1500Caps : ℕ → Limits
  | 1498 => FivePackedReplay.Through1500.caps1498
  | 1499 => FivePackedReplay.Through1500.caps1499
  | _ => ⟨0, 0⟩

private theorem Through1500Agreement (i : ℕ) (lower : 1498 ≤ i) (upper : i < 1500) :
    FivePackedReplay.Through1500.observe i = (Through1500Caps i).check := by
  have whereAt : i = 1498 ∨ i = 1499 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1500Segment : ObservedSegment Through1500Caps 1498 1500 FivePackedReplay.Through1500.initial FivePackedReplay.Through1500.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1500.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1500.replay Through1500Agreement

private noncomputable def Through1502Caps : ℕ → Limits
  | 1500 => FivePackedReplay.Through1502.caps1500
  | 1501 => FivePackedReplay.Through1502.caps1501
  | _ => ⟨0, 0⟩

private theorem Through1502Agreement (i : ℕ) (lower : 1500 ≤ i) (upper : i < 1502) :
    FivePackedReplay.Through1502.observe i = (Through1502Caps i).check := by
  have whereAt : i = 1500 ∨ i = 1501 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1502Segment : ObservedSegment Through1502Caps 1500 1502 FivePackedReplay.Through1502.initial FivePackedReplay.Through1502.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1502.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1502.replay Through1502Agreement

private noncomputable def Through1504Caps : ℕ → Limits
  | 1502 => FivePackedReplay.Through1504.caps1502
  | 1503 => FivePackedReplay.Through1504.caps1503
  | _ => ⟨0, 0⟩

private theorem Through1504Agreement (i : ℕ) (lower : 1502 ≤ i) (upper : i < 1504) :
    FivePackedReplay.Through1504.observe i = (Through1504Caps i).check := by
  have whereAt : i = 1502 ∨ i = 1503 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1504Segment : ObservedSegment Through1504Caps 1502 1504 FivePackedReplay.Through1504.initial FivePackedReplay.Through1504.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1504.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1504.replay Through1504Agreement

private noncomputable def Through1506Caps : ℕ → Limits
  | 1504 => FivePackedReplay.Through1506.caps1504
  | 1505 => FivePackedReplay.Through1506.caps1505
  | _ => ⟨0, 0⟩

private theorem Through1506Agreement (i : ℕ) (lower : 1504 ≤ i) (upper : i < 1506) :
    FivePackedReplay.Through1506.observe i = (Through1506Caps i).check := by
  have whereAt : i = 1504 ∨ i = 1505 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1506Segment : ObservedSegment Through1506Caps 1504 1506 FivePackedReplay.Through1506.initial FivePackedReplay.Through1506.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1506.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1506.replay Through1506Agreement

private noncomputable def Through1508Caps : ℕ → Limits
  | 1506 => FivePackedReplay.Through1508.caps1506
  | 1507 => FivePackedReplay.Through1508.caps1507
  | _ => ⟨0, 0⟩

private theorem Through1508Agreement (i : ℕ) (lower : 1506 ≤ i) (upper : i < 1508) :
    FivePackedReplay.Through1508.observe i = (Through1508Caps i).check := by
  have whereAt : i = 1506 ∨ i = 1507 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1508Segment : ObservedSegment Through1508Caps 1506 1508 FivePackedReplay.Through1508.initial FivePackedReplay.Through1508.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1508.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1508.replay Through1508Agreement

private noncomputable def Through1510Caps : ℕ → Limits
  | 1508 => FivePackedReplay.Through1510.caps1508
  | 1509 => FivePackedReplay.Through1510.caps1509
  | _ => ⟨0, 0⟩

private theorem Through1510Agreement (i : ℕ) (lower : 1508 ≤ i) (upper : i < 1510) :
    FivePackedReplay.Through1510.observe i = (Through1510Caps i).check := by
  have whereAt : i = 1508 ∨ i = 1509 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1510Segment : ObservedSegment Through1510Caps 1508 1510 FivePackedReplay.Through1510.initial FivePackedReplay.Through1510.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1510.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1510.replay Through1510Agreement

private noncomputable def Through1512Caps : ℕ → Limits
  | 1510 => FivePackedReplay.Through1512.caps1510
  | 1511 => FivePackedReplay.Through1512.caps1511
  | _ => ⟨0, 0⟩

private theorem Through1512Agreement (i : ℕ) (lower : 1510 ≤ i) (upper : i < 1512) :
    FivePackedReplay.Through1512.observe i = (Through1512Caps i).check := by
  have whereAt : i = 1510 ∨ i = 1511 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1512Segment : ObservedSegment Through1512Caps 1510 1512 FivePackedReplay.Through1512.initial FivePackedReplay.Through1512.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1512.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1512.replay Through1512Agreement

private noncomputable def Through1514Caps : ℕ → Limits
  | 1512 => FivePackedReplay.Through1514.caps1512
  | 1513 => FivePackedReplay.Through1514.caps1513
  | _ => ⟨0, 0⟩

private theorem Through1514Agreement (i : ℕ) (lower : 1512 ≤ i) (upper : i < 1514) :
    FivePackedReplay.Through1514.observe i = (Through1514Caps i).check := by
  have whereAt : i = 1512 ∨ i = 1513 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1514Segment : ObservedSegment Through1514Caps 1512 1514 FivePackedReplay.Through1514.initial FivePackedReplay.Through1514.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1514.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1514.replay Through1514Agreement

private noncomputable def Through1516Caps : ℕ → Limits
  | 1514 => FivePackedReplay.Through1516.caps1514
  | 1515 => FivePackedReplay.Through1516.caps1515
  | _ => ⟨0, 0⟩

private theorem Through1516Agreement (i : ℕ) (lower : 1514 ≤ i) (upper : i < 1516) :
    FivePackedReplay.Through1516.observe i = (Through1516Caps i).check := by
  have whereAt : i = 1514 ∨ i = 1515 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1516Segment : ObservedSegment Through1516Caps 1514 1516 FivePackedReplay.Through1516.initial FivePackedReplay.Through1516.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1516.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1516.replay Through1516Agreement

private noncomputable def Through1518Caps : ℕ → Limits
  | 1516 => FivePackedReplay.Through1518.caps1516
  | 1517 => FivePackedReplay.Through1518.caps1517
  | _ => ⟨0, 0⟩

private theorem Through1518Agreement (i : ℕ) (lower : 1516 ≤ i) (upper : i < 1518) :
    FivePackedReplay.Through1518.observe i = (Through1518Caps i).check := by
  have whereAt : i = 1516 ∨ i = 1517 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1518Segment : ObservedSegment Through1518Caps 1516 1518 FivePackedReplay.Through1518.initial FivePackedReplay.Through1518.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1518.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1518.replay Through1518Agreement

private noncomputable def Through1520Caps : ℕ → Limits
  | 1518 => FivePackedReplay.Through1520.caps1518
  | 1519 => FivePackedReplay.Through1520.caps1519
  | _ => ⟨0, 0⟩

private theorem Through1520Agreement (i : ℕ) (lower : 1518 ≤ i) (upper : i < 1520) :
    FivePackedReplay.Through1520.observe i = (Through1520Caps i).check := by
  have whereAt : i = 1518 ∨ i = 1519 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1520Segment : ObservedSegment Through1520Caps 1518 1520 FivePackedReplay.Through1520.initial FivePackedReplay.Through1520.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1520.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1520.replay Through1520Agreement

private noncomputable def Through1522Caps : ℕ → Limits
  | 1520 => FivePackedReplay.Through1522.caps1520
  | 1521 => FivePackedReplay.Through1522.caps1521
  | _ => ⟨0, 0⟩

private theorem Through1522Agreement (i : ℕ) (lower : 1520 ≤ i) (upper : i < 1522) :
    FivePackedReplay.Through1522.observe i = (Through1522Caps i).check := by
  have whereAt : i = 1520 ∨ i = 1521 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1522Segment : ObservedSegment Through1522Caps 1520 1522 FivePackedReplay.Through1522.initial FivePackedReplay.Through1522.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1522.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1522.replay Through1522Agreement

private noncomputable def Through1524Caps : ℕ → Limits
  | 1522 => FivePackedReplay.Through1524.caps1522
  | 1523 => FivePackedReplay.Through1524.caps1523
  | _ => ⟨0, 0⟩

private theorem Through1524Agreement (i : ℕ) (lower : 1522 ≤ i) (upper : i < 1524) :
    FivePackedReplay.Through1524.observe i = (Through1524Caps i).check := by
  have whereAt : i = 1522 ∨ i = 1523 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1524Segment : ObservedSegment Through1524Caps 1522 1524 FivePackedReplay.Through1524.initial FivePackedReplay.Through1524.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1524.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1524.replay Through1524Agreement

private noncomputable def Through1526Caps : ℕ → Limits
  | 1524 => FivePackedReplay.Through1526.caps1524
  | 1525 => FivePackedReplay.Through1526.caps1525
  | _ => ⟨0, 0⟩

private theorem Through1526Agreement (i : ℕ) (lower : 1524 ≤ i) (upper : i < 1526) :
    FivePackedReplay.Through1526.observe i = (Through1526Caps i).check := by
  have whereAt : i = 1524 ∨ i = 1525 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1526Segment : ObservedSegment Through1526Caps 1524 1526 FivePackedReplay.Through1526.initial FivePackedReplay.Through1526.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1526.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1526.replay Through1526Agreement

private noncomputable def Through1528Caps : ℕ → Limits
  | 1526 => FivePackedReplay.Through1528.caps1526
  | 1527 => FivePackedReplay.Through1528.caps1527
  | _ => ⟨0, 0⟩

private theorem Through1528Agreement (i : ℕ) (lower : 1526 ≤ i) (upper : i < 1528) :
    FivePackedReplay.Through1528.observe i = (Through1528Caps i).check := by
  have whereAt : i = 1526 ∨ i = 1527 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1528Segment : ObservedSegment Through1528Caps 1526 1528 FivePackedReplay.Through1528.initial FivePackedReplay.Through1528.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1528.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1528.replay Through1528Agreement

private noncomputable def Through1530Caps : ℕ → Limits
  | 1528 => FivePackedReplay.Through1530.caps1528
  | 1529 => FivePackedReplay.Through1530.caps1529
  | _ => ⟨0, 0⟩

private theorem Through1530Agreement (i : ℕ) (lower : 1528 ≤ i) (upper : i < 1530) :
    FivePackedReplay.Through1530.observe i = (Through1530Caps i).check := by
  have whereAt : i = 1528 ∨ i = 1529 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1530Segment : ObservedSegment Through1530Caps 1528 1530 FivePackedReplay.Through1530.initial FivePackedReplay.Through1530.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1530.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1530.replay Through1530Agreement

private noncomputable def Through1532Caps : ℕ → Limits
  | 1530 => FivePackedReplay.Through1532.caps1530
  | 1531 => FivePackedReplay.Through1532.caps1531
  | _ => ⟨0, 0⟩

private theorem Through1532Agreement (i : ℕ) (lower : 1530 ≤ i) (upper : i < 1532) :
    FivePackedReplay.Through1532.observe i = (Through1532Caps i).check := by
  have whereAt : i = 1530 ∨ i = 1531 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1532Segment : ObservedSegment Through1532Caps 1530 1532 FivePackedReplay.Through1532.initial FivePackedReplay.Through1532.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1532.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1532.replay Through1532Agreement

private noncomputable def Through1534Caps : ℕ → Limits
  | 1532 => FivePackedReplay.Through1534.caps1532
  | 1533 => FivePackedReplay.Through1534.caps1533
  | _ => ⟨0, 0⟩

private theorem Through1534Agreement (i : ℕ) (lower : 1532 ≤ i) (upper : i < 1534) :
    FivePackedReplay.Through1534.observe i = (Through1534Caps i).check := by
  have whereAt : i = 1532 ∨ i = 1533 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1534Segment : ObservedSegment Through1534Caps 1532 1534 FivePackedReplay.Through1534.initial FivePackedReplay.Through1534.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1534.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1534.replay Through1534Agreement

private noncomputable def Through1536Caps : ℕ → Limits
  | 1534 => FivePackedReplay.Through1536.caps1534
  | 1535 => FivePackedReplay.Through1536.caps1535
  | _ => ⟨0, 0⟩

private theorem Through1536Agreement (i : ℕ) (lower : 1534 ≤ i) (upper : i < 1536) :
    FivePackedReplay.Through1536.observe i = (Through1536Caps i).check := by
  have whereAt : i = 1534 ∨ i = 1535 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1536Segment : ObservedSegment Through1536Caps 1534 1536 FivePackedReplay.Through1536.initial FivePackedReplay.Through1536.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1536.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1536.replay Through1536Agreement

private noncomputable def Through1538Caps : ℕ → Limits
  | 1536 => FivePackedReplay.Through1538.caps1536
  | 1537 => FivePackedReplay.Through1538.caps1537
  | _ => ⟨0, 0⟩

private theorem Through1538Agreement (i : ℕ) (lower : 1536 ≤ i) (upper : i < 1538) :
    FivePackedReplay.Through1538.observe i = (Through1538Caps i).check := by
  have whereAt : i = 1536 ∨ i = 1537 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1538Segment : ObservedSegment Through1538Caps 1536 1538 FivePackedReplay.Through1538.initial FivePackedReplay.Through1538.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1538.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1538.replay Through1538Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1514 (splitLimits 1502 (splitLimits 1496 (splitLimits 1492 Through1492Caps (splitLimits 1494 Through1494Caps Through1496Caps)) (splitLimits 1498 Through1498Caps (splitLimits 1500 Through1500Caps Through1502Caps))) (splitLimits 1508 (splitLimits 1504 Through1504Caps (splitLimits 1506 Through1506Caps Through1508Caps)) (splitLimits 1510 Through1510Caps (splitLimits 1512 Through1512Caps Through1514Caps)))) (splitLimits 1526 (splitLimits 1520 (splitLimits 1516 Through1516Caps (splitLimits 1518 Through1518Caps Through1520Caps)) (splitLimits 1522 Through1522Caps (splitLimits 1524 Through1524Caps Through1526Caps))) (splitLimits 1532 (splitLimits 1528 Through1528Caps (splitLimits 1530 Through1530Caps Through1532Caps)) (splitLimits 1534 Through1534Caps (splitLimits 1536 Through1536Caps Through1538Caps)))))

theorem segment : ObservedSegment limits 1490 1538
    FivePackedReplay.Through1492.initial FivePackedReplay.Through1538.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1492Segment (ObservedSegment.join Through1494Segment Through1496Segment)) (ObservedSegment.join Through1498Segment (ObservedSegment.join Through1500Segment Through1502Segment))) (ObservedSegment.join (ObservedSegment.join Through1504Segment (ObservedSegment.join Through1506Segment Through1508Segment)) (ObservedSegment.join Through1510Segment (ObservedSegment.join Through1512Segment Through1514Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1516Segment (ObservedSegment.join Through1518Segment Through1520Segment)) (ObservedSegment.join Through1522Segment (ObservedSegment.join Through1524Segment Through1526Segment))) (ObservedSegment.join (ObservedSegment.join Through1528Segment (ObservedSegment.join Through1530Segment Through1532Segment)) (ObservedSegment.join Through1534Segment (ObservedSegment.join Through1536Segment Through1538Segment)))))

end FiveObservedChunk1538
