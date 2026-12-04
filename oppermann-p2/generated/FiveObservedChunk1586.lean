import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1540
import Through1542
import Through1544
import Through1546
import Through1548
import Through1550
import Through1552
import Through1554
import Through1556
import Through1558
import Through1560
import Through1562
import Through1564
import Through1566
import Through1568
import Through1570
import Through1572
import Through1574
import Through1576
import Through1578
import Through1580
import Through1582
import Through1584
import Through1586
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1586

private noncomputable def Through1540Caps : ℕ → Limits
  | 1538 => FivePackedReplay.Through1540.caps1538
  | 1539 => FivePackedReplay.Through1540.caps1539
  | _ => ⟨0, 0⟩

private theorem Through1540Agreement (i : ℕ) (lower : 1538 ≤ i) (upper : i < 1540) :
    FivePackedReplay.Through1540.observe i = (Through1540Caps i).check := by
  have whereAt : i = 1538 ∨ i = 1539 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1540Segment : ObservedSegment Through1540Caps 1538 1540 FivePackedReplay.Through1540.initial FivePackedReplay.Through1540.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1540.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1540.replay Through1540Agreement

private noncomputable def Through1542Caps : ℕ → Limits
  | 1540 => FivePackedReplay.Through1542.caps1540
  | 1541 => FivePackedReplay.Through1542.caps1541
  | _ => ⟨0, 0⟩

private theorem Through1542Agreement (i : ℕ) (lower : 1540 ≤ i) (upper : i < 1542) :
    FivePackedReplay.Through1542.observe i = (Through1542Caps i).check := by
  have whereAt : i = 1540 ∨ i = 1541 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1542Segment : ObservedSegment Through1542Caps 1540 1542 FivePackedReplay.Through1542.initial FivePackedReplay.Through1542.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1542.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1542.replay Through1542Agreement

private noncomputable def Through1544Caps : ℕ → Limits
  | 1542 => FivePackedReplay.Through1544.caps1542
  | 1543 => FivePackedReplay.Through1544.caps1543
  | _ => ⟨0, 0⟩

private theorem Through1544Agreement (i : ℕ) (lower : 1542 ≤ i) (upper : i < 1544) :
    FivePackedReplay.Through1544.observe i = (Through1544Caps i).check := by
  have whereAt : i = 1542 ∨ i = 1543 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1544Segment : ObservedSegment Through1544Caps 1542 1544 FivePackedReplay.Through1544.initial FivePackedReplay.Through1544.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1544.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1544.replay Through1544Agreement

private noncomputable def Through1546Caps : ℕ → Limits
  | 1544 => FivePackedReplay.Through1546.caps1544
  | 1545 => FivePackedReplay.Through1546.caps1545
  | _ => ⟨0, 0⟩

private theorem Through1546Agreement (i : ℕ) (lower : 1544 ≤ i) (upper : i < 1546) :
    FivePackedReplay.Through1546.observe i = (Through1546Caps i).check := by
  have whereAt : i = 1544 ∨ i = 1545 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1546Segment : ObservedSegment Through1546Caps 1544 1546 FivePackedReplay.Through1546.initial FivePackedReplay.Through1546.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1546.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1546.replay Through1546Agreement

private noncomputable def Through1548Caps : ℕ → Limits
  | 1546 => FivePackedReplay.Through1548.caps1546
  | 1547 => FivePackedReplay.Through1548.caps1547
  | _ => ⟨0, 0⟩

private theorem Through1548Agreement (i : ℕ) (lower : 1546 ≤ i) (upper : i < 1548) :
    FivePackedReplay.Through1548.observe i = (Through1548Caps i).check := by
  have whereAt : i = 1546 ∨ i = 1547 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1548Segment : ObservedSegment Through1548Caps 1546 1548 FivePackedReplay.Through1548.initial FivePackedReplay.Through1548.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1548.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1548.replay Through1548Agreement

private noncomputable def Through1550Caps : ℕ → Limits
  | 1548 => FivePackedReplay.Through1550.caps1548
  | 1549 => FivePackedReplay.Through1550.caps1549
  | _ => ⟨0, 0⟩

private theorem Through1550Agreement (i : ℕ) (lower : 1548 ≤ i) (upper : i < 1550) :
    FivePackedReplay.Through1550.observe i = (Through1550Caps i).check := by
  have whereAt : i = 1548 ∨ i = 1549 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1550Segment : ObservedSegment Through1550Caps 1548 1550 FivePackedReplay.Through1550.initial FivePackedReplay.Through1550.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1550.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1550.replay Through1550Agreement

private noncomputable def Through1552Caps : ℕ → Limits
  | 1550 => FivePackedReplay.Through1552.caps1550
  | 1551 => FivePackedReplay.Through1552.caps1551
  | _ => ⟨0, 0⟩

private theorem Through1552Agreement (i : ℕ) (lower : 1550 ≤ i) (upper : i < 1552) :
    FivePackedReplay.Through1552.observe i = (Through1552Caps i).check := by
  have whereAt : i = 1550 ∨ i = 1551 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1552Segment : ObservedSegment Through1552Caps 1550 1552 FivePackedReplay.Through1552.initial FivePackedReplay.Through1552.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1552.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1552.replay Through1552Agreement

private noncomputable def Through1554Caps : ℕ → Limits
  | 1552 => FivePackedReplay.Through1554.caps1552
  | 1553 => FivePackedReplay.Through1554.caps1553
  | _ => ⟨0, 0⟩

private theorem Through1554Agreement (i : ℕ) (lower : 1552 ≤ i) (upper : i < 1554) :
    FivePackedReplay.Through1554.observe i = (Through1554Caps i).check := by
  have whereAt : i = 1552 ∨ i = 1553 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1554Segment : ObservedSegment Through1554Caps 1552 1554 FivePackedReplay.Through1554.initial FivePackedReplay.Through1554.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1554.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1554.replay Through1554Agreement

private noncomputable def Through1556Caps : ℕ → Limits
  | 1554 => FivePackedReplay.Through1556.caps1554
  | 1555 => FivePackedReplay.Through1556.caps1555
  | _ => ⟨0, 0⟩

private theorem Through1556Agreement (i : ℕ) (lower : 1554 ≤ i) (upper : i < 1556) :
    FivePackedReplay.Through1556.observe i = (Through1556Caps i).check := by
  have whereAt : i = 1554 ∨ i = 1555 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1556Segment : ObservedSegment Through1556Caps 1554 1556 FivePackedReplay.Through1556.initial FivePackedReplay.Through1556.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1556.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1556.replay Through1556Agreement

private noncomputable def Through1558Caps : ℕ → Limits
  | 1556 => FivePackedReplay.Through1558.caps1556
  | 1557 => FivePackedReplay.Through1558.caps1557
  | _ => ⟨0, 0⟩

private theorem Through1558Agreement (i : ℕ) (lower : 1556 ≤ i) (upper : i < 1558) :
    FivePackedReplay.Through1558.observe i = (Through1558Caps i).check := by
  have whereAt : i = 1556 ∨ i = 1557 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1558Segment : ObservedSegment Through1558Caps 1556 1558 FivePackedReplay.Through1558.initial FivePackedReplay.Through1558.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1558.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1558.replay Through1558Agreement

private noncomputable def Through1560Caps : ℕ → Limits
  | 1558 => FivePackedReplay.Through1560.caps1558
  | 1559 => FivePackedReplay.Through1560.caps1559
  | _ => ⟨0, 0⟩

private theorem Through1560Agreement (i : ℕ) (lower : 1558 ≤ i) (upper : i < 1560) :
    FivePackedReplay.Through1560.observe i = (Through1560Caps i).check := by
  have whereAt : i = 1558 ∨ i = 1559 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1560Segment : ObservedSegment Through1560Caps 1558 1560 FivePackedReplay.Through1560.initial FivePackedReplay.Through1560.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1560.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1560.replay Through1560Agreement

private noncomputable def Through1562Caps : ℕ → Limits
  | 1560 => FivePackedReplay.Through1562.caps1560
  | 1561 => FivePackedReplay.Through1562.caps1561
  | _ => ⟨0, 0⟩

private theorem Through1562Agreement (i : ℕ) (lower : 1560 ≤ i) (upper : i < 1562) :
    FivePackedReplay.Through1562.observe i = (Through1562Caps i).check := by
  have whereAt : i = 1560 ∨ i = 1561 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1562Segment : ObservedSegment Through1562Caps 1560 1562 FivePackedReplay.Through1562.initial FivePackedReplay.Through1562.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1562.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1562.replay Through1562Agreement

private noncomputable def Through1564Caps : ℕ → Limits
  | 1562 => FivePackedReplay.Through1564.caps1562
  | 1563 => FivePackedReplay.Through1564.caps1563
  | _ => ⟨0, 0⟩

private theorem Through1564Agreement (i : ℕ) (lower : 1562 ≤ i) (upper : i < 1564) :
    FivePackedReplay.Through1564.observe i = (Through1564Caps i).check := by
  have whereAt : i = 1562 ∨ i = 1563 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1564Segment : ObservedSegment Through1564Caps 1562 1564 FivePackedReplay.Through1564.initial FivePackedReplay.Through1564.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1564.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1564.replay Through1564Agreement

private noncomputable def Through1566Caps : ℕ → Limits
  | 1564 => FivePackedReplay.Through1566.caps1564
  | 1565 => FivePackedReplay.Through1566.caps1565
  | _ => ⟨0, 0⟩

private theorem Through1566Agreement (i : ℕ) (lower : 1564 ≤ i) (upper : i < 1566) :
    FivePackedReplay.Through1566.observe i = (Through1566Caps i).check := by
  have whereAt : i = 1564 ∨ i = 1565 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1566Segment : ObservedSegment Through1566Caps 1564 1566 FivePackedReplay.Through1566.initial FivePackedReplay.Through1566.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1566.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1566.replay Through1566Agreement

private noncomputable def Through1568Caps : ℕ → Limits
  | 1566 => FivePackedReplay.Through1568.caps1566
  | 1567 => FivePackedReplay.Through1568.caps1567
  | _ => ⟨0, 0⟩

private theorem Through1568Agreement (i : ℕ) (lower : 1566 ≤ i) (upper : i < 1568) :
    FivePackedReplay.Through1568.observe i = (Through1568Caps i).check := by
  have whereAt : i = 1566 ∨ i = 1567 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1568Segment : ObservedSegment Through1568Caps 1566 1568 FivePackedReplay.Through1568.initial FivePackedReplay.Through1568.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1568.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1568.replay Through1568Agreement

private noncomputable def Through1570Caps : ℕ → Limits
  | 1568 => FivePackedReplay.Through1570.caps1568
  | 1569 => FivePackedReplay.Through1570.caps1569
  | _ => ⟨0, 0⟩

private theorem Through1570Agreement (i : ℕ) (lower : 1568 ≤ i) (upper : i < 1570) :
    FivePackedReplay.Through1570.observe i = (Through1570Caps i).check := by
  have whereAt : i = 1568 ∨ i = 1569 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1570Segment : ObservedSegment Through1570Caps 1568 1570 FivePackedReplay.Through1570.initial FivePackedReplay.Through1570.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1570.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1570.replay Through1570Agreement

private noncomputable def Through1572Caps : ℕ → Limits
  | 1570 => FivePackedReplay.Through1572.caps1570
  | 1571 => FivePackedReplay.Through1572.caps1571
  | _ => ⟨0, 0⟩

private theorem Through1572Agreement (i : ℕ) (lower : 1570 ≤ i) (upper : i < 1572) :
    FivePackedReplay.Through1572.observe i = (Through1572Caps i).check := by
  have whereAt : i = 1570 ∨ i = 1571 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1572Segment : ObservedSegment Through1572Caps 1570 1572 FivePackedReplay.Through1572.initial FivePackedReplay.Through1572.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1572.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1572.replay Through1572Agreement

private noncomputable def Through1574Caps : ℕ → Limits
  | 1572 => FivePackedReplay.Through1574.caps1572
  | 1573 => FivePackedReplay.Through1574.caps1573
  | _ => ⟨0, 0⟩

private theorem Through1574Agreement (i : ℕ) (lower : 1572 ≤ i) (upper : i < 1574) :
    FivePackedReplay.Through1574.observe i = (Through1574Caps i).check := by
  have whereAt : i = 1572 ∨ i = 1573 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1574Segment : ObservedSegment Through1574Caps 1572 1574 FivePackedReplay.Through1574.initial FivePackedReplay.Through1574.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1574.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1574.replay Through1574Agreement

private noncomputable def Through1576Caps : ℕ → Limits
  | 1574 => FivePackedReplay.Through1576.caps1574
  | 1575 => FivePackedReplay.Through1576.caps1575
  | _ => ⟨0, 0⟩

private theorem Through1576Agreement (i : ℕ) (lower : 1574 ≤ i) (upper : i < 1576) :
    FivePackedReplay.Through1576.observe i = (Through1576Caps i).check := by
  have whereAt : i = 1574 ∨ i = 1575 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1576Segment : ObservedSegment Through1576Caps 1574 1576 FivePackedReplay.Through1576.initial FivePackedReplay.Through1576.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1576.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1576.replay Through1576Agreement

private noncomputable def Through1578Caps : ℕ → Limits
  | 1576 => FivePackedReplay.Through1578.caps1576
  | 1577 => FivePackedReplay.Through1578.caps1577
  | _ => ⟨0, 0⟩

private theorem Through1578Agreement (i : ℕ) (lower : 1576 ≤ i) (upper : i < 1578) :
    FivePackedReplay.Through1578.observe i = (Through1578Caps i).check := by
  have whereAt : i = 1576 ∨ i = 1577 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1578Segment : ObservedSegment Through1578Caps 1576 1578 FivePackedReplay.Through1578.initial FivePackedReplay.Through1578.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1578.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1578.replay Through1578Agreement

private noncomputable def Through1580Caps : ℕ → Limits
  | 1578 => FivePackedReplay.Through1580.caps1578
  | 1579 => FivePackedReplay.Through1580.caps1579
  | _ => ⟨0, 0⟩

private theorem Through1580Agreement (i : ℕ) (lower : 1578 ≤ i) (upper : i < 1580) :
    FivePackedReplay.Through1580.observe i = (Through1580Caps i).check := by
  have whereAt : i = 1578 ∨ i = 1579 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1580Segment : ObservedSegment Through1580Caps 1578 1580 FivePackedReplay.Through1580.initial FivePackedReplay.Through1580.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1580.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1580.replay Through1580Agreement

private noncomputable def Through1582Caps : ℕ → Limits
  | 1580 => FivePackedReplay.Through1582.caps1580
  | 1581 => FivePackedReplay.Through1582.caps1581
  | _ => ⟨0, 0⟩

private theorem Through1582Agreement (i : ℕ) (lower : 1580 ≤ i) (upper : i < 1582) :
    FivePackedReplay.Through1582.observe i = (Through1582Caps i).check := by
  have whereAt : i = 1580 ∨ i = 1581 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1582Segment : ObservedSegment Through1582Caps 1580 1582 FivePackedReplay.Through1582.initial FivePackedReplay.Through1582.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1582.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1582.replay Through1582Agreement

private noncomputable def Through1584Caps : ℕ → Limits
  | 1582 => FivePackedReplay.Through1584.caps1582
  | 1583 => FivePackedReplay.Through1584.caps1583
  | _ => ⟨0, 0⟩

private theorem Through1584Agreement (i : ℕ) (lower : 1582 ≤ i) (upper : i < 1584) :
    FivePackedReplay.Through1584.observe i = (Through1584Caps i).check := by
  have whereAt : i = 1582 ∨ i = 1583 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1584Segment : ObservedSegment Through1584Caps 1582 1584 FivePackedReplay.Through1584.initial FivePackedReplay.Through1584.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1584.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1584.replay Through1584Agreement

private noncomputable def Through1586Caps : ℕ → Limits
  | 1584 => FivePackedReplay.Through1586.caps1584
  | 1585 => FivePackedReplay.Through1586.caps1585
  | _ => ⟨0, 0⟩

private theorem Through1586Agreement (i : ℕ) (lower : 1584 ≤ i) (upper : i < 1586) :
    FivePackedReplay.Through1586.observe i = (Through1586Caps i).check := by
  have whereAt : i = 1584 ∨ i = 1585 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1586Segment : ObservedSegment Through1586Caps 1584 1586 FivePackedReplay.Through1586.initial FivePackedReplay.Through1586.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1586.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1586.replay Through1586Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1562 (splitLimits 1550 (splitLimits 1544 (splitLimits 1540 Through1540Caps (splitLimits 1542 Through1542Caps Through1544Caps)) (splitLimits 1546 Through1546Caps (splitLimits 1548 Through1548Caps Through1550Caps))) (splitLimits 1556 (splitLimits 1552 Through1552Caps (splitLimits 1554 Through1554Caps Through1556Caps)) (splitLimits 1558 Through1558Caps (splitLimits 1560 Through1560Caps Through1562Caps)))) (splitLimits 1574 (splitLimits 1568 (splitLimits 1564 Through1564Caps (splitLimits 1566 Through1566Caps Through1568Caps)) (splitLimits 1570 Through1570Caps (splitLimits 1572 Through1572Caps Through1574Caps))) (splitLimits 1580 (splitLimits 1576 Through1576Caps (splitLimits 1578 Through1578Caps Through1580Caps)) (splitLimits 1582 Through1582Caps (splitLimits 1584 Through1584Caps Through1586Caps)))))

theorem segment : ObservedSegment limits 1538 1586
    FivePackedReplay.Through1540.initial FivePackedReplay.Through1586.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1540Segment (ObservedSegment.join Through1542Segment Through1544Segment)) (ObservedSegment.join Through1546Segment (ObservedSegment.join Through1548Segment Through1550Segment))) (ObservedSegment.join (ObservedSegment.join Through1552Segment (ObservedSegment.join Through1554Segment Through1556Segment)) (ObservedSegment.join Through1558Segment (ObservedSegment.join Through1560Segment Through1562Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1564Segment (ObservedSegment.join Through1566Segment Through1568Segment)) (ObservedSegment.join Through1570Segment (ObservedSegment.join Through1572Segment Through1574Segment))) (ObservedSegment.join (ObservedSegment.join Through1576Segment (ObservedSegment.join Through1578Segment Through1580Segment)) (ObservedSegment.join Through1582Segment (ObservedSegment.join Through1584Segment Through1586Segment)))))

end FiveObservedChunk1586
