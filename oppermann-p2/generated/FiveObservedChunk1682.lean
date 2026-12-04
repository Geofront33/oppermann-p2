import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1636
import Through1638
import Through1640
import Through1642
import Through1644
import Through1646
import Through1648
import Through1650
import Through1652
import Through1654
import Through1656
import Through1658
import Through1660
import Through1662
import Through1664
import Through1666
import Through1668
import Through1670
import Through1672
import Through1674
import Through1676
import Through1678
import Through1680
import Through1682
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1682

private noncomputable def Through1636Caps : ℕ → Limits
  | 1634 => FivePackedReplay.Through1636.caps1634
  | 1635 => FivePackedReplay.Through1636.caps1635
  | _ => ⟨0, 0⟩

private theorem Through1636Agreement (i : ℕ) (lower : 1634 ≤ i) (upper : i < 1636) :
    FivePackedReplay.Through1636.observe i = (Through1636Caps i).check := by
  have whereAt : i = 1634 ∨ i = 1635 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1636Segment : ObservedSegment Through1636Caps 1634 1636 FivePackedReplay.Through1636.initial FivePackedReplay.Through1636.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1636.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1636.replay Through1636Agreement

private noncomputable def Through1638Caps : ℕ → Limits
  | 1636 => FivePackedReplay.Through1638.caps1636
  | 1637 => FivePackedReplay.Through1638.caps1637
  | _ => ⟨0, 0⟩

private theorem Through1638Agreement (i : ℕ) (lower : 1636 ≤ i) (upper : i < 1638) :
    FivePackedReplay.Through1638.observe i = (Through1638Caps i).check := by
  have whereAt : i = 1636 ∨ i = 1637 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1638Segment : ObservedSegment Through1638Caps 1636 1638 FivePackedReplay.Through1638.initial FivePackedReplay.Through1638.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1638.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1638.replay Through1638Agreement

private noncomputable def Through1640Caps : ℕ → Limits
  | 1638 => FivePackedReplay.Through1640.caps1638
  | 1639 => FivePackedReplay.Through1640.caps1639
  | _ => ⟨0, 0⟩

private theorem Through1640Agreement (i : ℕ) (lower : 1638 ≤ i) (upper : i < 1640) :
    FivePackedReplay.Through1640.observe i = (Through1640Caps i).check := by
  have whereAt : i = 1638 ∨ i = 1639 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1640Segment : ObservedSegment Through1640Caps 1638 1640 FivePackedReplay.Through1640.initial FivePackedReplay.Through1640.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1640.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1640.replay Through1640Agreement

private noncomputable def Through1642Caps : ℕ → Limits
  | 1640 => FivePackedReplay.Through1642.caps1640
  | 1641 => FivePackedReplay.Through1642.caps1641
  | _ => ⟨0, 0⟩

private theorem Through1642Agreement (i : ℕ) (lower : 1640 ≤ i) (upper : i < 1642) :
    FivePackedReplay.Through1642.observe i = (Through1642Caps i).check := by
  have whereAt : i = 1640 ∨ i = 1641 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1642Segment : ObservedSegment Through1642Caps 1640 1642 FivePackedReplay.Through1642.initial FivePackedReplay.Through1642.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1642.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1642.replay Through1642Agreement

private noncomputable def Through1644Caps : ℕ → Limits
  | 1642 => FivePackedReplay.Through1644.caps1642
  | 1643 => FivePackedReplay.Through1644.caps1643
  | _ => ⟨0, 0⟩

private theorem Through1644Agreement (i : ℕ) (lower : 1642 ≤ i) (upper : i < 1644) :
    FivePackedReplay.Through1644.observe i = (Through1644Caps i).check := by
  have whereAt : i = 1642 ∨ i = 1643 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1644Segment : ObservedSegment Through1644Caps 1642 1644 FivePackedReplay.Through1644.initial FivePackedReplay.Through1644.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1644.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1644.replay Through1644Agreement

private noncomputable def Through1646Caps : ℕ → Limits
  | 1644 => FivePackedReplay.Through1646.caps1644
  | 1645 => FivePackedReplay.Through1646.caps1645
  | _ => ⟨0, 0⟩

private theorem Through1646Agreement (i : ℕ) (lower : 1644 ≤ i) (upper : i < 1646) :
    FivePackedReplay.Through1646.observe i = (Through1646Caps i).check := by
  have whereAt : i = 1644 ∨ i = 1645 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1646Segment : ObservedSegment Through1646Caps 1644 1646 FivePackedReplay.Through1646.initial FivePackedReplay.Through1646.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1646.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1646.replay Through1646Agreement

private noncomputable def Through1648Caps : ℕ → Limits
  | 1646 => FivePackedReplay.Through1648.caps1646
  | 1647 => FivePackedReplay.Through1648.caps1647
  | _ => ⟨0, 0⟩

private theorem Through1648Agreement (i : ℕ) (lower : 1646 ≤ i) (upper : i < 1648) :
    FivePackedReplay.Through1648.observe i = (Through1648Caps i).check := by
  have whereAt : i = 1646 ∨ i = 1647 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1648Segment : ObservedSegment Through1648Caps 1646 1648 FivePackedReplay.Through1648.initial FivePackedReplay.Through1648.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1648.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1648.replay Through1648Agreement

private noncomputable def Through1650Caps : ℕ → Limits
  | 1648 => FivePackedReplay.Through1650.caps1648
  | 1649 => FivePackedReplay.Through1650.caps1649
  | _ => ⟨0, 0⟩

private theorem Through1650Agreement (i : ℕ) (lower : 1648 ≤ i) (upper : i < 1650) :
    FivePackedReplay.Through1650.observe i = (Through1650Caps i).check := by
  have whereAt : i = 1648 ∨ i = 1649 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1650Segment : ObservedSegment Through1650Caps 1648 1650 FivePackedReplay.Through1650.initial FivePackedReplay.Through1650.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1650.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1650.replay Through1650Agreement

private noncomputable def Through1652Caps : ℕ → Limits
  | 1650 => FivePackedReplay.Through1652.caps1650
  | 1651 => FivePackedReplay.Through1652.caps1651
  | _ => ⟨0, 0⟩

private theorem Through1652Agreement (i : ℕ) (lower : 1650 ≤ i) (upper : i < 1652) :
    FivePackedReplay.Through1652.observe i = (Through1652Caps i).check := by
  have whereAt : i = 1650 ∨ i = 1651 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1652Segment : ObservedSegment Through1652Caps 1650 1652 FivePackedReplay.Through1652.initial FivePackedReplay.Through1652.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1652.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1652.replay Through1652Agreement

private noncomputable def Through1654Caps : ℕ → Limits
  | 1652 => FivePackedReplay.Through1654.caps1652
  | 1653 => FivePackedReplay.Through1654.caps1653
  | _ => ⟨0, 0⟩

private theorem Through1654Agreement (i : ℕ) (lower : 1652 ≤ i) (upper : i < 1654) :
    FivePackedReplay.Through1654.observe i = (Through1654Caps i).check := by
  have whereAt : i = 1652 ∨ i = 1653 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1654Segment : ObservedSegment Through1654Caps 1652 1654 FivePackedReplay.Through1654.initial FivePackedReplay.Through1654.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1654.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1654.replay Through1654Agreement

private noncomputable def Through1656Caps : ℕ → Limits
  | 1654 => FivePackedReplay.Through1656.caps1654
  | 1655 => FivePackedReplay.Through1656.caps1655
  | _ => ⟨0, 0⟩

private theorem Through1656Agreement (i : ℕ) (lower : 1654 ≤ i) (upper : i < 1656) :
    FivePackedReplay.Through1656.observe i = (Through1656Caps i).check := by
  have whereAt : i = 1654 ∨ i = 1655 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1656Segment : ObservedSegment Through1656Caps 1654 1656 FivePackedReplay.Through1656.initial FivePackedReplay.Through1656.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1656.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1656.replay Through1656Agreement

private noncomputable def Through1658Caps : ℕ → Limits
  | 1656 => FivePackedReplay.Through1658.caps1656
  | 1657 => FivePackedReplay.Through1658.caps1657
  | _ => ⟨0, 0⟩

private theorem Through1658Agreement (i : ℕ) (lower : 1656 ≤ i) (upper : i < 1658) :
    FivePackedReplay.Through1658.observe i = (Through1658Caps i).check := by
  have whereAt : i = 1656 ∨ i = 1657 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1658Segment : ObservedSegment Through1658Caps 1656 1658 FivePackedReplay.Through1658.initial FivePackedReplay.Through1658.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1658.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1658.replay Through1658Agreement

private noncomputable def Through1660Caps : ℕ → Limits
  | 1658 => FivePackedReplay.Through1660.caps1658
  | 1659 => FivePackedReplay.Through1660.caps1659
  | _ => ⟨0, 0⟩

private theorem Through1660Agreement (i : ℕ) (lower : 1658 ≤ i) (upper : i < 1660) :
    FivePackedReplay.Through1660.observe i = (Through1660Caps i).check := by
  have whereAt : i = 1658 ∨ i = 1659 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1660Segment : ObservedSegment Through1660Caps 1658 1660 FivePackedReplay.Through1660.initial FivePackedReplay.Through1660.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1660.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1660.replay Through1660Agreement

private noncomputable def Through1662Caps : ℕ → Limits
  | 1660 => FivePackedReplay.Through1662.caps1660
  | 1661 => FivePackedReplay.Through1662.caps1661
  | _ => ⟨0, 0⟩

private theorem Through1662Agreement (i : ℕ) (lower : 1660 ≤ i) (upper : i < 1662) :
    FivePackedReplay.Through1662.observe i = (Through1662Caps i).check := by
  have whereAt : i = 1660 ∨ i = 1661 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1662Segment : ObservedSegment Through1662Caps 1660 1662 FivePackedReplay.Through1662.initial FivePackedReplay.Through1662.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1662.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1662.replay Through1662Agreement

private noncomputable def Through1664Caps : ℕ → Limits
  | 1662 => FivePackedReplay.Through1664.caps1662
  | 1663 => FivePackedReplay.Through1664.caps1663
  | _ => ⟨0, 0⟩

private theorem Through1664Agreement (i : ℕ) (lower : 1662 ≤ i) (upper : i < 1664) :
    FivePackedReplay.Through1664.observe i = (Through1664Caps i).check := by
  have whereAt : i = 1662 ∨ i = 1663 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1664Segment : ObservedSegment Through1664Caps 1662 1664 FivePackedReplay.Through1664.initial FivePackedReplay.Through1664.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1664.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1664.replay Through1664Agreement

private noncomputable def Through1666Caps : ℕ → Limits
  | 1664 => FivePackedReplay.Through1666.caps1664
  | 1665 => FivePackedReplay.Through1666.caps1665
  | _ => ⟨0, 0⟩

private theorem Through1666Agreement (i : ℕ) (lower : 1664 ≤ i) (upper : i < 1666) :
    FivePackedReplay.Through1666.observe i = (Through1666Caps i).check := by
  have whereAt : i = 1664 ∨ i = 1665 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1666Segment : ObservedSegment Through1666Caps 1664 1666 FivePackedReplay.Through1666.initial FivePackedReplay.Through1666.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1666.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1666.replay Through1666Agreement

private noncomputable def Through1668Caps : ℕ → Limits
  | 1666 => FivePackedReplay.Through1668.caps1666
  | 1667 => FivePackedReplay.Through1668.caps1667
  | _ => ⟨0, 0⟩

private theorem Through1668Agreement (i : ℕ) (lower : 1666 ≤ i) (upper : i < 1668) :
    FivePackedReplay.Through1668.observe i = (Through1668Caps i).check := by
  have whereAt : i = 1666 ∨ i = 1667 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1668Segment : ObservedSegment Through1668Caps 1666 1668 FivePackedReplay.Through1668.initial FivePackedReplay.Through1668.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1668.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1668.replay Through1668Agreement

private noncomputable def Through1670Caps : ℕ → Limits
  | 1668 => FivePackedReplay.Through1670.caps1668
  | 1669 => FivePackedReplay.Through1670.caps1669
  | _ => ⟨0, 0⟩

private theorem Through1670Agreement (i : ℕ) (lower : 1668 ≤ i) (upper : i < 1670) :
    FivePackedReplay.Through1670.observe i = (Through1670Caps i).check := by
  have whereAt : i = 1668 ∨ i = 1669 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1670Segment : ObservedSegment Through1670Caps 1668 1670 FivePackedReplay.Through1670.initial FivePackedReplay.Through1670.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1670.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1670.replay Through1670Agreement

private noncomputable def Through1672Caps : ℕ → Limits
  | 1670 => FivePackedReplay.Through1672.caps1670
  | 1671 => FivePackedReplay.Through1672.caps1671
  | _ => ⟨0, 0⟩

private theorem Through1672Agreement (i : ℕ) (lower : 1670 ≤ i) (upper : i < 1672) :
    FivePackedReplay.Through1672.observe i = (Through1672Caps i).check := by
  have whereAt : i = 1670 ∨ i = 1671 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1672Segment : ObservedSegment Through1672Caps 1670 1672 FivePackedReplay.Through1672.initial FivePackedReplay.Through1672.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1672.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1672.replay Through1672Agreement

private noncomputable def Through1674Caps : ℕ → Limits
  | 1672 => FivePackedReplay.Through1674.caps1672
  | 1673 => FivePackedReplay.Through1674.caps1673
  | _ => ⟨0, 0⟩

private theorem Through1674Agreement (i : ℕ) (lower : 1672 ≤ i) (upper : i < 1674) :
    FivePackedReplay.Through1674.observe i = (Through1674Caps i).check := by
  have whereAt : i = 1672 ∨ i = 1673 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1674Segment : ObservedSegment Through1674Caps 1672 1674 FivePackedReplay.Through1674.initial FivePackedReplay.Through1674.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1674.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1674.replay Through1674Agreement

private noncomputable def Through1676Caps : ℕ → Limits
  | 1674 => FivePackedReplay.Through1676.caps1674
  | 1675 => FivePackedReplay.Through1676.caps1675
  | _ => ⟨0, 0⟩

private theorem Through1676Agreement (i : ℕ) (lower : 1674 ≤ i) (upper : i < 1676) :
    FivePackedReplay.Through1676.observe i = (Through1676Caps i).check := by
  have whereAt : i = 1674 ∨ i = 1675 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1676Segment : ObservedSegment Through1676Caps 1674 1676 FivePackedReplay.Through1676.initial FivePackedReplay.Through1676.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1676.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1676.replay Through1676Agreement

private noncomputable def Through1678Caps : ℕ → Limits
  | 1676 => FivePackedReplay.Through1678.caps1676
  | 1677 => FivePackedReplay.Through1678.caps1677
  | _ => ⟨0, 0⟩

private theorem Through1678Agreement (i : ℕ) (lower : 1676 ≤ i) (upper : i < 1678) :
    FivePackedReplay.Through1678.observe i = (Through1678Caps i).check := by
  have whereAt : i = 1676 ∨ i = 1677 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1678Segment : ObservedSegment Through1678Caps 1676 1678 FivePackedReplay.Through1678.initial FivePackedReplay.Through1678.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1678.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1678.replay Through1678Agreement

private noncomputable def Through1680Caps : ℕ → Limits
  | 1678 => FivePackedReplay.Through1680.caps1678
  | 1679 => FivePackedReplay.Through1680.caps1679
  | _ => ⟨0, 0⟩

private theorem Through1680Agreement (i : ℕ) (lower : 1678 ≤ i) (upper : i < 1680) :
    FivePackedReplay.Through1680.observe i = (Through1680Caps i).check := by
  have whereAt : i = 1678 ∨ i = 1679 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1680Segment : ObservedSegment Through1680Caps 1678 1680 FivePackedReplay.Through1680.initial FivePackedReplay.Through1680.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1680.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1680.replay Through1680Agreement

private noncomputable def Through1682Caps : ℕ → Limits
  | 1680 => FivePackedReplay.Through1682.caps1680
  | 1681 => FivePackedReplay.Through1682.caps1681
  | _ => ⟨0, 0⟩

private theorem Through1682Agreement (i : ℕ) (lower : 1680 ≤ i) (upper : i < 1682) :
    FivePackedReplay.Through1682.observe i = (Through1682Caps i).check := by
  have whereAt : i = 1680 ∨ i = 1681 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1682Segment : ObservedSegment Through1682Caps 1680 1682 FivePackedReplay.Through1682.initial FivePackedReplay.Through1682.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1682.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1682.replay Through1682Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1658 (splitLimits 1646 (splitLimits 1640 (splitLimits 1636 Through1636Caps (splitLimits 1638 Through1638Caps Through1640Caps)) (splitLimits 1642 Through1642Caps (splitLimits 1644 Through1644Caps Through1646Caps))) (splitLimits 1652 (splitLimits 1648 Through1648Caps (splitLimits 1650 Through1650Caps Through1652Caps)) (splitLimits 1654 Through1654Caps (splitLimits 1656 Through1656Caps Through1658Caps)))) (splitLimits 1670 (splitLimits 1664 (splitLimits 1660 Through1660Caps (splitLimits 1662 Through1662Caps Through1664Caps)) (splitLimits 1666 Through1666Caps (splitLimits 1668 Through1668Caps Through1670Caps))) (splitLimits 1676 (splitLimits 1672 Through1672Caps (splitLimits 1674 Through1674Caps Through1676Caps)) (splitLimits 1678 Through1678Caps (splitLimits 1680 Through1680Caps Through1682Caps)))))

theorem segment : ObservedSegment limits 1634 1682
    FivePackedReplay.Through1636.initial FivePackedReplay.Through1682.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1636Segment (ObservedSegment.join Through1638Segment Through1640Segment)) (ObservedSegment.join Through1642Segment (ObservedSegment.join Through1644Segment Through1646Segment))) (ObservedSegment.join (ObservedSegment.join Through1648Segment (ObservedSegment.join Through1650Segment Through1652Segment)) (ObservedSegment.join Through1654Segment (ObservedSegment.join Through1656Segment Through1658Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1660Segment (ObservedSegment.join Through1662Segment Through1664Segment)) (ObservedSegment.join Through1666Segment (ObservedSegment.join Through1668Segment Through1670Segment))) (ObservedSegment.join (ObservedSegment.join Through1672Segment (ObservedSegment.join Through1674Segment Through1676Segment)) (ObservedSegment.join Through1678Segment (ObservedSegment.join Through1680Segment Through1682Segment)))))

end FiveObservedChunk1682
