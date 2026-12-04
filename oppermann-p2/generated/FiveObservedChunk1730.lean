import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1684
import Through1686
import Through1688
import Through1690
import Through1692
import Through1694
import Through1696
import Through1698
import Through1700
import Through1702
import Through1704
import Through1706
import Through1708
import Through1710
import Through1712
import Through1714
import Through1716
import Through1718
import Through1720
import Through1722
import Through1724
import Through1726
import Through1728
import Through1730
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1730

private noncomputable def Through1684Caps : ℕ → Limits
  | 1682 => FivePackedReplay.Through1684.caps1682
  | 1683 => FivePackedReplay.Through1684.caps1683
  | _ => ⟨0, 0⟩

private theorem Through1684Agreement (i : ℕ) (lower : 1682 ≤ i) (upper : i < 1684) :
    FivePackedReplay.Through1684.observe i = (Through1684Caps i).check := by
  have whereAt : i = 1682 ∨ i = 1683 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1684Segment : ObservedSegment Through1684Caps 1682 1684 FivePackedReplay.Through1684.initial FivePackedReplay.Through1684.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1684.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1684.replay Through1684Agreement

private noncomputable def Through1686Caps : ℕ → Limits
  | 1684 => FivePackedReplay.Through1686.caps1684
  | 1685 => FivePackedReplay.Through1686.caps1685
  | _ => ⟨0, 0⟩

private theorem Through1686Agreement (i : ℕ) (lower : 1684 ≤ i) (upper : i < 1686) :
    FivePackedReplay.Through1686.observe i = (Through1686Caps i).check := by
  have whereAt : i = 1684 ∨ i = 1685 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1686Segment : ObservedSegment Through1686Caps 1684 1686 FivePackedReplay.Through1686.initial FivePackedReplay.Through1686.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1686.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1686.replay Through1686Agreement

private noncomputable def Through1688Caps : ℕ → Limits
  | 1686 => FivePackedReplay.Through1688.caps1686
  | 1687 => FivePackedReplay.Through1688.caps1687
  | _ => ⟨0, 0⟩

private theorem Through1688Agreement (i : ℕ) (lower : 1686 ≤ i) (upper : i < 1688) :
    FivePackedReplay.Through1688.observe i = (Through1688Caps i).check := by
  have whereAt : i = 1686 ∨ i = 1687 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1688Segment : ObservedSegment Through1688Caps 1686 1688 FivePackedReplay.Through1688.initial FivePackedReplay.Through1688.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1688.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1688.replay Through1688Agreement

private noncomputable def Through1690Caps : ℕ → Limits
  | 1688 => FivePackedReplay.Through1690.caps1688
  | 1689 => FivePackedReplay.Through1690.caps1689
  | _ => ⟨0, 0⟩

private theorem Through1690Agreement (i : ℕ) (lower : 1688 ≤ i) (upper : i < 1690) :
    FivePackedReplay.Through1690.observe i = (Through1690Caps i).check := by
  have whereAt : i = 1688 ∨ i = 1689 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1690Segment : ObservedSegment Through1690Caps 1688 1690 FivePackedReplay.Through1690.initial FivePackedReplay.Through1690.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1690.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1690.replay Through1690Agreement

private noncomputable def Through1692Caps : ℕ → Limits
  | 1690 => FivePackedReplay.Through1692.caps1690
  | 1691 => FivePackedReplay.Through1692.caps1691
  | _ => ⟨0, 0⟩

private theorem Through1692Agreement (i : ℕ) (lower : 1690 ≤ i) (upper : i < 1692) :
    FivePackedReplay.Through1692.observe i = (Through1692Caps i).check := by
  have whereAt : i = 1690 ∨ i = 1691 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1692Segment : ObservedSegment Through1692Caps 1690 1692 FivePackedReplay.Through1692.initial FivePackedReplay.Through1692.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1692.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1692.replay Through1692Agreement

private noncomputable def Through1694Caps : ℕ → Limits
  | 1692 => FivePackedReplay.Through1694.caps1692
  | 1693 => FivePackedReplay.Through1694.caps1693
  | _ => ⟨0, 0⟩

private theorem Through1694Agreement (i : ℕ) (lower : 1692 ≤ i) (upper : i < 1694) :
    FivePackedReplay.Through1694.observe i = (Through1694Caps i).check := by
  have whereAt : i = 1692 ∨ i = 1693 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1694Segment : ObservedSegment Through1694Caps 1692 1694 FivePackedReplay.Through1694.initial FivePackedReplay.Through1694.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1694.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1694.replay Through1694Agreement

private noncomputable def Through1696Caps : ℕ → Limits
  | 1694 => FivePackedReplay.Through1696.caps1694
  | 1695 => FivePackedReplay.Through1696.caps1695
  | _ => ⟨0, 0⟩

private theorem Through1696Agreement (i : ℕ) (lower : 1694 ≤ i) (upper : i < 1696) :
    FivePackedReplay.Through1696.observe i = (Through1696Caps i).check := by
  have whereAt : i = 1694 ∨ i = 1695 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1696Segment : ObservedSegment Through1696Caps 1694 1696 FivePackedReplay.Through1696.initial FivePackedReplay.Through1696.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1696.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1696.replay Through1696Agreement

private noncomputable def Through1698Caps : ℕ → Limits
  | 1696 => FivePackedReplay.Through1698.caps1696
  | 1697 => FivePackedReplay.Through1698.caps1697
  | _ => ⟨0, 0⟩

private theorem Through1698Agreement (i : ℕ) (lower : 1696 ≤ i) (upper : i < 1698) :
    FivePackedReplay.Through1698.observe i = (Through1698Caps i).check := by
  have whereAt : i = 1696 ∨ i = 1697 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1698Segment : ObservedSegment Through1698Caps 1696 1698 FivePackedReplay.Through1698.initial FivePackedReplay.Through1698.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1698.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1698.replay Through1698Agreement

private noncomputable def Through1700Caps : ℕ → Limits
  | 1698 => FivePackedReplay.Through1700.caps1698
  | 1699 => FivePackedReplay.Through1700.caps1699
  | _ => ⟨0, 0⟩

private theorem Through1700Agreement (i : ℕ) (lower : 1698 ≤ i) (upper : i < 1700) :
    FivePackedReplay.Through1700.observe i = (Through1700Caps i).check := by
  have whereAt : i = 1698 ∨ i = 1699 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1700Segment : ObservedSegment Through1700Caps 1698 1700 FivePackedReplay.Through1700.initial FivePackedReplay.Through1700.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1700.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1700.replay Through1700Agreement

private noncomputable def Through1702Caps : ℕ → Limits
  | 1700 => FivePackedReplay.Through1702.caps1700
  | 1701 => FivePackedReplay.Through1702.caps1701
  | _ => ⟨0, 0⟩

private theorem Through1702Agreement (i : ℕ) (lower : 1700 ≤ i) (upper : i < 1702) :
    FivePackedReplay.Through1702.observe i = (Through1702Caps i).check := by
  have whereAt : i = 1700 ∨ i = 1701 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1702Segment : ObservedSegment Through1702Caps 1700 1702 FivePackedReplay.Through1702.initial FivePackedReplay.Through1702.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1702.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1702.replay Through1702Agreement

private noncomputable def Through1704Caps : ℕ → Limits
  | 1702 => FivePackedReplay.Through1704.caps1702
  | 1703 => FivePackedReplay.Through1704.caps1703
  | _ => ⟨0, 0⟩

private theorem Through1704Agreement (i : ℕ) (lower : 1702 ≤ i) (upper : i < 1704) :
    FivePackedReplay.Through1704.observe i = (Through1704Caps i).check := by
  have whereAt : i = 1702 ∨ i = 1703 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1704Segment : ObservedSegment Through1704Caps 1702 1704 FivePackedReplay.Through1704.initial FivePackedReplay.Through1704.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1704.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1704.replay Through1704Agreement

private noncomputable def Through1706Caps : ℕ → Limits
  | 1704 => FivePackedReplay.Through1706.caps1704
  | 1705 => FivePackedReplay.Through1706.caps1705
  | _ => ⟨0, 0⟩

private theorem Through1706Agreement (i : ℕ) (lower : 1704 ≤ i) (upper : i < 1706) :
    FivePackedReplay.Through1706.observe i = (Through1706Caps i).check := by
  have whereAt : i = 1704 ∨ i = 1705 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1706Segment : ObservedSegment Through1706Caps 1704 1706 FivePackedReplay.Through1706.initial FivePackedReplay.Through1706.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1706.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1706.replay Through1706Agreement

private noncomputable def Through1708Caps : ℕ → Limits
  | 1706 => FivePackedReplay.Through1708.caps1706
  | 1707 => FivePackedReplay.Through1708.caps1707
  | _ => ⟨0, 0⟩

private theorem Through1708Agreement (i : ℕ) (lower : 1706 ≤ i) (upper : i < 1708) :
    FivePackedReplay.Through1708.observe i = (Through1708Caps i).check := by
  have whereAt : i = 1706 ∨ i = 1707 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1708Segment : ObservedSegment Through1708Caps 1706 1708 FivePackedReplay.Through1708.initial FivePackedReplay.Through1708.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1708.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1708.replay Through1708Agreement

private noncomputable def Through1710Caps : ℕ → Limits
  | 1708 => FivePackedReplay.Through1710.caps1708
  | 1709 => FivePackedReplay.Through1710.caps1709
  | _ => ⟨0, 0⟩

private theorem Through1710Agreement (i : ℕ) (lower : 1708 ≤ i) (upper : i < 1710) :
    FivePackedReplay.Through1710.observe i = (Through1710Caps i).check := by
  have whereAt : i = 1708 ∨ i = 1709 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1710Segment : ObservedSegment Through1710Caps 1708 1710 FivePackedReplay.Through1710.initial FivePackedReplay.Through1710.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1710.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1710.replay Through1710Agreement

private noncomputable def Through1712Caps : ℕ → Limits
  | 1710 => FivePackedReplay.Through1712.caps1710
  | 1711 => FivePackedReplay.Through1712.caps1711
  | _ => ⟨0, 0⟩

private theorem Through1712Agreement (i : ℕ) (lower : 1710 ≤ i) (upper : i < 1712) :
    FivePackedReplay.Through1712.observe i = (Through1712Caps i).check := by
  have whereAt : i = 1710 ∨ i = 1711 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1712Segment : ObservedSegment Through1712Caps 1710 1712 FivePackedReplay.Through1712.initial FivePackedReplay.Through1712.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1712.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1712.replay Through1712Agreement

private noncomputable def Through1714Caps : ℕ → Limits
  | 1712 => FivePackedReplay.Through1714.caps1712
  | 1713 => FivePackedReplay.Through1714.caps1713
  | _ => ⟨0, 0⟩

private theorem Through1714Agreement (i : ℕ) (lower : 1712 ≤ i) (upper : i < 1714) :
    FivePackedReplay.Through1714.observe i = (Through1714Caps i).check := by
  have whereAt : i = 1712 ∨ i = 1713 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1714Segment : ObservedSegment Through1714Caps 1712 1714 FivePackedReplay.Through1714.initial FivePackedReplay.Through1714.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1714.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1714.replay Through1714Agreement

private noncomputable def Through1716Caps : ℕ → Limits
  | 1714 => FivePackedReplay.Through1716.caps1714
  | 1715 => FivePackedReplay.Through1716.caps1715
  | _ => ⟨0, 0⟩

private theorem Through1716Agreement (i : ℕ) (lower : 1714 ≤ i) (upper : i < 1716) :
    FivePackedReplay.Through1716.observe i = (Through1716Caps i).check := by
  have whereAt : i = 1714 ∨ i = 1715 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1716Segment : ObservedSegment Through1716Caps 1714 1716 FivePackedReplay.Through1716.initial FivePackedReplay.Through1716.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1716.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1716.replay Through1716Agreement

private noncomputable def Through1718Caps : ℕ → Limits
  | 1716 => FivePackedReplay.Through1718.caps1716
  | 1717 => FivePackedReplay.Through1718.caps1717
  | _ => ⟨0, 0⟩

private theorem Through1718Agreement (i : ℕ) (lower : 1716 ≤ i) (upper : i < 1718) :
    FivePackedReplay.Through1718.observe i = (Through1718Caps i).check := by
  have whereAt : i = 1716 ∨ i = 1717 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1718Segment : ObservedSegment Through1718Caps 1716 1718 FivePackedReplay.Through1718.initial FivePackedReplay.Through1718.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1718.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1718.replay Through1718Agreement

private noncomputable def Through1720Caps : ℕ → Limits
  | 1718 => FivePackedReplay.Through1720.caps1718
  | 1719 => FivePackedReplay.Through1720.caps1719
  | _ => ⟨0, 0⟩

private theorem Through1720Agreement (i : ℕ) (lower : 1718 ≤ i) (upper : i < 1720) :
    FivePackedReplay.Through1720.observe i = (Through1720Caps i).check := by
  have whereAt : i = 1718 ∨ i = 1719 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1720Segment : ObservedSegment Through1720Caps 1718 1720 FivePackedReplay.Through1720.initial FivePackedReplay.Through1720.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1720.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1720.replay Through1720Agreement

private noncomputable def Through1722Caps : ℕ → Limits
  | 1720 => FivePackedReplay.Through1722.caps1720
  | 1721 => FivePackedReplay.Through1722.caps1721
  | _ => ⟨0, 0⟩

private theorem Through1722Agreement (i : ℕ) (lower : 1720 ≤ i) (upper : i < 1722) :
    FivePackedReplay.Through1722.observe i = (Through1722Caps i).check := by
  have whereAt : i = 1720 ∨ i = 1721 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1722Segment : ObservedSegment Through1722Caps 1720 1722 FivePackedReplay.Through1722.initial FivePackedReplay.Through1722.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1722.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1722.replay Through1722Agreement

private noncomputable def Through1724Caps : ℕ → Limits
  | 1722 => FivePackedReplay.Through1724.caps1722
  | 1723 => FivePackedReplay.Through1724.caps1723
  | _ => ⟨0, 0⟩

private theorem Through1724Agreement (i : ℕ) (lower : 1722 ≤ i) (upper : i < 1724) :
    FivePackedReplay.Through1724.observe i = (Through1724Caps i).check := by
  have whereAt : i = 1722 ∨ i = 1723 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1724Segment : ObservedSegment Through1724Caps 1722 1724 FivePackedReplay.Through1724.initial FivePackedReplay.Through1724.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1724.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1724.replay Through1724Agreement

private noncomputable def Through1726Caps : ℕ → Limits
  | 1724 => FivePackedReplay.Through1726.caps1724
  | 1725 => FivePackedReplay.Through1726.caps1725
  | _ => ⟨0, 0⟩

private theorem Through1726Agreement (i : ℕ) (lower : 1724 ≤ i) (upper : i < 1726) :
    FivePackedReplay.Through1726.observe i = (Through1726Caps i).check := by
  have whereAt : i = 1724 ∨ i = 1725 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1726Segment : ObservedSegment Through1726Caps 1724 1726 FivePackedReplay.Through1726.initial FivePackedReplay.Through1726.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1726.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1726.replay Through1726Agreement

private noncomputable def Through1728Caps : ℕ → Limits
  | 1726 => FivePackedReplay.Through1728.caps1726
  | 1727 => FivePackedReplay.Through1728.caps1727
  | _ => ⟨0, 0⟩

private theorem Through1728Agreement (i : ℕ) (lower : 1726 ≤ i) (upper : i < 1728) :
    FivePackedReplay.Through1728.observe i = (Through1728Caps i).check := by
  have whereAt : i = 1726 ∨ i = 1727 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1728Segment : ObservedSegment Through1728Caps 1726 1728 FivePackedReplay.Through1728.initial FivePackedReplay.Through1728.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1728.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1728.replay Through1728Agreement

private noncomputable def Through1730Caps : ℕ → Limits
  | 1728 => FivePackedReplay.Through1730.caps1728
  | 1729 => FivePackedReplay.Through1730.caps1729
  | _ => ⟨0, 0⟩

private theorem Through1730Agreement (i : ℕ) (lower : 1728 ≤ i) (upper : i < 1730) :
    FivePackedReplay.Through1730.observe i = (Through1730Caps i).check := by
  have whereAt : i = 1728 ∨ i = 1729 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1730Segment : ObservedSegment Through1730Caps 1728 1730 FivePackedReplay.Through1730.initial FivePackedReplay.Through1730.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1730.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1730.replay Through1730Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1706 (splitLimits 1694 (splitLimits 1688 (splitLimits 1684 Through1684Caps (splitLimits 1686 Through1686Caps Through1688Caps)) (splitLimits 1690 Through1690Caps (splitLimits 1692 Through1692Caps Through1694Caps))) (splitLimits 1700 (splitLimits 1696 Through1696Caps (splitLimits 1698 Through1698Caps Through1700Caps)) (splitLimits 1702 Through1702Caps (splitLimits 1704 Through1704Caps Through1706Caps)))) (splitLimits 1718 (splitLimits 1712 (splitLimits 1708 Through1708Caps (splitLimits 1710 Through1710Caps Through1712Caps)) (splitLimits 1714 Through1714Caps (splitLimits 1716 Through1716Caps Through1718Caps))) (splitLimits 1724 (splitLimits 1720 Through1720Caps (splitLimits 1722 Through1722Caps Through1724Caps)) (splitLimits 1726 Through1726Caps (splitLimits 1728 Through1728Caps Through1730Caps)))))

theorem segment : ObservedSegment limits 1682 1730
    FivePackedReplay.Through1684.initial FivePackedReplay.Through1730.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1684Segment (ObservedSegment.join Through1686Segment Through1688Segment)) (ObservedSegment.join Through1690Segment (ObservedSegment.join Through1692Segment Through1694Segment))) (ObservedSegment.join (ObservedSegment.join Through1696Segment (ObservedSegment.join Through1698Segment Through1700Segment)) (ObservedSegment.join Through1702Segment (ObservedSegment.join Through1704Segment Through1706Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1708Segment (ObservedSegment.join Through1710Segment Through1712Segment)) (ObservedSegment.join Through1714Segment (ObservedSegment.join Through1716Segment Through1718Segment))) (ObservedSegment.join (ObservedSegment.join Through1720Segment (ObservedSegment.join Through1722Segment Through1724Segment)) (ObservedSegment.join Through1726Segment (ObservedSegment.join Through1728Segment Through1730Segment)))))

end FiveObservedChunk1730
