import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1732
import Through1734
import Through1736
import Through1738
import Through1740
import Through1742
import Through1744
import Through1746
import Through1748
import Through1750
import Through1752
import Through1754
import Through1756
import Through1758
import Through1760
import Through1762
import Through1764
import Through1766
import Through1768
import Through1770
import Through1772
import Through1774
import Through1776
import Through1778
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1778

private noncomputable def Through1732Caps : ℕ → Limits
  | 1730 => FivePackedReplay.Through1732.caps1730
  | 1731 => FivePackedReplay.Through1732.caps1731
  | _ => ⟨0, 0⟩

private theorem Through1732Agreement (i : ℕ) (lower : 1730 ≤ i) (upper : i < 1732) :
    FivePackedReplay.Through1732.observe i = (Through1732Caps i).check := by
  have whereAt : i = 1730 ∨ i = 1731 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1732Segment : ObservedSegment Through1732Caps 1730 1732 FivePackedReplay.Through1732.initial FivePackedReplay.Through1732.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1732.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1732.replay Through1732Agreement

private noncomputable def Through1734Caps : ℕ → Limits
  | 1732 => FivePackedReplay.Through1734.caps1732
  | 1733 => FivePackedReplay.Through1734.caps1733
  | _ => ⟨0, 0⟩

private theorem Through1734Agreement (i : ℕ) (lower : 1732 ≤ i) (upper : i < 1734) :
    FivePackedReplay.Through1734.observe i = (Through1734Caps i).check := by
  have whereAt : i = 1732 ∨ i = 1733 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1734Segment : ObservedSegment Through1734Caps 1732 1734 FivePackedReplay.Through1734.initial FivePackedReplay.Through1734.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1734.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1734.replay Through1734Agreement

private noncomputable def Through1736Caps : ℕ → Limits
  | 1734 => FivePackedReplay.Through1736.caps1734
  | 1735 => FivePackedReplay.Through1736.caps1735
  | _ => ⟨0, 0⟩

private theorem Through1736Agreement (i : ℕ) (lower : 1734 ≤ i) (upper : i < 1736) :
    FivePackedReplay.Through1736.observe i = (Through1736Caps i).check := by
  have whereAt : i = 1734 ∨ i = 1735 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1736Segment : ObservedSegment Through1736Caps 1734 1736 FivePackedReplay.Through1736.initial FivePackedReplay.Through1736.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1736.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1736.replay Through1736Agreement

private noncomputable def Through1738Caps : ℕ → Limits
  | 1736 => FivePackedReplay.Through1738.caps1736
  | 1737 => FivePackedReplay.Through1738.caps1737
  | _ => ⟨0, 0⟩

private theorem Through1738Agreement (i : ℕ) (lower : 1736 ≤ i) (upper : i < 1738) :
    FivePackedReplay.Through1738.observe i = (Through1738Caps i).check := by
  have whereAt : i = 1736 ∨ i = 1737 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1738Segment : ObservedSegment Through1738Caps 1736 1738 FivePackedReplay.Through1738.initial FivePackedReplay.Through1738.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1738.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1738.replay Through1738Agreement

private noncomputable def Through1740Caps : ℕ → Limits
  | 1738 => FivePackedReplay.Through1740.caps1738
  | 1739 => FivePackedReplay.Through1740.caps1739
  | _ => ⟨0, 0⟩

private theorem Through1740Agreement (i : ℕ) (lower : 1738 ≤ i) (upper : i < 1740) :
    FivePackedReplay.Through1740.observe i = (Through1740Caps i).check := by
  have whereAt : i = 1738 ∨ i = 1739 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1740Segment : ObservedSegment Through1740Caps 1738 1740 FivePackedReplay.Through1740.initial FivePackedReplay.Through1740.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1740.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1740.replay Through1740Agreement

private noncomputable def Through1742Caps : ℕ → Limits
  | 1740 => FivePackedReplay.Through1742.caps1740
  | 1741 => FivePackedReplay.Through1742.caps1741
  | _ => ⟨0, 0⟩

private theorem Through1742Agreement (i : ℕ) (lower : 1740 ≤ i) (upper : i < 1742) :
    FivePackedReplay.Through1742.observe i = (Through1742Caps i).check := by
  have whereAt : i = 1740 ∨ i = 1741 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1742Segment : ObservedSegment Through1742Caps 1740 1742 FivePackedReplay.Through1742.initial FivePackedReplay.Through1742.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1742.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1742.replay Through1742Agreement

private noncomputable def Through1744Caps : ℕ → Limits
  | 1742 => FivePackedReplay.Through1744.caps1742
  | 1743 => FivePackedReplay.Through1744.caps1743
  | _ => ⟨0, 0⟩

private theorem Through1744Agreement (i : ℕ) (lower : 1742 ≤ i) (upper : i < 1744) :
    FivePackedReplay.Through1744.observe i = (Through1744Caps i).check := by
  have whereAt : i = 1742 ∨ i = 1743 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1744Segment : ObservedSegment Through1744Caps 1742 1744 FivePackedReplay.Through1744.initial FivePackedReplay.Through1744.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1744.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1744.replay Through1744Agreement

private noncomputable def Through1746Caps : ℕ → Limits
  | 1744 => FivePackedReplay.Through1746.caps1744
  | 1745 => FivePackedReplay.Through1746.caps1745
  | _ => ⟨0, 0⟩

private theorem Through1746Agreement (i : ℕ) (lower : 1744 ≤ i) (upper : i < 1746) :
    FivePackedReplay.Through1746.observe i = (Through1746Caps i).check := by
  have whereAt : i = 1744 ∨ i = 1745 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1746Segment : ObservedSegment Through1746Caps 1744 1746 FivePackedReplay.Through1746.initial FivePackedReplay.Through1746.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1746.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1746.replay Through1746Agreement

private noncomputable def Through1748Caps : ℕ → Limits
  | 1746 => FivePackedReplay.Through1748.caps1746
  | 1747 => FivePackedReplay.Through1748.caps1747
  | _ => ⟨0, 0⟩

private theorem Through1748Agreement (i : ℕ) (lower : 1746 ≤ i) (upper : i < 1748) :
    FivePackedReplay.Through1748.observe i = (Through1748Caps i).check := by
  have whereAt : i = 1746 ∨ i = 1747 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1748Segment : ObservedSegment Through1748Caps 1746 1748 FivePackedReplay.Through1748.initial FivePackedReplay.Through1748.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1748.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1748.replay Through1748Agreement

private noncomputable def Through1750Caps : ℕ → Limits
  | 1748 => FivePackedReplay.Through1750.caps1748
  | 1749 => FivePackedReplay.Through1750.caps1749
  | _ => ⟨0, 0⟩

private theorem Through1750Agreement (i : ℕ) (lower : 1748 ≤ i) (upper : i < 1750) :
    FivePackedReplay.Through1750.observe i = (Through1750Caps i).check := by
  have whereAt : i = 1748 ∨ i = 1749 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1750Segment : ObservedSegment Through1750Caps 1748 1750 FivePackedReplay.Through1750.initial FivePackedReplay.Through1750.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1750.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1750.replay Through1750Agreement

private noncomputable def Through1752Caps : ℕ → Limits
  | 1750 => FivePackedReplay.Through1752.caps1750
  | 1751 => FivePackedReplay.Through1752.caps1751
  | _ => ⟨0, 0⟩

private theorem Through1752Agreement (i : ℕ) (lower : 1750 ≤ i) (upper : i < 1752) :
    FivePackedReplay.Through1752.observe i = (Through1752Caps i).check := by
  have whereAt : i = 1750 ∨ i = 1751 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1752Segment : ObservedSegment Through1752Caps 1750 1752 FivePackedReplay.Through1752.initial FivePackedReplay.Through1752.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1752.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1752.replay Through1752Agreement

private noncomputable def Through1754Caps : ℕ → Limits
  | 1752 => FivePackedReplay.Through1754.caps1752
  | 1753 => FivePackedReplay.Through1754.caps1753
  | _ => ⟨0, 0⟩

private theorem Through1754Agreement (i : ℕ) (lower : 1752 ≤ i) (upper : i < 1754) :
    FivePackedReplay.Through1754.observe i = (Through1754Caps i).check := by
  have whereAt : i = 1752 ∨ i = 1753 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1754Segment : ObservedSegment Through1754Caps 1752 1754 FivePackedReplay.Through1754.initial FivePackedReplay.Through1754.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1754.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1754.replay Through1754Agreement

private noncomputable def Through1756Caps : ℕ → Limits
  | 1754 => FivePackedReplay.Through1756.caps1754
  | 1755 => FivePackedReplay.Through1756.caps1755
  | _ => ⟨0, 0⟩

private theorem Through1756Agreement (i : ℕ) (lower : 1754 ≤ i) (upper : i < 1756) :
    FivePackedReplay.Through1756.observe i = (Through1756Caps i).check := by
  have whereAt : i = 1754 ∨ i = 1755 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1756Segment : ObservedSegment Through1756Caps 1754 1756 FivePackedReplay.Through1756.initial FivePackedReplay.Through1756.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1756.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1756.replay Through1756Agreement

private noncomputable def Through1758Caps : ℕ → Limits
  | 1756 => FivePackedReplay.Through1758.caps1756
  | 1757 => FivePackedReplay.Through1758.caps1757
  | _ => ⟨0, 0⟩

private theorem Through1758Agreement (i : ℕ) (lower : 1756 ≤ i) (upper : i < 1758) :
    FivePackedReplay.Through1758.observe i = (Through1758Caps i).check := by
  have whereAt : i = 1756 ∨ i = 1757 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1758Segment : ObservedSegment Through1758Caps 1756 1758 FivePackedReplay.Through1758.initial FivePackedReplay.Through1758.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1758.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1758.replay Through1758Agreement

private noncomputable def Through1760Caps : ℕ → Limits
  | 1758 => FivePackedReplay.Through1760.caps1758
  | 1759 => FivePackedReplay.Through1760.caps1759
  | _ => ⟨0, 0⟩

private theorem Through1760Agreement (i : ℕ) (lower : 1758 ≤ i) (upper : i < 1760) :
    FivePackedReplay.Through1760.observe i = (Through1760Caps i).check := by
  have whereAt : i = 1758 ∨ i = 1759 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1760Segment : ObservedSegment Through1760Caps 1758 1760 FivePackedReplay.Through1760.initial FivePackedReplay.Through1760.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1760.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1760.replay Through1760Agreement

private noncomputable def Through1762Caps : ℕ → Limits
  | 1760 => FivePackedReplay.Through1762.caps1760
  | 1761 => FivePackedReplay.Through1762.caps1761
  | _ => ⟨0, 0⟩

private theorem Through1762Agreement (i : ℕ) (lower : 1760 ≤ i) (upper : i < 1762) :
    FivePackedReplay.Through1762.observe i = (Through1762Caps i).check := by
  have whereAt : i = 1760 ∨ i = 1761 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1762Segment : ObservedSegment Through1762Caps 1760 1762 FivePackedReplay.Through1762.initial FivePackedReplay.Through1762.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1762.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1762.replay Through1762Agreement

private noncomputable def Through1764Caps : ℕ → Limits
  | 1762 => FivePackedReplay.Through1764.caps1762
  | 1763 => FivePackedReplay.Through1764.caps1763
  | _ => ⟨0, 0⟩

private theorem Through1764Agreement (i : ℕ) (lower : 1762 ≤ i) (upper : i < 1764) :
    FivePackedReplay.Through1764.observe i = (Through1764Caps i).check := by
  have whereAt : i = 1762 ∨ i = 1763 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1764Segment : ObservedSegment Through1764Caps 1762 1764 FivePackedReplay.Through1764.initial FivePackedReplay.Through1764.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1764.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1764.replay Through1764Agreement

private noncomputable def Through1766Caps : ℕ → Limits
  | 1764 => FivePackedReplay.Through1766.caps1764
  | 1765 => FivePackedReplay.Through1766.caps1765
  | _ => ⟨0, 0⟩

private theorem Through1766Agreement (i : ℕ) (lower : 1764 ≤ i) (upper : i < 1766) :
    FivePackedReplay.Through1766.observe i = (Through1766Caps i).check := by
  have whereAt : i = 1764 ∨ i = 1765 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1766Segment : ObservedSegment Through1766Caps 1764 1766 FivePackedReplay.Through1766.initial FivePackedReplay.Through1766.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1766.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1766.replay Through1766Agreement

private noncomputable def Through1768Caps : ℕ → Limits
  | 1766 => FivePackedReplay.Through1768.caps1766
  | 1767 => FivePackedReplay.Through1768.caps1767
  | _ => ⟨0, 0⟩

private theorem Through1768Agreement (i : ℕ) (lower : 1766 ≤ i) (upper : i < 1768) :
    FivePackedReplay.Through1768.observe i = (Through1768Caps i).check := by
  have whereAt : i = 1766 ∨ i = 1767 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1768Segment : ObservedSegment Through1768Caps 1766 1768 FivePackedReplay.Through1768.initial FivePackedReplay.Through1768.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1768.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1768.replay Through1768Agreement

private noncomputable def Through1770Caps : ℕ → Limits
  | 1768 => FivePackedReplay.Through1770.caps1768
  | 1769 => FivePackedReplay.Through1770.caps1769
  | _ => ⟨0, 0⟩

private theorem Through1770Agreement (i : ℕ) (lower : 1768 ≤ i) (upper : i < 1770) :
    FivePackedReplay.Through1770.observe i = (Through1770Caps i).check := by
  have whereAt : i = 1768 ∨ i = 1769 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1770Segment : ObservedSegment Through1770Caps 1768 1770 FivePackedReplay.Through1770.initial FivePackedReplay.Through1770.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1770.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1770.replay Through1770Agreement

private noncomputable def Through1772Caps : ℕ → Limits
  | 1770 => FivePackedReplay.Through1772.caps1770
  | 1771 => FivePackedReplay.Through1772.caps1771
  | _ => ⟨0, 0⟩

private theorem Through1772Agreement (i : ℕ) (lower : 1770 ≤ i) (upper : i < 1772) :
    FivePackedReplay.Through1772.observe i = (Through1772Caps i).check := by
  have whereAt : i = 1770 ∨ i = 1771 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1772Segment : ObservedSegment Through1772Caps 1770 1772 FivePackedReplay.Through1772.initial FivePackedReplay.Through1772.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1772.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1772.replay Through1772Agreement

private noncomputable def Through1774Caps : ℕ → Limits
  | 1772 => FivePackedReplay.Through1774.caps1772
  | 1773 => FivePackedReplay.Through1774.caps1773
  | _ => ⟨0, 0⟩

private theorem Through1774Agreement (i : ℕ) (lower : 1772 ≤ i) (upper : i < 1774) :
    FivePackedReplay.Through1774.observe i = (Through1774Caps i).check := by
  have whereAt : i = 1772 ∨ i = 1773 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1774Segment : ObservedSegment Through1774Caps 1772 1774 FivePackedReplay.Through1774.initial FivePackedReplay.Through1774.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1774.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1774.replay Through1774Agreement

private noncomputable def Through1776Caps : ℕ → Limits
  | 1774 => FivePackedReplay.Through1776.caps1774
  | 1775 => FivePackedReplay.Through1776.caps1775
  | _ => ⟨0, 0⟩

private theorem Through1776Agreement (i : ℕ) (lower : 1774 ≤ i) (upper : i < 1776) :
    FivePackedReplay.Through1776.observe i = (Through1776Caps i).check := by
  have whereAt : i = 1774 ∨ i = 1775 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1776Segment : ObservedSegment Through1776Caps 1774 1776 FivePackedReplay.Through1776.initial FivePackedReplay.Through1776.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1776.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1776.replay Through1776Agreement

private noncomputable def Through1778Caps : ℕ → Limits
  | 1776 => FivePackedReplay.Through1778.caps1776
  | 1777 => FivePackedReplay.Through1778.caps1777
  | _ => ⟨0, 0⟩

private theorem Through1778Agreement (i : ℕ) (lower : 1776 ≤ i) (upper : i < 1778) :
    FivePackedReplay.Through1778.observe i = (Through1778Caps i).check := by
  have whereAt : i = 1776 ∨ i = 1777 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1778Segment : ObservedSegment Through1778Caps 1776 1778 FivePackedReplay.Through1778.initial FivePackedReplay.Through1778.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1778.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1778.replay Through1778Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1754 (splitLimits 1742 (splitLimits 1736 (splitLimits 1732 Through1732Caps (splitLimits 1734 Through1734Caps Through1736Caps)) (splitLimits 1738 Through1738Caps (splitLimits 1740 Through1740Caps Through1742Caps))) (splitLimits 1748 (splitLimits 1744 Through1744Caps (splitLimits 1746 Through1746Caps Through1748Caps)) (splitLimits 1750 Through1750Caps (splitLimits 1752 Through1752Caps Through1754Caps)))) (splitLimits 1766 (splitLimits 1760 (splitLimits 1756 Through1756Caps (splitLimits 1758 Through1758Caps Through1760Caps)) (splitLimits 1762 Through1762Caps (splitLimits 1764 Through1764Caps Through1766Caps))) (splitLimits 1772 (splitLimits 1768 Through1768Caps (splitLimits 1770 Through1770Caps Through1772Caps)) (splitLimits 1774 Through1774Caps (splitLimits 1776 Through1776Caps Through1778Caps)))))

theorem segment : ObservedSegment limits 1730 1778
    FivePackedReplay.Through1732.initial FivePackedReplay.Through1778.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1732Segment (ObservedSegment.join Through1734Segment Through1736Segment)) (ObservedSegment.join Through1738Segment (ObservedSegment.join Through1740Segment Through1742Segment))) (ObservedSegment.join (ObservedSegment.join Through1744Segment (ObservedSegment.join Through1746Segment Through1748Segment)) (ObservedSegment.join Through1750Segment (ObservedSegment.join Through1752Segment Through1754Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1756Segment (ObservedSegment.join Through1758Segment Through1760Segment)) (ObservedSegment.join Through1762Segment (ObservedSegment.join Through1764Segment Through1766Segment))) (ObservedSegment.join (ObservedSegment.join Through1768Segment (ObservedSegment.join Through1770Segment Through1772Segment)) (ObservedSegment.join Through1774Segment (ObservedSegment.join Through1776Segment Through1778Segment)))))

end FiveObservedChunk1778
