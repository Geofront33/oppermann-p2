import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1780
import Through1782
import Through1784
import Through1786
import Through1788
import Through1790
import Through1792
import Through1794
import Through1796
import Through1798
import Through1800
import Through1802
import Through1804
import Through1806
import Through1808
import Through1810
import Through1812
import Through1814
import Through1816
import Through1818
import Through1820
import Through1822
import Through1824
import Through1826
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1826

private noncomputable def Through1780Caps : ℕ → Limits
  | 1778 => FivePackedReplay.Through1780.caps1778
  | 1779 => FivePackedReplay.Through1780.caps1779
  | _ => ⟨0, 0⟩

private theorem Through1780Agreement (i : ℕ) (lower : 1778 ≤ i) (upper : i < 1780) :
    FivePackedReplay.Through1780.observe i = (Through1780Caps i).check := by
  have whereAt : i = 1778 ∨ i = 1779 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1780Segment : ObservedSegment Through1780Caps 1778 1780 FivePackedReplay.Through1780.initial FivePackedReplay.Through1780.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1780.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1780.replay Through1780Agreement

private noncomputable def Through1782Caps : ℕ → Limits
  | 1780 => FivePackedReplay.Through1782.caps1780
  | 1781 => FivePackedReplay.Through1782.caps1781
  | _ => ⟨0, 0⟩

private theorem Through1782Agreement (i : ℕ) (lower : 1780 ≤ i) (upper : i < 1782) :
    FivePackedReplay.Through1782.observe i = (Through1782Caps i).check := by
  have whereAt : i = 1780 ∨ i = 1781 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1782Segment : ObservedSegment Through1782Caps 1780 1782 FivePackedReplay.Through1782.initial FivePackedReplay.Through1782.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1782.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1782.replay Through1782Agreement

private noncomputable def Through1784Caps : ℕ → Limits
  | 1782 => FivePackedReplay.Through1784.caps1782
  | 1783 => FivePackedReplay.Through1784.caps1783
  | _ => ⟨0, 0⟩

private theorem Through1784Agreement (i : ℕ) (lower : 1782 ≤ i) (upper : i < 1784) :
    FivePackedReplay.Through1784.observe i = (Through1784Caps i).check := by
  have whereAt : i = 1782 ∨ i = 1783 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1784Segment : ObservedSegment Through1784Caps 1782 1784 FivePackedReplay.Through1784.initial FivePackedReplay.Through1784.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1784.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1784.replay Through1784Agreement

private noncomputable def Through1786Caps : ℕ → Limits
  | 1784 => FivePackedReplay.Through1786.caps1784
  | 1785 => FivePackedReplay.Through1786.caps1785
  | _ => ⟨0, 0⟩

private theorem Through1786Agreement (i : ℕ) (lower : 1784 ≤ i) (upper : i < 1786) :
    FivePackedReplay.Through1786.observe i = (Through1786Caps i).check := by
  have whereAt : i = 1784 ∨ i = 1785 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1786Segment : ObservedSegment Through1786Caps 1784 1786 FivePackedReplay.Through1786.initial FivePackedReplay.Through1786.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1786.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1786.replay Through1786Agreement

private noncomputable def Through1788Caps : ℕ → Limits
  | 1786 => FivePackedReplay.Through1788.caps1786
  | 1787 => FivePackedReplay.Through1788.caps1787
  | _ => ⟨0, 0⟩

private theorem Through1788Agreement (i : ℕ) (lower : 1786 ≤ i) (upper : i < 1788) :
    FivePackedReplay.Through1788.observe i = (Through1788Caps i).check := by
  have whereAt : i = 1786 ∨ i = 1787 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1788Segment : ObservedSegment Through1788Caps 1786 1788 FivePackedReplay.Through1788.initial FivePackedReplay.Through1788.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1788.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1788.replay Through1788Agreement

private noncomputable def Through1790Caps : ℕ → Limits
  | 1788 => FivePackedReplay.Through1790.caps1788
  | 1789 => FivePackedReplay.Through1790.caps1789
  | _ => ⟨0, 0⟩

private theorem Through1790Agreement (i : ℕ) (lower : 1788 ≤ i) (upper : i < 1790) :
    FivePackedReplay.Through1790.observe i = (Through1790Caps i).check := by
  have whereAt : i = 1788 ∨ i = 1789 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1790Segment : ObservedSegment Through1790Caps 1788 1790 FivePackedReplay.Through1790.initial FivePackedReplay.Through1790.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1790.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1790.replay Through1790Agreement

private noncomputable def Through1792Caps : ℕ → Limits
  | 1790 => FivePackedReplay.Through1792.caps1790
  | 1791 => FivePackedReplay.Through1792.caps1791
  | _ => ⟨0, 0⟩

private theorem Through1792Agreement (i : ℕ) (lower : 1790 ≤ i) (upper : i < 1792) :
    FivePackedReplay.Through1792.observe i = (Through1792Caps i).check := by
  have whereAt : i = 1790 ∨ i = 1791 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1792Segment : ObservedSegment Through1792Caps 1790 1792 FivePackedReplay.Through1792.initial FivePackedReplay.Through1792.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1792.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1792.replay Through1792Agreement

private noncomputable def Through1794Caps : ℕ → Limits
  | 1792 => FivePackedReplay.Through1794.caps1792
  | 1793 => FivePackedReplay.Through1794.caps1793
  | _ => ⟨0, 0⟩

private theorem Through1794Agreement (i : ℕ) (lower : 1792 ≤ i) (upper : i < 1794) :
    FivePackedReplay.Through1794.observe i = (Through1794Caps i).check := by
  have whereAt : i = 1792 ∨ i = 1793 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1794Segment : ObservedSegment Through1794Caps 1792 1794 FivePackedReplay.Through1794.initial FivePackedReplay.Through1794.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1794.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1794.replay Through1794Agreement

private noncomputable def Through1796Caps : ℕ → Limits
  | 1794 => FivePackedReplay.Through1796.caps1794
  | 1795 => FivePackedReplay.Through1796.caps1795
  | _ => ⟨0, 0⟩

private theorem Through1796Agreement (i : ℕ) (lower : 1794 ≤ i) (upper : i < 1796) :
    FivePackedReplay.Through1796.observe i = (Through1796Caps i).check := by
  have whereAt : i = 1794 ∨ i = 1795 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1796Segment : ObservedSegment Through1796Caps 1794 1796 FivePackedReplay.Through1796.initial FivePackedReplay.Through1796.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1796.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1796.replay Through1796Agreement

private noncomputable def Through1798Caps : ℕ → Limits
  | 1796 => FivePackedReplay.Through1798.caps1796
  | 1797 => FivePackedReplay.Through1798.caps1797
  | _ => ⟨0, 0⟩

private theorem Through1798Agreement (i : ℕ) (lower : 1796 ≤ i) (upper : i < 1798) :
    FivePackedReplay.Through1798.observe i = (Through1798Caps i).check := by
  have whereAt : i = 1796 ∨ i = 1797 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1798Segment : ObservedSegment Through1798Caps 1796 1798 FivePackedReplay.Through1798.initial FivePackedReplay.Through1798.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1798.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1798.replay Through1798Agreement

private noncomputable def Through1800Caps : ℕ → Limits
  | 1798 => FivePackedReplay.Through1800.caps1798
  | 1799 => FivePackedReplay.Through1800.caps1799
  | _ => ⟨0, 0⟩

private theorem Through1800Agreement (i : ℕ) (lower : 1798 ≤ i) (upper : i < 1800) :
    FivePackedReplay.Through1800.observe i = (Through1800Caps i).check := by
  have whereAt : i = 1798 ∨ i = 1799 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1800Segment : ObservedSegment Through1800Caps 1798 1800 FivePackedReplay.Through1800.initial FivePackedReplay.Through1800.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1800.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1800.replay Through1800Agreement

private noncomputable def Through1802Caps : ℕ → Limits
  | 1800 => FivePackedReplay.Through1802.caps1800
  | 1801 => FivePackedReplay.Through1802.caps1801
  | _ => ⟨0, 0⟩

private theorem Through1802Agreement (i : ℕ) (lower : 1800 ≤ i) (upper : i < 1802) :
    FivePackedReplay.Through1802.observe i = (Through1802Caps i).check := by
  have whereAt : i = 1800 ∨ i = 1801 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1802Segment : ObservedSegment Through1802Caps 1800 1802 FivePackedReplay.Through1802.initial FivePackedReplay.Through1802.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1802.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1802.replay Through1802Agreement

private noncomputable def Through1804Caps : ℕ → Limits
  | 1802 => FivePackedReplay.Through1804.caps1802
  | 1803 => FivePackedReplay.Through1804.caps1803
  | _ => ⟨0, 0⟩

private theorem Through1804Agreement (i : ℕ) (lower : 1802 ≤ i) (upper : i < 1804) :
    FivePackedReplay.Through1804.observe i = (Through1804Caps i).check := by
  have whereAt : i = 1802 ∨ i = 1803 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1804Segment : ObservedSegment Through1804Caps 1802 1804 FivePackedReplay.Through1804.initial FivePackedReplay.Through1804.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1804.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1804.replay Through1804Agreement

private noncomputable def Through1806Caps : ℕ → Limits
  | 1804 => FivePackedReplay.Through1806.caps1804
  | 1805 => FivePackedReplay.Through1806.caps1805
  | _ => ⟨0, 0⟩

private theorem Through1806Agreement (i : ℕ) (lower : 1804 ≤ i) (upper : i < 1806) :
    FivePackedReplay.Through1806.observe i = (Through1806Caps i).check := by
  have whereAt : i = 1804 ∨ i = 1805 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1806Segment : ObservedSegment Through1806Caps 1804 1806 FivePackedReplay.Through1806.initial FivePackedReplay.Through1806.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1806.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1806.replay Through1806Agreement

private noncomputable def Through1808Caps : ℕ → Limits
  | 1806 => FivePackedReplay.Through1808.caps1806
  | 1807 => FivePackedReplay.Through1808.caps1807
  | _ => ⟨0, 0⟩

private theorem Through1808Agreement (i : ℕ) (lower : 1806 ≤ i) (upper : i < 1808) :
    FivePackedReplay.Through1808.observe i = (Through1808Caps i).check := by
  have whereAt : i = 1806 ∨ i = 1807 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1808Segment : ObservedSegment Through1808Caps 1806 1808 FivePackedReplay.Through1808.initial FivePackedReplay.Through1808.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1808.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1808.replay Through1808Agreement

private noncomputable def Through1810Caps : ℕ → Limits
  | 1808 => FivePackedReplay.Through1810.caps1808
  | 1809 => FivePackedReplay.Through1810.caps1809
  | _ => ⟨0, 0⟩

private theorem Through1810Agreement (i : ℕ) (lower : 1808 ≤ i) (upper : i < 1810) :
    FivePackedReplay.Through1810.observe i = (Through1810Caps i).check := by
  have whereAt : i = 1808 ∨ i = 1809 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1810Segment : ObservedSegment Through1810Caps 1808 1810 FivePackedReplay.Through1810.initial FivePackedReplay.Through1810.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1810.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1810.replay Through1810Agreement

private noncomputable def Through1812Caps : ℕ → Limits
  | 1810 => FivePackedReplay.Through1812.caps1810
  | 1811 => FivePackedReplay.Through1812.caps1811
  | _ => ⟨0, 0⟩

private theorem Through1812Agreement (i : ℕ) (lower : 1810 ≤ i) (upper : i < 1812) :
    FivePackedReplay.Through1812.observe i = (Through1812Caps i).check := by
  have whereAt : i = 1810 ∨ i = 1811 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1812Segment : ObservedSegment Through1812Caps 1810 1812 FivePackedReplay.Through1812.initial FivePackedReplay.Through1812.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1812.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1812.replay Through1812Agreement

private noncomputable def Through1814Caps : ℕ → Limits
  | 1812 => FivePackedReplay.Through1814.caps1812
  | 1813 => FivePackedReplay.Through1814.caps1813
  | _ => ⟨0, 0⟩

private theorem Through1814Agreement (i : ℕ) (lower : 1812 ≤ i) (upper : i < 1814) :
    FivePackedReplay.Through1814.observe i = (Through1814Caps i).check := by
  have whereAt : i = 1812 ∨ i = 1813 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1814Segment : ObservedSegment Through1814Caps 1812 1814 FivePackedReplay.Through1814.initial FivePackedReplay.Through1814.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1814.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1814.replay Through1814Agreement

private noncomputable def Through1816Caps : ℕ → Limits
  | 1814 => FivePackedReplay.Through1816.caps1814
  | 1815 => FivePackedReplay.Through1816.caps1815
  | _ => ⟨0, 0⟩

private theorem Through1816Agreement (i : ℕ) (lower : 1814 ≤ i) (upper : i < 1816) :
    FivePackedReplay.Through1816.observe i = (Through1816Caps i).check := by
  have whereAt : i = 1814 ∨ i = 1815 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1816Segment : ObservedSegment Through1816Caps 1814 1816 FivePackedReplay.Through1816.initial FivePackedReplay.Through1816.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1816.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1816.replay Through1816Agreement

private noncomputable def Through1818Caps : ℕ → Limits
  | 1816 => FivePackedReplay.Through1818.caps1816
  | 1817 => FivePackedReplay.Through1818.caps1817
  | _ => ⟨0, 0⟩

private theorem Through1818Agreement (i : ℕ) (lower : 1816 ≤ i) (upper : i < 1818) :
    FivePackedReplay.Through1818.observe i = (Through1818Caps i).check := by
  have whereAt : i = 1816 ∨ i = 1817 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1818Segment : ObservedSegment Through1818Caps 1816 1818 FivePackedReplay.Through1818.initial FivePackedReplay.Through1818.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1818.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1818.replay Through1818Agreement

private noncomputable def Through1820Caps : ℕ → Limits
  | 1818 => FivePackedReplay.Through1820.caps1818
  | 1819 => FivePackedReplay.Through1820.caps1819
  | _ => ⟨0, 0⟩

private theorem Through1820Agreement (i : ℕ) (lower : 1818 ≤ i) (upper : i < 1820) :
    FivePackedReplay.Through1820.observe i = (Through1820Caps i).check := by
  have whereAt : i = 1818 ∨ i = 1819 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1820Segment : ObservedSegment Through1820Caps 1818 1820 FivePackedReplay.Through1820.initial FivePackedReplay.Through1820.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1820.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1820.replay Through1820Agreement

private noncomputable def Through1822Caps : ℕ → Limits
  | 1820 => FivePackedReplay.Through1822.caps1820
  | 1821 => FivePackedReplay.Through1822.caps1821
  | _ => ⟨0, 0⟩

private theorem Through1822Agreement (i : ℕ) (lower : 1820 ≤ i) (upper : i < 1822) :
    FivePackedReplay.Through1822.observe i = (Through1822Caps i).check := by
  have whereAt : i = 1820 ∨ i = 1821 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1822Segment : ObservedSegment Through1822Caps 1820 1822 FivePackedReplay.Through1822.initial FivePackedReplay.Through1822.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1822.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1822.replay Through1822Agreement

private noncomputable def Through1824Caps : ℕ → Limits
  | 1822 => FivePackedReplay.Through1824.caps1822
  | 1823 => FivePackedReplay.Through1824.caps1823
  | _ => ⟨0, 0⟩

private theorem Through1824Agreement (i : ℕ) (lower : 1822 ≤ i) (upper : i < 1824) :
    FivePackedReplay.Through1824.observe i = (Through1824Caps i).check := by
  have whereAt : i = 1822 ∨ i = 1823 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1824Segment : ObservedSegment Through1824Caps 1822 1824 FivePackedReplay.Through1824.initial FivePackedReplay.Through1824.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1824.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1824.replay Through1824Agreement

private noncomputable def Through1826Caps : ℕ → Limits
  | 1824 => FivePackedReplay.Through1826.caps1824
  | 1825 => FivePackedReplay.Through1826.caps1825
  | _ => ⟨0, 0⟩

private theorem Through1826Agreement (i : ℕ) (lower : 1824 ≤ i) (upper : i < 1826) :
    FivePackedReplay.Through1826.observe i = (Through1826Caps i).check := by
  have whereAt : i = 1824 ∨ i = 1825 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1826Segment : ObservedSegment Through1826Caps 1824 1826 FivePackedReplay.Through1826.initial FivePackedReplay.Through1826.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1826.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1826.replay Through1826Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1802 (splitLimits 1790 (splitLimits 1784 (splitLimits 1780 Through1780Caps (splitLimits 1782 Through1782Caps Through1784Caps)) (splitLimits 1786 Through1786Caps (splitLimits 1788 Through1788Caps Through1790Caps))) (splitLimits 1796 (splitLimits 1792 Through1792Caps (splitLimits 1794 Through1794Caps Through1796Caps)) (splitLimits 1798 Through1798Caps (splitLimits 1800 Through1800Caps Through1802Caps)))) (splitLimits 1814 (splitLimits 1808 (splitLimits 1804 Through1804Caps (splitLimits 1806 Through1806Caps Through1808Caps)) (splitLimits 1810 Through1810Caps (splitLimits 1812 Through1812Caps Through1814Caps))) (splitLimits 1820 (splitLimits 1816 Through1816Caps (splitLimits 1818 Through1818Caps Through1820Caps)) (splitLimits 1822 Through1822Caps (splitLimits 1824 Through1824Caps Through1826Caps)))))

theorem segment : ObservedSegment limits 1778 1826
    FivePackedReplay.Through1780.initial FivePackedReplay.Through1826.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1780Segment (ObservedSegment.join Through1782Segment Through1784Segment)) (ObservedSegment.join Through1786Segment (ObservedSegment.join Through1788Segment Through1790Segment))) (ObservedSegment.join (ObservedSegment.join Through1792Segment (ObservedSegment.join Through1794Segment Through1796Segment)) (ObservedSegment.join Through1798Segment (ObservedSegment.join Through1800Segment Through1802Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1804Segment (ObservedSegment.join Through1806Segment Through1808Segment)) (ObservedSegment.join Through1810Segment (ObservedSegment.join Through1812Segment Through1814Segment))) (ObservedSegment.join (ObservedSegment.join Through1816Segment (ObservedSegment.join Through1818Segment Through1820Segment)) (ObservedSegment.join Through1822Segment (ObservedSegment.join Through1824Segment Through1826Segment)))))

end FiveObservedChunk1826
