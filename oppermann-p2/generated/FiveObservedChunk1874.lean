import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1828
import Through1830
import Through1832
import Through1834
import Through1836
import Through1838
import Through1840
import Through1842
import Through1844
import Through1846
import Through1848
import Through1850
import Through1852
import Through1854
import Through1856
import Through1858
import Through1860
import Through1862
import Through1864
import Through1866
import Through1868
import Through1870
import Through1872
import Through1874
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1874

private noncomputable def Through1828Caps : ℕ → Limits
  | 1826 => FivePackedReplay.Through1828.caps1826
  | 1827 => FivePackedReplay.Through1828.caps1827
  | _ => ⟨0, 0⟩

private theorem Through1828Agreement (i : ℕ) (lower : 1826 ≤ i) (upper : i < 1828) :
    FivePackedReplay.Through1828.observe i = (Through1828Caps i).check := by
  have whereAt : i = 1826 ∨ i = 1827 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1828Segment : ObservedSegment Through1828Caps 1826 1828 FivePackedReplay.Through1828.initial FivePackedReplay.Through1828.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1828.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1828.replay Through1828Agreement

private noncomputable def Through1830Caps : ℕ → Limits
  | 1828 => FivePackedReplay.Through1830.caps1828
  | 1829 => FivePackedReplay.Through1830.caps1829
  | _ => ⟨0, 0⟩

private theorem Through1830Agreement (i : ℕ) (lower : 1828 ≤ i) (upper : i < 1830) :
    FivePackedReplay.Through1830.observe i = (Through1830Caps i).check := by
  have whereAt : i = 1828 ∨ i = 1829 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1830Segment : ObservedSegment Through1830Caps 1828 1830 FivePackedReplay.Through1830.initial FivePackedReplay.Through1830.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1830.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1830.replay Through1830Agreement

private noncomputable def Through1832Caps : ℕ → Limits
  | 1830 => FivePackedReplay.Through1832.caps1830
  | 1831 => FivePackedReplay.Through1832.caps1831
  | _ => ⟨0, 0⟩

private theorem Through1832Agreement (i : ℕ) (lower : 1830 ≤ i) (upper : i < 1832) :
    FivePackedReplay.Through1832.observe i = (Through1832Caps i).check := by
  have whereAt : i = 1830 ∨ i = 1831 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1832Segment : ObservedSegment Through1832Caps 1830 1832 FivePackedReplay.Through1832.initial FivePackedReplay.Through1832.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1832.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1832.replay Through1832Agreement

private noncomputable def Through1834Caps : ℕ → Limits
  | 1832 => FivePackedReplay.Through1834.caps1832
  | 1833 => FivePackedReplay.Through1834.caps1833
  | _ => ⟨0, 0⟩

private theorem Through1834Agreement (i : ℕ) (lower : 1832 ≤ i) (upper : i < 1834) :
    FivePackedReplay.Through1834.observe i = (Through1834Caps i).check := by
  have whereAt : i = 1832 ∨ i = 1833 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1834Segment : ObservedSegment Through1834Caps 1832 1834 FivePackedReplay.Through1834.initial FivePackedReplay.Through1834.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1834.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1834.replay Through1834Agreement

private noncomputable def Through1836Caps : ℕ → Limits
  | 1834 => FivePackedReplay.Through1836.caps1834
  | 1835 => FivePackedReplay.Through1836.caps1835
  | _ => ⟨0, 0⟩

private theorem Through1836Agreement (i : ℕ) (lower : 1834 ≤ i) (upper : i < 1836) :
    FivePackedReplay.Through1836.observe i = (Through1836Caps i).check := by
  have whereAt : i = 1834 ∨ i = 1835 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1836Segment : ObservedSegment Through1836Caps 1834 1836 FivePackedReplay.Through1836.initial FivePackedReplay.Through1836.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1836.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1836.replay Through1836Agreement

private noncomputable def Through1838Caps : ℕ → Limits
  | 1836 => FivePackedReplay.Through1838.caps1836
  | 1837 => FivePackedReplay.Through1838.caps1837
  | _ => ⟨0, 0⟩

private theorem Through1838Agreement (i : ℕ) (lower : 1836 ≤ i) (upper : i < 1838) :
    FivePackedReplay.Through1838.observe i = (Through1838Caps i).check := by
  have whereAt : i = 1836 ∨ i = 1837 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1838Segment : ObservedSegment Through1838Caps 1836 1838 FivePackedReplay.Through1838.initial FivePackedReplay.Through1838.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1838.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1838.replay Through1838Agreement

private noncomputable def Through1840Caps : ℕ → Limits
  | 1838 => FivePackedReplay.Through1840.caps1838
  | 1839 => FivePackedReplay.Through1840.caps1839
  | _ => ⟨0, 0⟩

private theorem Through1840Agreement (i : ℕ) (lower : 1838 ≤ i) (upper : i < 1840) :
    FivePackedReplay.Through1840.observe i = (Through1840Caps i).check := by
  have whereAt : i = 1838 ∨ i = 1839 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1840Segment : ObservedSegment Through1840Caps 1838 1840 FivePackedReplay.Through1840.initial FivePackedReplay.Through1840.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1840.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1840.replay Through1840Agreement

private noncomputable def Through1842Caps : ℕ → Limits
  | 1840 => FivePackedReplay.Through1842.caps1840
  | 1841 => FivePackedReplay.Through1842.caps1841
  | _ => ⟨0, 0⟩

private theorem Through1842Agreement (i : ℕ) (lower : 1840 ≤ i) (upper : i < 1842) :
    FivePackedReplay.Through1842.observe i = (Through1842Caps i).check := by
  have whereAt : i = 1840 ∨ i = 1841 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1842Segment : ObservedSegment Through1842Caps 1840 1842 FivePackedReplay.Through1842.initial FivePackedReplay.Through1842.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1842.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1842.replay Through1842Agreement

private noncomputable def Through1844Caps : ℕ → Limits
  | 1842 => FivePackedReplay.Through1844.caps1842
  | 1843 => FivePackedReplay.Through1844.caps1843
  | _ => ⟨0, 0⟩

private theorem Through1844Agreement (i : ℕ) (lower : 1842 ≤ i) (upper : i < 1844) :
    FivePackedReplay.Through1844.observe i = (Through1844Caps i).check := by
  have whereAt : i = 1842 ∨ i = 1843 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1844Segment : ObservedSegment Through1844Caps 1842 1844 FivePackedReplay.Through1844.initial FivePackedReplay.Through1844.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1844.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1844.replay Through1844Agreement

private noncomputable def Through1846Caps : ℕ → Limits
  | 1844 => FivePackedReplay.Through1846.caps1844
  | 1845 => FivePackedReplay.Through1846.caps1845
  | _ => ⟨0, 0⟩

private theorem Through1846Agreement (i : ℕ) (lower : 1844 ≤ i) (upper : i < 1846) :
    FivePackedReplay.Through1846.observe i = (Through1846Caps i).check := by
  have whereAt : i = 1844 ∨ i = 1845 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1846Segment : ObservedSegment Through1846Caps 1844 1846 FivePackedReplay.Through1846.initial FivePackedReplay.Through1846.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1846.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1846.replay Through1846Agreement

private noncomputable def Through1848Caps : ℕ → Limits
  | 1846 => FivePackedReplay.Through1848.caps1846
  | 1847 => FivePackedReplay.Through1848.caps1847
  | _ => ⟨0, 0⟩

private theorem Through1848Agreement (i : ℕ) (lower : 1846 ≤ i) (upper : i < 1848) :
    FivePackedReplay.Through1848.observe i = (Through1848Caps i).check := by
  have whereAt : i = 1846 ∨ i = 1847 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1848Segment : ObservedSegment Through1848Caps 1846 1848 FivePackedReplay.Through1848.initial FivePackedReplay.Through1848.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1848.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1848.replay Through1848Agreement

private noncomputable def Through1850Caps : ℕ → Limits
  | 1848 => FivePackedReplay.Through1850.caps1848
  | 1849 => FivePackedReplay.Through1850.caps1849
  | _ => ⟨0, 0⟩

private theorem Through1850Agreement (i : ℕ) (lower : 1848 ≤ i) (upper : i < 1850) :
    FivePackedReplay.Through1850.observe i = (Through1850Caps i).check := by
  have whereAt : i = 1848 ∨ i = 1849 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1850Segment : ObservedSegment Through1850Caps 1848 1850 FivePackedReplay.Through1850.initial FivePackedReplay.Through1850.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1850.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1850.replay Through1850Agreement

private noncomputable def Through1852Caps : ℕ → Limits
  | 1850 => FivePackedReplay.Through1852.caps1850
  | 1851 => FivePackedReplay.Through1852.caps1851
  | _ => ⟨0, 0⟩

private theorem Through1852Agreement (i : ℕ) (lower : 1850 ≤ i) (upper : i < 1852) :
    FivePackedReplay.Through1852.observe i = (Through1852Caps i).check := by
  have whereAt : i = 1850 ∨ i = 1851 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1852Segment : ObservedSegment Through1852Caps 1850 1852 FivePackedReplay.Through1852.initial FivePackedReplay.Through1852.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1852.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1852.replay Through1852Agreement

private noncomputable def Through1854Caps : ℕ → Limits
  | 1852 => FivePackedReplay.Through1854.caps1852
  | 1853 => FivePackedReplay.Through1854.caps1853
  | _ => ⟨0, 0⟩

private theorem Through1854Agreement (i : ℕ) (lower : 1852 ≤ i) (upper : i < 1854) :
    FivePackedReplay.Through1854.observe i = (Through1854Caps i).check := by
  have whereAt : i = 1852 ∨ i = 1853 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1854Segment : ObservedSegment Through1854Caps 1852 1854 FivePackedReplay.Through1854.initial FivePackedReplay.Through1854.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1854.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1854.replay Through1854Agreement

private noncomputable def Through1856Caps : ℕ → Limits
  | 1854 => FivePackedReplay.Through1856.caps1854
  | 1855 => FivePackedReplay.Through1856.caps1855
  | _ => ⟨0, 0⟩

private theorem Through1856Agreement (i : ℕ) (lower : 1854 ≤ i) (upper : i < 1856) :
    FivePackedReplay.Through1856.observe i = (Through1856Caps i).check := by
  have whereAt : i = 1854 ∨ i = 1855 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1856Segment : ObservedSegment Through1856Caps 1854 1856 FivePackedReplay.Through1856.initial FivePackedReplay.Through1856.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1856.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1856.replay Through1856Agreement

private noncomputable def Through1858Caps : ℕ → Limits
  | 1856 => FivePackedReplay.Through1858.caps1856
  | 1857 => FivePackedReplay.Through1858.caps1857
  | _ => ⟨0, 0⟩

private theorem Through1858Agreement (i : ℕ) (lower : 1856 ≤ i) (upper : i < 1858) :
    FivePackedReplay.Through1858.observe i = (Through1858Caps i).check := by
  have whereAt : i = 1856 ∨ i = 1857 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1858Segment : ObservedSegment Through1858Caps 1856 1858 FivePackedReplay.Through1858.initial FivePackedReplay.Through1858.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1858.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1858.replay Through1858Agreement

private noncomputable def Through1860Caps : ℕ → Limits
  | 1858 => FivePackedReplay.Through1860.caps1858
  | 1859 => FivePackedReplay.Through1860.caps1859
  | _ => ⟨0, 0⟩

private theorem Through1860Agreement (i : ℕ) (lower : 1858 ≤ i) (upper : i < 1860) :
    FivePackedReplay.Through1860.observe i = (Through1860Caps i).check := by
  have whereAt : i = 1858 ∨ i = 1859 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1860Segment : ObservedSegment Through1860Caps 1858 1860 FivePackedReplay.Through1860.initial FivePackedReplay.Through1860.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1860.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1860.replay Through1860Agreement

private noncomputable def Through1862Caps : ℕ → Limits
  | 1860 => FivePackedReplay.Through1862.caps1860
  | 1861 => FivePackedReplay.Through1862.caps1861
  | _ => ⟨0, 0⟩

private theorem Through1862Agreement (i : ℕ) (lower : 1860 ≤ i) (upper : i < 1862) :
    FivePackedReplay.Through1862.observe i = (Through1862Caps i).check := by
  have whereAt : i = 1860 ∨ i = 1861 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1862Segment : ObservedSegment Through1862Caps 1860 1862 FivePackedReplay.Through1862.initial FivePackedReplay.Through1862.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1862.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1862.replay Through1862Agreement

private noncomputable def Through1864Caps : ℕ → Limits
  | 1862 => FivePackedReplay.Through1864.caps1862
  | 1863 => FivePackedReplay.Through1864.caps1863
  | _ => ⟨0, 0⟩

private theorem Through1864Agreement (i : ℕ) (lower : 1862 ≤ i) (upper : i < 1864) :
    FivePackedReplay.Through1864.observe i = (Through1864Caps i).check := by
  have whereAt : i = 1862 ∨ i = 1863 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1864Segment : ObservedSegment Through1864Caps 1862 1864 FivePackedReplay.Through1864.initial FivePackedReplay.Through1864.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1864.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1864.replay Through1864Agreement

private noncomputable def Through1866Caps : ℕ → Limits
  | 1864 => FivePackedReplay.Through1866.caps1864
  | 1865 => FivePackedReplay.Through1866.caps1865
  | _ => ⟨0, 0⟩

private theorem Through1866Agreement (i : ℕ) (lower : 1864 ≤ i) (upper : i < 1866) :
    FivePackedReplay.Through1866.observe i = (Through1866Caps i).check := by
  have whereAt : i = 1864 ∨ i = 1865 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1866Segment : ObservedSegment Through1866Caps 1864 1866 FivePackedReplay.Through1866.initial FivePackedReplay.Through1866.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1866.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1866.replay Through1866Agreement

private noncomputable def Through1868Caps : ℕ → Limits
  | 1866 => FivePackedReplay.Through1868.caps1866
  | 1867 => FivePackedReplay.Through1868.caps1867
  | _ => ⟨0, 0⟩

private theorem Through1868Agreement (i : ℕ) (lower : 1866 ≤ i) (upper : i < 1868) :
    FivePackedReplay.Through1868.observe i = (Through1868Caps i).check := by
  have whereAt : i = 1866 ∨ i = 1867 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1868Segment : ObservedSegment Through1868Caps 1866 1868 FivePackedReplay.Through1868.initial FivePackedReplay.Through1868.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1868.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1868.replay Through1868Agreement

private noncomputable def Through1870Caps : ℕ → Limits
  | 1868 => FivePackedReplay.Through1870.caps1868
  | 1869 => FivePackedReplay.Through1870.caps1869
  | _ => ⟨0, 0⟩

private theorem Through1870Agreement (i : ℕ) (lower : 1868 ≤ i) (upper : i < 1870) :
    FivePackedReplay.Through1870.observe i = (Through1870Caps i).check := by
  have whereAt : i = 1868 ∨ i = 1869 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1870Segment : ObservedSegment Through1870Caps 1868 1870 FivePackedReplay.Through1870.initial FivePackedReplay.Through1870.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1870.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1870.replay Through1870Agreement

private noncomputable def Through1872Caps : ℕ → Limits
  | 1870 => FivePackedReplay.Through1872.caps1870
  | 1871 => FivePackedReplay.Through1872.caps1871
  | _ => ⟨0, 0⟩

private theorem Through1872Agreement (i : ℕ) (lower : 1870 ≤ i) (upper : i < 1872) :
    FivePackedReplay.Through1872.observe i = (Through1872Caps i).check := by
  have whereAt : i = 1870 ∨ i = 1871 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1872Segment : ObservedSegment Through1872Caps 1870 1872 FivePackedReplay.Through1872.initial FivePackedReplay.Through1872.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1872.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1872.replay Through1872Agreement

private noncomputable def Through1874Caps : ℕ → Limits
  | 1872 => FivePackedReplay.Through1874.caps1872
  | 1873 => FivePackedReplay.Through1874.caps1873
  | _ => ⟨0, 0⟩

private theorem Through1874Agreement (i : ℕ) (lower : 1872 ≤ i) (upper : i < 1874) :
    FivePackedReplay.Through1874.observe i = (Through1874Caps i).check := by
  have whereAt : i = 1872 ∨ i = 1873 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1874Segment : ObservedSegment Through1874Caps 1872 1874 FivePackedReplay.Through1874.initial FivePackedReplay.Through1874.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1874.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1874.replay Through1874Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1850 (splitLimits 1838 (splitLimits 1832 (splitLimits 1828 Through1828Caps (splitLimits 1830 Through1830Caps Through1832Caps)) (splitLimits 1834 Through1834Caps (splitLimits 1836 Through1836Caps Through1838Caps))) (splitLimits 1844 (splitLimits 1840 Through1840Caps (splitLimits 1842 Through1842Caps Through1844Caps)) (splitLimits 1846 Through1846Caps (splitLimits 1848 Through1848Caps Through1850Caps)))) (splitLimits 1862 (splitLimits 1856 (splitLimits 1852 Through1852Caps (splitLimits 1854 Through1854Caps Through1856Caps)) (splitLimits 1858 Through1858Caps (splitLimits 1860 Through1860Caps Through1862Caps))) (splitLimits 1868 (splitLimits 1864 Through1864Caps (splitLimits 1866 Through1866Caps Through1868Caps)) (splitLimits 1870 Through1870Caps (splitLimits 1872 Through1872Caps Through1874Caps)))))

theorem segment : ObservedSegment limits 1826 1874
    FivePackedReplay.Through1828.initial FivePackedReplay.Through1874.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1828Segment (ObservedSegment.join Through1830Segment Through1832Segment)) (ObservedSegment.join Through1834Segment (ObservedSegment.join Through1836Segment Through1838Segment))) (ObservedSegment.join (ObservedSegment.join Through1840Segment (ObservedSegment.join Through1842Segment Through1844Segment)) (ObservedSegment.join Through1846Segment (ObservedSegment.join Through1848Segment Through1850Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1852Segment (ObservedSegment.join Through1854Segment Through1856Segment)) (ObservedSegment.join Through1858Segment (ObservedSegment.join Through1860Segment Through1862Segment))) (ObservedSegment.join (ObservedSegment.join Through1864Segment (ObservedSegment.join Through1866Segment Through1868Segment)) (ObservedSegment.join Through1870Segment (ObservedSegment.join Through1872Segment Through1874Segment)))))

end FiveObservedChunk1874
