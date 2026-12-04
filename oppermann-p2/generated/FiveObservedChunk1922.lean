import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1876
import Through1878
import Through1880
import Through1882
import Through1884
import Through1886
import Through1888
import Through1890
import Through1892
import Through1894
import Through1896
import Through1898
import Through1900
import Through1902
import Through1904
import Through1906
import Through1908
import Through1910
import Through1912
import Through1914
import Through1916
import Through1918
import Through1920
import Through1922
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1922

private noncomputable def Through1876Caps : ℕ → Limits
  | 1874 => FivePackedReplay.Through1876.caps1874
  | 1875 => FivePackedReplay.Through1876.caps1875
  | _ => ⟨0, 0⟩

private theorem Through1876Agreement (i : ℕ) (lower : 1874 ≤ i) (upper : i < 1876) :
    FivePackedReplay.Through1876.observe i = (Through1876Caps i).check := by
  have whereAt : i = 1874 ∨ i = 1875 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1876Segment : ObservedSegment Through1876Caps 1874 1876 FivePackedReplay.Through1876.initial FivePackedReplay.Through1876.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1876.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1876.replay Through1876Agreement

private noncomputable def Through1878Caps : ℕ → Limits
  | 1876 => FivePackedReplay.Through1878.caps1876
  | 1877 => FivePackedReplay.Through1878.caps1877
  | _ => ⟨0, 0⟩

private theorem Through1878Agreement (i : ℕ) (lower : 1876 ≤ i) (upper : i < 1878) :
    FivePackedReplay.Through1878.observe i = (Through1878Caps i).check := by
  have whereAt : i = 1876 ∨ i = 1877 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1878Segment : ObservedSegment Through1878Caps 1876 1878 FivePackedReplay.Through1878.initial FivePackedReplay.Through1878.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1878.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1878.replay Through1878Agreement

private noncomputable def Through1880Caps : ℕ → Limits
  | 1878 => FivePackedReplay.Through1880.caps1878
  | 1879 => FivePackedReplay.Through1880.caps1879
  | _ => ⟨0, 0⟩

private theorem Through1880Agreement (i : ℕ) (lower : 1878 ≤ i) (upper : i < 1880) :
    FivePackedReplay.Through1880.observe i = (Through1880Caps i).check := by
  have whereAt : i = 1878 ∨ i = 1879 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1880Segment : ObservedSegment Through1880Caps 1878 1880 FivePackedReplay.Through1880.initial FivePackedReplay.Through1880.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1880.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1880.replay Through1880Agreement

private noncomputable def Through1882Caps : ℕ → Limits
  | 1880 => FivePackedReplay.Through1882.caps1880
  | 1881 => FivePackedReplay.Through1882.caps1881
  | _ => ⟨0, 0⟩

private theorem Through1882Agreement (i : ℕ) (lower : 1880 ≤ i) (upper : i < 1882) :
    FivePackedReplay.Through1882.observe i = (Through1882Caps i).check := by
  have whereAt : i = 1880 ∨ i = 1881 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1882Segment : ObservedSegment Through1882Caps 1880 1882 FivePackedReplay.Through1882.initial FivePackedReplay.Through1882.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1882.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1882.replay Through1882Agreement

private noncomputable def Through1884Caps : ℕ → Limits
  | 1882 => FivePackedReplay.Through1884.caps1882
  | 1883 => FivePackedReplay.Through1884.caps1883
  | _ => ⟨0, 0⟩

private theorem Through1884Agreement (i : ℕ) (lower : 1882 ≤ i) (upper : i < 1884) :
    FivePackedReplay.Through1884.observe i = (Through1884Caps i).check := by
  have whereAt : i = 1882 ∨ i = 1883 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1884Segment : ObservedSegment Through1884Caps 1882 1884 FivePackedReplay.Through1884.initial FivePackedReplay.Through1884.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1884.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1884.replay Through1884Agreement

private noncomputable def Through1886Caps : ℕ → Limits
  | 1884 => FivePackedReplay.Through1886.caps1884
  | 1885 => FivePackedReplay.Through1886.caps1885
  | _ => ⟨0, 0⟩

private theorem Through1886Agreement (i : ℕ) (lower : 1884 ≤ i) (upper : i < 1886) :
    FivePackedReplay.Through1886.observe i = (Through1886Caps i).check := by
  have whereAt : i = 1884 ∨ i = 1885 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1886Segment : ObservedSegment Through1886Caps 1884 1886 FivePackedReplay.Through1886.initial FivePackedReplay.Through1886.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1886.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1886.replay Through1886Agreement

private noncomputable def Through1888Caps : ℕ → Limits
  | 1886 => FivePackedReplay.Through1888.caps1886
  | 1887 => FivePackedReplay.Through1888.caps1887
  | _ => ⟨0, 0⟩

private theorem Through1888Agreement (i : ℕ) (lower : 1886 ≤ i) (upper : i < 1888) :
    FivePackedReplay.Through1888.observe i = (Through1888Caps i).check := by
  have whereAt : i = 1886 ∨ i = 1887 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1888Segment : ObservedSegment Through1888Caps 1886 1888 FivePackedReplay.Through1888.initial FivePackedReplay.Through1888.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1888.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1888.replay Through1888Agreement

private noncomputable def Through1890Caps : ℕ → Limits
  | 1888 => FivePackedReplay.Through1890.caps1888
  | 1889 => FivePackedReplay.Through1890.caps1889
  | _ => ⟨0, 0⟩

private theorem Through1890Agreement (i : ℕ) (lower : 1888 ≤ i) (upper : i < 1890) :
    FivePackedReplay.Through1890.observe i = (Through1890Caps i).check := by
  have whereAt : i = 1888 ∨ i = 1889 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1890Segment : ObservedSegment Through1890Caps 1888 1890 FivePackedReplay.Through1890.initial FivePackedReplay.Through1890.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1890.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1890.replay Through1890Agreement

private noncomputable def Through1892Caps : ℕ → Limits
  | 1890 => FivePackedReplay.Through1892.caps1890
  | 1891 => FivePackedReplay.Through1892.caps1891
  | _ => ⟨0, 0⟩

private theorem Through1892Agreement (i : ℕ) (lower : 1890 ≤ i) (upper : i < 1892) :
    FivePackedReplay.Through1892.observe i = (Through1892Caps i).check := by
  have whereAt : i = 1890 ∨ i = 1891 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1892Segment : ObservedSegment Through1892Caps 1890 1892 FivePackedReplay.Through1892.initial FivePackedReplay.Through1892.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1892.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1892.replay Through1892Agreement

private noncomputable def Through1894Caps : ℕ → Limits
  | 1892 => FivePackedReplay.Through1894.caps1892
  | 1893 => FivePackedReplay.Through1894.caps1893
  | _ => ⟨0, 0⟩

private theorem Through1894Agreement (i : ℕ) (lower : 1892 ≤ i) (upper : i < 1894) :
    FivePackedReplay.Through1894.observe i = (Through1894Caps i).check := by
  have whereAt : i = 1892 ∨ i = 1893 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1894Segment : ObservedSegment Through1894Caps 1892 1894 FivePackedReplay.Through1894.initial FivePackedReplay.Through1894.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1894.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1894.replay Through1894Agreement

private noncomputable def Through1896Caps : ℕ → Limits
  | 1894 => FivePackedReplay.Through1896.caps1894
  | 1895 => FivePackedReplay.Through1896.caps1895
  | _ => ⟨0, 0⟩

private theorem Through1896Agreement (i : ℕ) (lower : 1894 ≤ i) (upper : i < 1896) :
    FivePackedReplay.Through1896.observe i = (Through1896Caps i).check := by
  have whereAt : i = 1894 ∨ i = 1895 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1896Segment : ObservedSegment Through1896Caps 1894 1896 FivePackedReplay.Through1896.initial FivePackedReplay.Through1896.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1896.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1896.replay Through1896Agreement

private noncomputable def Through1898Caps : ℕ → Limits
  | 1896 => FivePackedReplay.Through1898.caps1896
  | 1897 => FivePackedReplay.Through1898.caps1897
  | _ => ⟨0, 0⟩

private theorem Through1898Agreement (i : ℕ) (lower : 1896 ≤ i) (upper : i < 1898) :
    FivePackedReplay.Through1898.observe i = (Through1898Caps i).check := by
  have whereAt : i = 1896 ∨ i = 1897 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1898Segment : ObservedSegment Through1898Caps 1896 1898 FivePackedReplay.Through1898.initial FivePackedReplay.Through1898.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1898.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1898.replay Through1898Agreement

private noncomputable def Through1900Caps : ℕ → Limits
  | 1898 => FivePackedReplay.Through1900.caps1898
  | 1899 => FivePackedReplay.Through1900.caps1899
  | _ => ⟨0, 0⟩

private theorem Through1900Agreement (i : ℕ) (lower : 1898 ≤ i) (upper : i < 1900) :
    FivePackedReplay.Through1900.observe i = (Through1900Caps i).check := by
  have whereAt : i = 1898 ∨ i = 1899 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1900Segment : ObservedSegment Through1900Caps 1898 1900 FivePackedReplay.Through1900.initial FivePackedReplay.Through1900.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1900.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1900.replay Through1900Agreement

private noncomputable def Through1902Caps : ℕ → Limits
  | 1900 => FivePackedReplay.Through1902.caps1900
  | 1901 => FivePackedReplay.Through1902.caps1901
  | _ => ⟨0, 0⟩

private theorem Through1902Agreement (i : ℕ) (lower : 1900 ≤ i) (upper : i < 1902) :
    FivePackedReplay.Through1902.observe i = (Through1902Caps i).check := by
  have whereAt : i = 1900 ∨ i = 1901 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1902Segment : ObservedSegment Through1902Caps 1900 1902 FivePackedReplay.Through1902.initial FivePackedReplay.Through1902.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1902.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1902.replay Through1902Agreement

private noncomputable def Through1904Caps : ℕ → Limits
  | 1902 => FivePackedReplay.Through1904.caps1902
  | 1903 => FivePackedReplay.Through1904.caps1903
  | _ => ⟨0, 0⟩

private theorem Through1904Agreement (i : ℕ) (lower : 1902 ≤ i) (upper : i < 1904) :
    FivePackedReplay.Through1904.observe i = (Through1904Caps i).check := by
  have whereAt : i = 1902 ∨ i = 1903 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1904Segment : ObservedSegment Through1904Caps 1902 1904 FivePackedReplay.Through1904.initial FivePackedReplay.Through1904.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1904.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1904.replay Through1904Agreement

private noncomputable def Through1906Caps : ℕ → Limits
  | 1904 => FivePackedReplay.Through1906.caps1904
  | 1905 => FivePackedReplay.Through1906.caps1905
  | _ => ⟨0, 0⟩

private theorem Through1906Agreement (i : ℕ) (lower : 1904 ≤ i) (upper : i < 1906) :
    FivePackedReplay.Through1906.observe i = (Through1906Caps i).check := by
  have whereAt : i = 1904 ∨ i = 1905 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1906Segment : ObservedSegment Through1906Caps 1904 1906 FivePackedReplay.Through1906.initial FivePackedReplay.Through1906.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1906.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1906.replay Through1906Agreement

private noncomputable def Through1908Caps : ℕ → Limits
  | 1906 => FivePackedReplay.Through1908.caps1906
  | 1907 => FivePackedReplay.Through1908.caps1907
  | _ => ⟨0, 0⟩

private theorem Through1908Agreement (i : ℕ) (lower : 1906 ≤ i) (upper : i < 1908) :
    FivePackedReplay.Through1908.observe i = (Through1908Caps i).check := by
  have whereAt : i = 1906 ∨ i = 1907 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1908Segment : ObservedSegment Through1908Caps 1906 1908 FivePackedReplay.Through1908.initial FivePackedReplay.Through1908.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1908.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1908.replay Through1908Agreement

private noncomputable def Through1910Caps : ℕ → Limits
  | 1908 => FivePackedReplay.Through1910.caps1908
  | 1909 => FivePackedReplay.Through1910.caps1909
  | _ => ⟨0, 0⟩

private theorem Through1910Agreement (i : ℕ) (lower : 1908 ≤ i) (upper : i < 1910) :
    FivePackedReplay.Through1910.observe i = (Through1910Caps i).check := by
  have whereAt : i = 1908 ∨ i = 1909 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1910Segment : ObservedSegment Through1910Caps 1908 1910 FivePackedReplay.Through1910.initial FivePackedReplay.Through1910.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1910.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1910.replay Through1910Agreement

private noncomputable def Through1912Caps : ℕ → Limits
  | 1910 => FivePackedReplay.Through1912.caps1910
  | 1911 => FivePackedReplay.Through1912.caps1911
  | _ => ⟨0, 0⟩

private theorem Through1912Agreement (i : ℕ) (lower : 1910 ≤ i) (upper : i < 1912) :
    FivePackedReplay.Through1912.observe i = (Through1912Caps i).check := by
  have whereAt : i = 1910 ∨ i = 1911 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1912Segment : ObservedSegment Through1912Caps 1910 1912 FivePackedReplay.Through1912.initial FivePackedReplay.Through1912.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1912.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1912.replay Through1912Agreement

private noncomputable def Through1914Caps : ℕ → Limits
  | 1912 => FivePackedReplay.Through1914.caps1912
  | 1913 => FivePackedReplay.Through1914.caps1913
  | _ => ⟨0, 0⟩

private theorem Through1914Agreement (i : ℕ) (lower : 1912 ≤ i) (upper : i < 1914) :
    FivePackedReplay.Through1914.observe i = (Through1914Caps i).check := by
  have whereAt : i = 1912 ∨ i = 1913 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1914Segment : ObservedSegment Through1914Caps 1912 1914 FivePackedReplay.Through1914.initial FivePackedReplay.Through1914.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1914.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1914.replay Through1914Agreement

private noncomputable def Through1916Caps : ℕ → Limits
  | 1914 => FivePackedReplay.Through1916.caps1914
  | 1915 => FivePackedReplay.Through1916.caps1915
  | _ => ⟨0, 0⟩

private theorem Through1916Agreement (i : ℕ) (lower : 1914 ≤ i) (upper : i < 1916) :
    FivePackedReplay.Through1916.observe i = (Through1916Caps i).check := by
  have whereAt : i = 1914 ∨ i = 1915 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1916Segment : ObservedSegment Through1916Caps 1914 1916 FivePackedReplay.Through1916.initial FivePackedReplay.Through1916.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1916.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1916.replay Through1916Agreement

private noncomputable def Through1918Caps : ℕ → Limits
  | 1916 => FivePackedReplay.Through1918.caps1916
  | 1917 => FivePackedReplay.Through1918.caps1917
  | _ => ⟨0, 0⟩

private theorem Through1918Agreement (i : ℕ) (lower : 1916 ≤ i) (upper : i < 1918) :
    FivePackedReplay.Through1918.observe i = (Through1918Caps i).check := by
  have whereAt : i = 1916 ∨ i = 1917 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1918Segment : ObservedSegment Through1918Caps 1916 1918 FivePackedReplay.Through1918.initial FivePackedReplay.Through1918.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1918.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1918.replay Through1918Agreement

private noncomputable def Through1920Caps : ℕ → Limits
  | 1918 => FivePackedReplay.Through1920.caps1918
  | 1919 => FivePackedReplay.Through1920.caps1919
  | _ => ⟨0, 0⟩

private theorem Through1920Agreement (i : ℕ) (lower : 1918 ≤ i) (upper : i < 1920) :
    FivePackedReplay.Through1920.observe i = (Through1920Caps i).check := by
  have whereAt : i = 1918 ∨ i = 1919 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1920Segment : ObservedSegment Through1920Caps 1918 1920 FivePackedReplay.Through1920.initial FivePackedReplay.Through1920.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1920.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1920.replay Through1920Agreement

private noncomputable def Through1922Caps : ℕ → Limits
  | 1920 => FivePackedReplay.Through1922.caps1920
  | 1921 => FivePackedReplay.Through1922.caps1921
  | _ => ⟨0, 0⟩

private theorem Through1922Agreement (i : ℕ) (lower : 1920 ≤ i) (upper : i < 1922) :
    FivePackedReplay.Through1922.observe i = (Through1922Caps i).check := by
  have whereAt : i = 1920 ∨ i = 1921 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1922Segment : ObservedSegment Through1922Caps 1920 1922 FivePackedReplay.Through1922.initial FivePackedReplay.Through1922.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1922.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1922.replay Through1922Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1898 (splitLimits 1886 (splitLimits 1880 (splitLimits 1876 Through1876Caps (splitLimits 1878 Through1878Caps Through1880Caps)) (splitLimits 1882 Through1882Caps (splitLimits 1884 Through1884Caps Through1886Caps))) (splitLimits 1892 (splitLimits 1888 Through1888Caps (splitLimits 1890 Through1890Caps Through1892Caps)) (splitLimits 1894 Through1894Caps (splitLimits 1896 Through1896Caps Through1898Caps)))) (splitLimits 1910 (splitLimits 1904 (splitLimits 1900 Through1900Caps (splitLimits 1902 Through1902Caps Through1904Caps)) (splitLimits 1906 Through1906Caps (splitLimits 1908 Through1908Caps Through1910Caps))) (splitLimits 1916 (splitLimits 1912 Through1912Caps (splitLimits 1914 Through1914Caps Through1916Caps)) (splitLimits 1918 Through1918Caps (splitLimits 1920 Through1920Caps Through1922Caps)))))

theorem segment : ObservedSegment limits 1874 1922
    FivePackedReplay.Through1876.initial FivePackedReplay.Through1922.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1876Segment (ObservedSegment.join Through1878Segment Through1880Segment)) (ObservedSegment.join Through1882Segment (ObservedSegment.join Through1884Segment Through1886Segment))) (ObservedSegment.join (ObservedSegment.join Through1888Segment (ObservedSegment.join Through1890Segment Through1892Segment)) (ObservedSegment.join Through1894Segment (ObservedSegment.join Through1896Segment Through1898Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1900Segment (ObservedSegment.join Through1902Segment Through1904Segment)) (ObservedSegment.join Through1906Segment (ObservedSegment.join Through1908Segment Through1910Segment))) (ObservedSegment.join (ObservedSegment.join Through1912Segment (ObservedSegment.join Through1914Segment Through1916Segment)) (ObservedSegment.join Through1918Segment (ObservedSegment.join Through1920Segment Through1922Segment)))))

end FiveObservedChunk1922
