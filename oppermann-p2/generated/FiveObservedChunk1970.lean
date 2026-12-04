import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1924
import Through1926
import Through1928
import Through1930
import Through1932
import Through1934
import Through1936
import Through1938
import Through1940
import Through1942
import Through1944
import Through1946
import Through1948
import Through1950
import Through1952
import Through1954
import Through1956
import Through1958
import Through1960
import Through1962
import Through1964
import Through1966
import Through1968
import Through1970
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1970

private noncomputable def Through1924Caps : ℕ → Limits
  | 1922 => FivePackedReplay.Through1924.caps1922
  | 1923 => FivePackedReplay.Through1924.caps1923
  | _ => ⟨0, 0⟩

private theorem Through1924Agreement (i : ℕ) (lower : 1922 ≤ i) (upper : i < 1924) :
    FivePackedReplay.Through1924.observe i = (Through1924Caps i).check := by
  have whereAt : i = 1922 ∨ i = 1923 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1924Segment : ObservedSegment Through1924Caps 1922 1924 FivePackedReplay.Through1924.initial FivePackedReplay.Through1924.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1924.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1924.replay Through1924Agreement

private noncomputable def Through1926Caps : ℕ → Limits
  | 1924 => FivePackedReplay.Through1926.caps1924
  | 1925 => FivePackedReplay.Through1926.caps1925
  | _ => ⟨0, 0⟩

private theorem Through1926Agreement (i : ℕ) (lower : 1924 ≤ i) (upper : i < 1926) :
    FivePackedReplay.Through1926.observe i = (Through1926Caps i).check := by
  have whereAt : i = 1924 ∨ i = 1925 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1926Segment : ObservedSegment Through1926Caps 1924 1926 FivePackedReplay.Through1926.initial FivePackedReplay.Through1926.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1926.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1926.replay Through1926Agreement

private noncomputable def Through1928Caps : ℕ → Limits
  | 1926 => FivePackedReplay.Through1928.caps1926
  | 1927 => FivePackedReplay.Through1928.caps1927
  | _ => ⟨0, 0⟩

private theorem Through1928Agreement (i : ℕ) (lower : 1926 ≤ i) (upper : i < 1928) :
    FivePackedReplay.Through1928.observe i = (Through1928Caps i).check := by
  have whereAt : i = 1926 ∨ i = 1927 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1928Segment : ObservedSegment Through1928Caps 1926 1928 FivePackedReplay.Through1928.initial FivePackedReplay.Through1928.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1928.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1928.replay Through1928Agreement

private noncomputable def Through1930Caps : ℕ → Limits
  | 1928 => FivePackedReplay.Through1930.caps1928
  | 1929 => FivePackedReplay.Through1930.caps1929
  | _ => ⟨0, 0⟩

private theorem Through1930Agreement (i : ℕ) (lower : 1928 ≤ i) (upper : i < 1930) :
    FivePackedReplay.Through1930.observe i = (Through1930Caps i).check := by
  have whereAt : i = 1928 ∨ i = 1929 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1930Segment : ObservedSegment Through1930Caps 1928 1930 FivePackedReplay.Through1930.initial FivePackedReplay.Through1930.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1930.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1930.replay Through1930Agreement

private noncomputable def Through1932Caps : ℕ → Limits
  | 1930 => FivePackedReplay.Through1932.caps1930
  | 1931 => FivePackedReplay.Through1932.caps1931
  | _ => ⟨0, 0⟩

private theorem Through1932Agreement (i : ℕ) (lower : 1930 ≤ i) (upper : i < 1932) :
    FivePackedReplay.Through1932.observe i = (Through1932Caps i).check := by
  have whereAt : i = 1930 ∨ i = 1931 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1932Segment : ObservedSegment Through1932Caps 1930 1932 FivePackedReplay.Through1932.initial FivePackedReplay.Through1932.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1932.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1932.replay Through1932Agreement

private noncomputable def Through1934Caps : ℕ → Limits
  | 1932 => FivePackedReplay.Through1934.caps1932
  | 1933 => FivePackedReplay.Through1934.caps1933
  | _ => ⟨0, 0⟩

private theorem Through1934Agreement (i : ℕ) (lower : 1932 ≤ i) (upper : i < 1934) :
    FivePackedReplay.Through1934.observe i = (Through1934Caps i).check := by
  have whereAt : i = 1932 ∨ i = 1933 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1934Segment : ObservedSegment Through1934Caps 1932 1934 FivePackedReplay.Through1934.initial FivePackedReplay.Through1934.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1934.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1934.replay Through1934Agreement

private noncomputable def Through1936Caps : ℕ → Limits
  | 1934 => FivePackedReplay.Through1936.caps1934
  | 1935 => FivePackedReplay.Through1936.caps1935
  | _ => ⟨0, 0⟩

private theorem Through1936Agreement (i : ℕ) (lower : 1934 ≤ i) (upper : i < 1936) :
    FivePackedReplay.Through1936.observe i = (Through1936Caps i).check := by
  have whereAt : i = 1934 ∨ i = 1935 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1936Segment : ObservedSegment Through1936Caps 1934 1936 FivePackedReplay.Through1936.initial FivePackedReplay.Through1936.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1936.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1936.replay Through1936Agreement

private noncomputable def Through1938Caps : ℕ → Limits
  | 1936 => FivePackedReplay.Through1938.caps1936
  | 1937 => FivePackedReplay.Through1938.caps1937
  | _ => ⟨0, 0⟩

private theorem Through1938Agreement (i : ℕ) (lower : 1936 ≤ i) (upper : i < 1938) :
    FivePackedReplay.Through1938.observe i = (Through1938Caps i).check := by
  have whereAt : i = 1936 ∨ i = 1937 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1938Segment : ObservedSegment Through1938Caps 1936 1938 FivePackedReplay.Through1938.initial FivePackedReplay.Through1938.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1938.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1938.replay Through1938Agreement

private noncomputable def Through1940Caps : ℕ → Limits
  | 1938 => FivePackedReplay.Through1940.caps1938
  | 1939 => FivePackedReplay.Through1940.caps1939
  | _ => ⟨0, 0⟩

private theorem Through1940Agreement (i : ℕ) (lower : 1938 ≤ i) (upper : i < 1940) :
    FivePackedReplay.Through1940.observe i = (Through1940Caps i).check := by
  have whereAt : i = 1938 ∨ i = 1939 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1940Segment : ObservedSegment Through1940Caps 1938 1940 FivePackedReplay.Through1940.initial FivePackedReplay.Through1940.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1940.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1940.replay Through1940Agreement

private noncomputable def Through1942Caps : ℕ → Limits
  | 1940 => FivePackedReplay.Through1942.caps1940
  | 1941 => FivePackedReplay.Through1942.caps1941
  | _ => ⟨0, 0⟩

private theorem Through1942Agreement (i : ℕ) (lower : 1940 ≤ i) (upper : i < 1942) :
    FivePackedReplay.Through1942.observe i = (Through1942Caps i).check := by
  have whereAt : i = 1940 ∨ i = 1941 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1942Segment : ObservedSegment Through1942Caps 1940 1942 FivePackedReplay.Through1942.initial FivePackedReplay.Through1942.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1942.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1942.replay Through1942Agreement

private noncomputable def Through1944Caps : ℕ → Limits
  | 1942 => FivePackedReplay.Through1944.caps1942
  | 1943 => FivePackedReplay.Through1944.caps1943
  | _ => ⟨0, 0⟩

private theorem Through1944Agreement (i : ℕ) (lower : 1942 ≤ i) (upper : i < 1944) :
    FivePackedReplay.Through1944.observe i = (Through1944Caps i).check := by
  have whereAt : i = 1942 ∨ i = 1943 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1944Segment : ObservedSegment Through1944Caps 1942 1944 FivePackedReplay.Through1944.initial FivePackedReplay.Through1944.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1944.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1944.replay Through1944Agreement

private noncomputable def Through1946Caps : ℕ → Limits
  | 1944 => FivePackedReplay.Through1946.caps1944
  | 1945 => FivePackedReplay.Through1946.caps1945
  | _ => ⟨0, 0⟩

private theorem Through1946Agreement (i : ℕ) (lower : 1944 ≤ i) (upper : i < 1946) :
    FivePackedReplay.Through1946.observe i = (Through1946Caps i).check := by
  have whereAt : i = 1944 ∨ i = 1945 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1946Segment : ObservedSegment Through1946Caps 1944 1946 FivePackedReplay.Through1946.initial FivePackedReplay.Through1946.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1946.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1946.replay Through1946Agreement

private noncomputable def Through1948Caps : ℕ → Limits
  | 1946 => FivePackedReplay.Through1948.caps1946
  | 1947 => FivePackedReplay.Through1948.caps1947
  | _ => ⟨0, 0⟩

private theorem Through1948Agreement (i : ℕ) (lower : 1946 ≤ i) (upper : i < 1948) :
    FivePackedReplay.Through1948.observe i = (Through1948Caps i).check := by
  have whereAt : i = 1946 ∨ i = 1947 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1948Segment : ObservedSegment Through1948Caps 1946 1948 FivePackedReplay.Through1948.initial FivePackedReplay.Through1948.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1948.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1948.replay Through1948Agreement

private noncomputable def Through1950Caps : ℕ → Limits
  | 1948 => FivePackedReplay.Through1950.caps1948
  | 1949 => FivePackedReplay.Through1950.caps1949
  | _ => ⟨0, 0⟩

private theorem Through1950Agreement (i : ℕ) (lower : 1948 ≤ i) (upper : i < 1950) :
    FivePackedReplay.Through1950.observe i = (Through1950Caps i).check := by
  have whereAt : i = 1948 ∨ i = 1949 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1950Segment : ObservedSegment Through1950Caps 1948 1950 FivePackedReplay.Through1950.initial FivePackedReplay.Through1950.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1950.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1950.replay Through1950Agreement

private noncomputable def Through1952Caps : ℕ → Limits
  | 1950 => FivePackedReplay.Through1952.caps1950
  | 1951 => FivePackedReplay.Through1952.caps1951
  | _ => ⟨0, 0⟩

private theorem Through1952Agreement (i : ℕ) (lower : 1950 ≤ i) (upper : i < 1952) :
    FivePackedReplay.Through1952.observe i = (Through1952Caps i).check := by
  have whereAt : i = 1950 ∨ i = 1951 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1952Segment : ObservedSegment Through1952Caps 1950 1952 FivePackedReplay.Through1952.initial FivePackedReplay.Through1952.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1952.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1952.replay Through1952Agreement

private noncomputable def Through1954Caps : ℕ → Limits
  | 1952 => FivePackedReplay.Through1954.caps1952
  | 1953 => FivePackedReplay.Through1954.caps1953
  | _ => ⟨0, 0⟩

private theorem Through1954Agreement (i : ℕ) (lower : 1952 ≤ i) (upper : i < 1954) :
    FivePackedReplay.Through1954.observe i = (Through1954Caps i).check := by
  have whereAt : i = 1952 ∨ i = 1953 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1954Segment : ObservedSegment Through1954Caps 1952 1954 FivePackedReplay.Through1954.initial FivePackedReplay.Through1954.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1954.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1954.replay Through1954Agreement

private noncomputable def Through1956Caps : ℕ → Limits
  | 1954 => FivePackedReplay.Through1956.caps1954
  | 1955 => FivePackedReplay.Through1956.caps1955
  | _ => ⟨0, 0⟩

private theorem Through1956Agreement (i : ℕ) (lower : 1954 ≤ i) (upper : i < 1956) :
    FivePackedReplay.Through1956.observe i = (Through1956Caps i).check := by
  have whereAt : i = 1954 ∨ i = 1955 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1956Segment : ObservedSegment Through1956Caps 1954 1956 FivePackedReplay.Through1956.initial FivePackedReplay.Through1956.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1956.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1956.replay Through1956Agreement

private noncomputable def Through1958Caps : ℕ → Limits
  | 1956 => FivePackedReplay.Through1958.caps1956
  | 1957 => FivePackedReplay.Through1958.caps1957
  | _ => ⟨0, 0⟩

private theorem Through1958Agreement (i : ℕ) (lower : 1956 ≤ i) (upper : i < 1958) :
    FivePackedReplay.Through1958.observe i = (Through1958Caps i).check := by
  have whereAt : i = 1956 ∨ i = 1957 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1958Segment : ObservedSegment Through1958Caps 1956 1958 FivePackedReplay.Through1958.initial FivePackedReplay.Through1958.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1958.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1958.replay Through1958Agreement

private noncomputable def Through1960Caps : ℕ → Limits
  | 1958 => FivePackedReplay.Through1960.caps1958
  | 1959 => FivePackedReplay.Through1960.caps1959
  | _ => ⟨0, 0⟩

private theorem Through1960Agreement (i : ℕ) (lower : 1958 ≤ i) (upper : i < 1960) :
    FivePackedReplay.Through1960.observe i = (Through1960Caps i).check := by
  have whereAt : i = 1958 ∨ i = 1959 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1960Segment : ObservedSegment Through1960Caps 1958 1960 FivePackedReplay.Through1960.initial FivePackedReplay.Through1960.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1960.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1960.replay Through1960Agreement

private noncomputable def Through1962Caps : ℕ → Limits
  | 1960 => FivePackedReplay.Through1962.caps1960
  | 1961 => FivePackedReplay.Through1962.caps1961
  | _ => ⟨0, 0⟩

private theorem Through1962Agreement (i : ℕ) (lower : 1960 ≤ i) (upper : i < 1962) :
    FivePackedReplay.Through1962.observe i = (Through1962Caps i).check := by
  have whereAt : i = 1960 ∨ i = 1961 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1962Segment : ObservedSegment Through1962Caps 1960 1962 FivePackedReplay.Through1962.initial FivePackedReplay.Through1962.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1962.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1962.replay Through1962Agreement

private noncomputable def Through1964Caps : ℕ → Limits
  | 1962 => FivePackedReplay.Through1964.caps1962
  | 1963 => FivePackedReplay.Through1964.caps1963
  | _ => ⟨0, 0⟩

private theorem Through1964Agreement (i : ℕ) (lower : 1962 ≤ i) (upper : i < 1964) :
    FivePackedReplay.Through1964.observe i = (Through1964Caps i).check := by
  have whereAt : i = 1962 ∨ i = 1963 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1964Segment : ObservedSegment Through1964Caps 1962 1964 FivePackedReplay.Through1964.initial FivePackedReplay.Through1964.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1964.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1964.replay Through1964Agreement

private noncomputable def Through1966Caps : ℕ → Limits
  | 1964 => FivePackedReplay.Through1966.caps1964
  | 1965 => FivePackedReplay.Through1966.caps1965
  | _ => ⟨0, 0⟩

private theorem Through1966Agreement (i : ℕ) (lower : 1964 ≤ i) (upper : i < 1966) :
    FivePackedReplay.Through1966.observe i = (Through1966Caps i).check := by
  have whereAt : i = 1964 ∨ i = 1965 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1966Segment : ObservedSegment Through1966Caps 1964 1966 FivePackedReplay.Through1966.initial FivePackedReplay.Through1966.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1966.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1966.replay Through1966Agreement

private noncomputable def Through1968Caps : ℕ → Limits
  | 1966 => FivePackedReplay.Through1968.caps1966
  | 1967 => FivePackedReplay.Through1968.caps1967
  | _ => ⟨0, 0⟩

private theorem Through1968Agreement (i : ℕ) (lower : 1966 ≤ i) (upper : i < 1968) :
    FivePackedReplay.Through1968.observe i = (Through1968Caps i).check := by
  have whereAt : i = 1966 ∨ i = 1967 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1968Segment : ObservedSegment Through1968Caps 1966 1968 FivePackedReplay.Through1968.initial FivePackedReplay.Through1968.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1968.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1968.replay Through1968Agreement

private noncomputable def Through1970Caps : ℕ → Limits
  | 1968 => FivePackedReplay.Through1970.caps1968
  | 1969 => FivePackedReplay.Through1970.caps1969
  | _ => ⟨0, 0⟩

private theorem Through1970Agreement (i : ℕ) (lower : 1968 ≤ i) (upper : i < 1970) :
    FivePackedReplay.Through1970.observe i = (Through1970Caps i).check := by
  have whereAt : i = 1968 ∨ i = 1969 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1970Segment : ObservedSegment Through1970Caps 1968 1970 FivePackedReplay.Through1970.initial FivePackedReplay.Through1970.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1970.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1970.replay Through1970Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1946 (splitLimits 1934 (splitLimits 1928 (splitLimits 1924 Through1924Caps (splitLimits 1926 Through1926Caps Through1928Caps)) (splitLimits 1930 Through1930Caps (splitLimits 1932 Through1932Caps Through1934Caps))) (splitLimits 1940 (splitLimits 1936 Through1936Caps (splitLimits 1938 Through1938Caps Through1940Caps)) (splitLimits 1942 Through1942Caps (splitLimits 1944 Through1944Caps Through1946Caps)))) (splitLimits 1958 (splitLimits 1952 (splitLimits 1948 Through1948Caps (splitLimits 1950 Through1950Caps Through1952Caps)) (splitLimits 1954 Through1954Caps (splitLimits 1956 Through1956Caps Through1958Caps))) (splitLimits 1964 (splitLimits 1960 Through1960Caps (splitLimits 1962 Through1962Caps Through1964Caps)) (splitLimits 1966 Through1966Caps (splitLimits 1968 Through1968Caps Through1970Caps)))))

theorem segment : ObservedSegment limits 1922 1970
    FivePackedReplay.Through1924.initial FivePackedReplay.Through1970.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1924Segment (ObservedSegment.join Through1926Segment Through1928Segment)) (ObservedSegment.join Through1930Segment (ObservedSegment.join Through1932Segment Through1934Segment))) (ObservedSegment.join (ObservedSegment.join Through1936Segment (ObservedSegment.join Through1938Segment Through1940Segment)) (ObservedSegment.join Through1942Segment (ObservedSegment.join Through1944Segment Through1946Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1948Segment (ObservedSegment.join Through1950Segment Through1952Segment)) (ObservedSegment.join Through1954Segment (ObservedSegment.join Through1956Segment Through1958Segment))) (ObservedSegment.join (ObservedSegment.join Through1960Segment (ObservedSegment.join Through1962Segment Through1964Segment)) (ObservedSegment.join Through1966Segment (ObservedSegment.join Through1968Segment Through1970Segment)))))

end FiveObservedChunk1970
