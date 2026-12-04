import OppermannP2.HalfTerminalFiveObservedAssembly
import Through2020
import Through2022
import Through2024
import Through2026
import Through2028
import Through2030
import Through2032
import Through2034
import Through2036
import Through2038
import Through2040
import Through2042
import Through2044
import Through2046
import Through2048
import Through2050
import Through2052
import Through2054
import Through2056
import Through2058
import Through2060
import Through2062
import Through2064
import Through2066
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk2066

private noncomputable def Through2020Caps : ℕ → Limits
  | 2018 => FivePackedReplay.Through2020.caps2018
  | 2019 => FivePackedReplay.Through2020.caps2019
  | _ => ⟨0, 0⟩

private theorem Through2020Agreement (i : ℕ) (lower : 2018 ≤ i) (upper : i < 2020) :
    FivePackedReplay.Through2020.observe i = (Through2020Caps i).check := by
  have whereAt : i = 2018 ∨ i = 2019 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2020Segment : ObservedSegment Through2020Caps 2018 2020 FivePackedReplay.Through2020.initial FivePackedReplay.Through2020.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2020.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2020.replay Through2020Agreement

private noncomputable def Through2022Caps : ℕ → Limits
  | 2020 => FivePackedReplay.Through2022.caps2020
  | 2021 => FivePackedReplay.Through2022.caps2021
  | _ => ⟨0, 0⟩

private theorem Through2022Agreement (i : ℕ) (lower : 2020 ≤ i) (upper : i < 2022) :
    FivePackedReplay.Through2022.observe i = (Through2022Caps i).check := by
  have whereAt : i = 2020 ∨ i = 2021 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2022Segment : ObservedSegment Through2022Caps 2020 2022 FivePackedReplay.Through2022.initial FivePackedReplay.Through2022.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2022.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2022.replay Through2022Agreement

private noncomputable def Through2024Caps : ℕ → Limits
  | 2022 => FivePackedReplay.Through2024.caps2022
  | 2023 => FivePackedReplay.Through2024.caps2023
  | _ => ⟨0, 0⟩

private theorem Through2024Agreement (i : ℕ) (lower : 2022 ≤ i) (upper : i < 2024) :
    FivePackedReplay.Through2024.observe i = (Through2024Caps i).check := by
  have whereAt : i = 2022 ∨ i = 2023 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2024Segment : ObservedSegment Through2024Caps 2022 2024 FivePackedReplay.Through2024.initial FivePackedReplay.Through2024.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2024.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2024.replay Through2024Agreement

private noncomputable def Through2026Caps : ℕ → Limits
  | 2024 => FivePackedReplay.Through2026.caps2024
  | 2025 => FivePackedReplay.Through2026.caps2025
  | _ => ⟨0, 0⟩

private theorem Through2026Agreement (i : ℕ) (lower : 2024 ≤ i) (upper : i < 2026) :
    FivePackedReplay.Through2026.observe i = (Through2026Caps i).check := by
  have whereAt : i = 2024 ∨ i = 2025 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2026Segment : ObservedSegment Through2026Caps 2024 2026 FivePackedReplay.Through2026.initial FivePackedReplay.Through2026.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2026.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2026.replay Through2026Agreement

private noncomputable def Through2028Caps : ℕ → Limits
  | 2026 => FivePackedReplay.Through2028.caps2026
  | 2027 => FivePackedReplay.Through2028.caps2027
  | _ => ⟨0, 0⟩

private theorem Through2028Agreement (i : ℕ) (lower : 2026 ≤ i) (upper : i < 2028) :
    FivePackedReplay.Through2028.observe i = (Through2028Caps i).check := by
  have whereAt : i = 2026 ∨ i = 2027 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2028Segment : ObservedSegment Through2028Caps 2026 2028 FivePackedReplay.Through2028.initial FivePackedReplay.Through2028.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2028.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2028.replay Through2028Agreement

private noncomputable def Through2030Caps : ℕ → Limits
  | 2028 => FivePackedReplay.Through2030.caps2028
  | 2029 => FivePackedReplay.Through2030.caps2029
  | _ => ⟨0, 0⟩

private theorem Through2030Agreement (i : ℕ) (lower : 2028 ≤ i) (upper : i < 2030) :
    FivePackedReplay.Through2030.observe i = (Through2030Caps i).check := by
  have whereAt : i = 2028 ∨ i = 2029 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2030Segment : ObservedSegment Through2030Caps 2028 2030 FivePackedReplay.Through2030.initial FivePackedReplay.Through2030.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2030.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2030.replay Through2030Agreement

private noncomputable def Through2032Caps : ℕ → Limits
  | 2030 => FivePackedReplay.Through2032.caps2030
  | 2031 => FivePackedReplay.Through2032.caps2031
  | _ => ⟨0, 0⟩

private theorem Through2032Agreement (i : ℕ) (lower : 2030 ≤ i) (upper : i < 2032) :
    FivePackedReplay.Through2032.observe i = (Through2032Caps i).check := by
  have whereAt : i = 2030 ∨ i = 2031 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2032Segment : ObservedSegment Through2032Caps 2030 2032 FivePackedReplay.Through2032.initial FivePackedReplay.Through2032.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2032.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2032.replay Through2032Agreement

private noncomputable def Through2034Caps : ℕ → Limits
  | 2032 => FivePackedReplay.Through2034.caps2032
  | 2033 => FivePackedReplay.Through2034.caps2033
  | _ => ⟨0, 0⟩

private theorem Through2034Agreement (i : ℕ) (lower : 2032 ≤ i) (upper : i < 2034) :
    FivePackedReplay.Through2034.observe i = (Through2034Caps i).check := by
  have whereAt : i = 2032 ∨ i = 2033 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2034Segment : ObservedSegment Through2034Caps 2032 2034 FivePackedReplay.Through2034.initial FivePackedReplay.Through2034.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2034.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2034.replay Through2034Agreement

private noncomputable def Through2036Caps : ℕ → Limits
  | 2034 => FivePackedReplay.Through2036.caps2034
  | 2035 => FivePackedReplay.Through2036.caps2035
  | _ => ⟨0, 0⟩

private theorem Through2036Agreement (i : ℕ) (lower : 2034 ≤ i) (upper : i < 2036) :
    FivePackedReplay.Through2036.observe i = (Through2036Caps i).check := by
  have whereAt : i = 2034 ∨ i = 2035 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2036Segment : ObservedSegment Through2036Caps 2034 2036 FivePackedReplay.Through2036.initial FivePackedReplay.Through2036.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2036.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2036.replay Through2036Agreement

private noncomputable def Through2038Caps : ℕ → Limits
  | 2036 => FivePackedReplay.Through2038.caps2036
  | 2037 => FivePackedReplay.Through2038.caps2037
  | _ => ⟨0, 0⟩

private theorem Through2038Agreement (i : ℕ) (lower : 2036 ≤ i) (upper : i < 2038) :
    FivePackedReplay.Through2038.observe i = (Through2038Caps i).check := by
  have whereAt : i = 2036 ∨ i = 2037 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2038Segment : ObservedSegment Through2038Caps 2036 2038 FivePackedReplay.Through2038.initial FivePackedReplay.Through2038.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2038.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2038.replay Through2038Agreement

private noncomputable def Through2040Caps : ℕ → Limits
  | 2038 => FivePackedReplay.Through2040.caps2038
  | 2039 => FivePackedReplay.Through2040.caps2039
  | _ => ⟨0, 0⟩

private theorem Through2040Agreement (i : ℕ) (lower : 2038 ≤ i) (upper : i < 2040) :
    FivePackedReplay.Through2040.observe i = (Through2040Caps i).check := by
  have whereAt : i = 2038 ∨ i = 2039 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2040Segment : ObservedSegment Through2040Caps 2038 2040 FivePackedReplay.Through2040.initial FivePackedReplay.Through2040.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2040.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2040.replay Through2040Agreement

private noncomputable def Through2042Caps : ℕ → Limits
  | 2040 => FivePackedReplay.Through2042.caps2040
  | 2041 => FivePackedReplay.Through2042.caps2041
  | _ => ⟨0, 0⟩

private theorem Through2042Agreement (i : ℕ) (lower : 2040 ≤ i) (upper : i < 2042) :
    FivePackedReplay.Through2042.observe i = (Through2042Caps i).check := by
  have whereAt : i = 2040 ∨ i = 2041 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2042Segment : ObservedSegment Through2042Caps 2040 2042 FivePackedReplay.Through2042.initial FivePackedReplay.Through2042.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2042.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2042.replay Through2042Agreement

private noncomputable def Through2044Caps : ℕ → Limits
  | 2042 => FivePackedReplay.Through2044.caps2042
  | 2043 => FivePackedReplay.Through2044.caps2043
  | _ => ⟨0, 0⟩

private theorem Through2044Agreement (i : ℕ) (lower : 2042 ≤ i) (upper : i < 2044) :
    FivePackedReplay.Through2044.observe i = (Through2044Caps i).check := by
  have whereAt : i = 2042 ∨ i = 2043 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2044Segment : ObservedSegment Through2044Caps 2042 2044 FivePackedReplay.Through2044.initial FivePackedReplay.Through2044.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2044.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2044.replay Through2044Agreement

private noncomputable def Through2046Caps : ℕ → Limits
  | 2044 => FivePackedReplay.Through2046.caps2044
  | 2045 => FivePackedReplay.Through2046.caps2045
  | _ => ⟨0, 0⟩

private theorem Through2046Agreement (i : ℕ) (lower : 2044 ≤ i) (upper : i < 2046) :
    FivePackedReplay.Through2046.observe i = (Through2046Caps i).check := by
  have whereAt : i = 2044 ∨ i = 2045 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2046Segment : ObservedSegment Through2046Caps 2044 2046 FivePackedReplay.Through2046.initial FivePackedReplay.Through2046.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2046.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2046.replay Through2046Agreement

private noncomputable def Through2048Caps : ℕ → Limits
  | 2046 => FivePackedReplay.Through2048.caps2046
  | 2047 => FivePackedReplay.Through2048.caps2047
  | _ => ⟨0, 0⟩

private theorem Through2048Agreement (i : ℕ) (lower : 2046 ≤ i) (upper : i < 2048) :
    FivePackedReplay.Through2048.observe i = (Through2048Caps i).check := by
  have whereAt : i = 2046 ∨ i = 2047 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2048Segment : ObservedSegment Through2048Caps 2046 2048 FivePackedReplay.Through2048.initial FivePackedReplay.Through2048.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2048.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2048.replay Through2048Agreement

private noncomputable def Through2050Caps : ℕ → Limits
  | 2048 => FivePackedReplay.Through2050.caps2048
  | 2049 => FivePackedReplay.Through2050.caps2049
  | _ => ⟨0, 0⟩

private theorem Through2050Agreement (i : ℕ) (lower : 2048 ≤ i) (upper : i < 2050) :
    FivePackedReplay.Through2050.observe i = (Through2050Caps i).check := by
  have whereAt : i = 2048 ∨ i = 2049 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2050Segment : ObservedSegment Through2050Caps 2048 2050 FivePackedReplay.Through2050.initial FivePackedReplay.Through2050.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2050.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2050.replay Through2050Agreement

private noncomputable def Through2052Caps : ℕ → Limits
  | 2050 => FivePackedReplay.Through2052.caps2050
  | 2051 => FivePackedReplay.Through2052.caps2051
  | _ => ⟨0, 0⟩

private theorem Through2052Agreement (i : ℕ) (lower : 2050 ≤ i) (upper : i < 2052) :
    FivePackedReplay.Through2052.observe i = (Through2052Caps i).check := by
  have whereAt : i = 2050 ∨ i = 2051 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2052Segment : ObservedSegment Through2052Caps 2050 2052 FivePackedReplay.Through2052.initial FivePackedReplay.Through2052.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2052.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2052.replay Through2052Agreement

private noncomputable def Through2054Caps : ℕ → Limits
  | 2052 => FivePackedReplay.Through2054.caps2052
  | 2053 => FivePackedReplay.Through2054.caps2053
  | _ => ⟨0, 0⟩

private theorem Through2054Agreement (i : ℕ) (lower : 2052 ≤ i) (upper : i < 2054) :
    FivePackedReplay.Through2054.observe i = (Through2054Caps i).check := by
  have whereAt : i = 2052 ∨ i = 2053 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2054Segment : ObservedSegment Through2054Caps 2052 2054 FivePackedReplay.Through2054.initial FivePackedReplay.Through2054.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2054.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2054.replay Through2054Agreement

private noncomputable def Through2056Caps : ℕ → Limits
  | 2054 => FivePackedReplay.Through2056.caps2054
  | 2055 => FivePackedReplay.Through2056.caps2055
  | _ => ⟨0, 0⟩

private theorem Through2056Agreement (i : ℕ) (lower : 2054 ≤ i) (upper : i < 2056) :
    FivePackedReplay.Through2056.observe i = (Through2056Caps i).check := by
  have whereAt : i = 2054 ∨ i = 2055 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2056Segment : ObservedSegment Through2056Caps 2054 2056 FivePackedReplay.Through2056.initial FivePackedReplay.Through2056.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2056.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2056.replay Through2056Agreement

private noncomputable def Through2058Caps : ℕ → Limits
  | 2056 => FivePackedReplay.Through2058.caps2056
  | 2057 => FivePackedReplay.Through2058.caps2057
  | _ => ⟨0, 0⟩

private theorem Through2058Agreement (i : ℕ) (lower : 2056 ≤ i) (upper : i < 2058) :
    FivePackedReplay.Through2058.observe i = (Through2058Caps i).check := by
  have whereAt : i = 2056 ∨ i = 2057 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2058Segment : ObservedSegment Through2058Caps 2056 2058 FivePackedReplay.Through2058.initial FivePackedReplay.Through2058.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2058.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2058.replay Through2058Agreement

private noncomputable def Through2060Caps : ℕ → Limits
  | 2058 => FivePackedReplay.Through2060.caps2058
  | 2059 => FivePackedReplay.Through2060.caps2059
  | _ => ⟨0, 0⟩

private theorem Through2060Agreement (i : ℕ) (lower : 2058 ≤ i) (upper : i < 2060) :
    FivePackedReplay.Through2060.observe i = (Through2060Caps i).check := by
  have whereAt : i = 2058 ∨ i = 2059 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2060Segment : ObservedSegment Through2060Caps 2058 2060 FivePackedReplay.Through2060.initial FivePackedReplay.Through2060.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2060.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2060.replay Through2060Agreement

private noncomputable def Through2062Caps : ℕ → Limits
  | 2060 => FivePackedReplay.Through2062.caps2060
  | 2061 => FivePackedReplay.Through2062.caps2061
  | _ => ⟨0, 0⟩

private theorem Through2062Agreement (i : ℕ) (lower : 2060 ≤ i) (upper : i < 2062) :
    FivePackedReplay.Through2062.observe i = (Through2062Caps i).check := by
  have whereAt : i = 2060 ∨ i = 2061 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2062Segment : ObservedSegment Through2062Caps 2060 2062 FivePackedReplay.Through2062.initial FivePackedReplay.Through2062.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2062.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2062.replay Through2062Agreement

private noncomputable def Through2064Caps : ℕ → Limits
  | 2062 => FivePackedReplay.Through2064.caps2062
  | 2063 => FivePackedReplay.Through2064.caps2063
  | _ => ⟨0, 0⟩

private theorem Through2064Agreement (i : ℕ) (lower : 2062 ≤ i) (upper : i < 2064) :
    FivePackedReplay.Through2064.observe i = (Through2064Caps i).check := by
  have whereAt : i = 2062 ∨ i = 2063 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2064Segment : ObservedSegment Through2064Caps 2062 2064 FivePackedReplay.Through2064.initial FivePackedReplay.Through2064.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2064.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2064.replay Through2064Agreement

private noncomputable def Through2066Caps : ℕ → Limits
  | 2064 => FivePackedReplay.Through2066.caps2064
  | 2065 => FivePackedReplay.Through2066.caps2065
  | _ => ⟨0, 0⟩

private theorem Through2066Agreement (i : ℕ) (lower : 2064 ≤ i) (upper : i < 2066) :
    FivePackedReplay.Through2066.observe i = (Through2066Caps i).check := by
  have whereAt : i = 2064 ∨ i = 2065 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2066Segment : ObservedSegment Through2066Caps 2064 2066 FivePackedReplay.Through2066.initial FivePackedReplay.Through2066.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2066.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2066.replay Through2066Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 2042 (splitLimits 2030 (splitLimits 2024 (splitLimits 2020 Through2020Caps (splitLimits 2022 Through2022Caps Through2024Caps)) (splitLimits 2026 Through2026Caps (splitLimits 2028 Through2028Caps Through2030Caps))) (splitLimits 2036 (splitLimits 2032 Through2032Caps (splitLimits 2034 Through2034Caps Through2036Caps)) (splitLimits 2038 Through2038Caps (splitLimits 2040 Through2040Caps Through2042Caps)))) (splitLimits 2054 (splitLimits 2048 (splitLimits 2044 Through2044Caps (splitLimits 2046 Through2046Caps Through2048Caps)) (splitLimits 2050 Through2050Caps (splitLimits 2052 Through2052Caps Through2054Caps))) (splitLimits 2060 (splitLimits 2056 Through2056Caps (splitLimits 2058 Through2058Caps Through2060Caps)) (splitLimits 2062 Through2062Caps (splitLimits 2064 Through2064Caps Through2066Caps)))))

theorem segment : ObservedSegment limits 2018 2066
    FivePackedReplay.Through2020.initial FivePackedReplay.Through2066.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2020Segment (ObservedSegment.join Through2022Segment Through2024Segment)) (ObservedSegment.join Through2026Segment (ObservedSegment.join Through2028Segment Through2030Segment))) (ObservedSegment.join (ObservedSegment.join Through2032Segment (ObservedSegment.join Through2034Segment Through2036Segment)) (ObservedSegment.join Through2038Segment (ObservedSegment.join Through2040Segment Through2042Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2044Segment (ObservedSegment.join Through2046Segment Through2048Segment)) (ObservedSegment.join Through2050Segment (ObservedSegment.join Through2052Segment Through2054Segment))) (ObservedSegment.join (ObservedSegment.join Through2056Segment (ObservedSegment.join Through2058Segment Through2060Segment)) (ObservedSegment.join Through2062Segment (ObservedSegment.join Through2064Segment Through2066Segment)))))

end FiveObservedChunk2066
