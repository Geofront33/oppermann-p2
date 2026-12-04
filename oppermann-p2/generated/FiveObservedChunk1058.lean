import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1012
import Through1014
import Through1016
import Through1018
import Through1020
import Through1022
import Through1024
import Through1026
import Through1028
import Through1030
import Through1032
import Through1034
import Through1036
import Through1038
import Through1040
import Through1042
import Through1044
import Through1046
import Through1048
import Through1050
import Through1052
import Through1054
import Through1056
import Through1058
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1058

private noncomputable def Through1012Caps : ℕ → Limits
  | 1010 => FivePackedReplay.Through1012.caps1010
  | 1011 => FivePackedReplay.Through1012.caps1011
  | _ => ⟨0, 0⟩

private theorem Through1012Agreement (i : ℕ) (lower : 1010 ≤ i) (upper : i < 1012) :
    FivePackedReplay.Through1012.observe i = (Through1012Caps i).check := by
  have whereAt : i = 1010 ∨ i = 1011 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1012Segment : ObservedSegment Through1012Caps 1010 1012 FivePackedReplay.Through1012.initial FivePackedReplay.Through1012.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1012.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1012.replay Through1012Agreement

private noncomputable def Through1014Caps : ℕ → Limits
  | 1012 => FivePackedReplay.Through1014.caps1012
  | 1013 => FivePackedReplay.Through1014.caps1013
  | _ => ⟨0, 0⟩

private theorem Through1014Agreement (i : ℕ) (lower : 1012 ≤ i) (upper : i < 1014) :
    FivePackedReplay.Through1014.observe i = (Through1014Caps i).check := by
  have whereAt : i = 1012 ∨ i = 1013 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1014Segment : ObservedSegment Through1014Caps 1012 1014 FivePackedReplay.Through1014.initial FivePackedReplay.Through1014.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1014.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1014.replay Through1014Agreement

private noncomputable def Through1016Caps : ℕ → Limits
  | 1014 => FivePackedReplay.Through1016.caps1014
  | 1015 => FivePackedReplay.Through1016.caps1015
  | _ => ⟨0, 0⟩

private theorem Through1016Agreement (i : ℕ) (lower : 1014 ≤ i) (upper : i < 1016) :
    FivePackedReplay.Through1016.observe i = (Through1016Caps i).check := by
  have whereAt : i = 1014 ∨ i = 1015 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1016Segment : ObservedSegment Through1016Caps 1014 1016 FivePackedReplay.Through1016.initial FivePackedReplay.Through1016.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1016.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1016.replay Through1016Agreement

private noncomputable def Through1018Caps : ℕ → Limits
  | 1016 => FivePackedReplay.Through1018.caps1016
  | 1017 => FivePackedReplay.Through1018.caps1017
  | _ => ⟨0, 0⟩

private theorem Through1018Agreement (i : ℕ) (lower : 1016 ≤ i) (upper : i < 1018) :
    FivePackedReplay.Through1018.observe i = (Through1018Caps i).check := by
  have whereAt : i = 1016 ∨ i = 1017 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1018Segment : ObservedSegment Through1018Caps 1016 1018 FivePackedReplay.Through1018.initial FivePackedReplay.Through1018.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1018.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1018.replay Through1018Agreement

private noncomputable def Through1020Caps : ℕ → Limits
  | 1018 => FivePackedReplay.Through1020.caps1018
  | 1019 => FivePackedReplay.Through1020.caps1019
  | _ => ⟨0, 0⟩

private theorem Through1020Agreement (i : ℕ) (lower : 1018 ≤ i) (upper : i < 1020) :
    FivePackedReplay.Through1020.observe i = (Through1020Caps i).check := by
  have whereAt : i = 1018 ∨ i = 1019 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1020Segment : ObservedSegment Through1020Caps 1018 1020 FivePackedReplay.Through1020.initial FivePackedReplay.Through1020.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1020.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1020.replay Through1020Agreement

private noncomputable def Through1022Caps : ℕ → Limits
  | 1020 => FivePackedReplay.Through1022.caps1020
  | 1021 => FivePackedReplay.Through1022.caps1021
  | _ => ⟨0, 0⟩

private theorem Through1022Agreement (i : ℕ) (lower : 1020 ≤ i) (upper : i < 1022) :
    FivePackedReplay.Through1022.observe i = (Through1022Caps i).check := by
  have whereAt : i = 1020 ∨ i = 1021 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1022Segment : ObservedSegment Through1022Caps 1020 1022 FivePackedReplay.Through1022.initial FivePackedReplay.Through1022.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1022.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1022.replay Through1022Agreement

private noncomputable def Through1024Caps : ℕ → Limits
  | 1022 => FivePackedReplay.Through1024.caps1022
  | 1023 => FivePackedReplay.Through1024.caps1023
  | _ => ⟨0, 0⟩

private theorem Through1024Agreement (i : ℕ) (lower : 1022 ≤ i) (upper : i < 1024) :
    FivePackedReplay.Through1024.observe i = (Through1024Caps i).check := by
  have whereAt : i = 1022 ∨ i = 1023 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1024Segment : ObservedSegment Through1024Caps 1022 1024 FivePackedReplay.Through1024.initial FivePackedReplay.Through1024.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1024.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1024.replay Through1024Agreement

private noncomputable def Through1026Caps : ℕ → Limits
  | 1024 => FivePackedReplay.Through1026.caps1024
  | 1025 => FivePackedReplay.Through1026.caps1025
  | _ => ⟨0, 0⟩

private theorem Through1026Agreement (i : ℕ) (lower : 1024 ≤ i) (upper : i < 1026) :
    FivePackedReplay.Through1026.observe i = (Through1026Caps i).check := by
  have whereAt : i = 1024 ∨ i = 1025 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1026Segment : ObservedSegment Through1026Caps 1024 1026 FivePackedReplay.Through1026.initial FivePackedReplay.Through1026.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1026.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1026.replay Through1026Agreement

private noncomputable def Through1028Caps : ℕ → Limits
  | 1026 => FivePackedReplay.Through1028.caps1026
  | 1027 => FivePackedReplay.Through1028.caps1027
  | _ => ⟨0, 0⟩

private theorem Through1028Agreement (i : ℕ) (lower : 1026 ≤ i) (upper : i < 1028) :
    FivePackedReplay.Through1028.observe i = (Through1028Caps i).check := by
  have whereAt : i = 1026 ∨ i = 1027 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1028Segment : ObservedSegment Through1028Caps 1026 1028 FivePackedReplay.Through1028.initial FivePackedReplay.Through1028.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1028.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1028.replay Through1028Agreement

private noncomputable def Through1030Caps : ℕ → Limits
  | 1028 => FivePackedReplay.Through1030.caps1028
  | 1029 => FivePackedReplay.Through1030.caps1029
  | _ => ⟨0, 0⟩

private theorem Through1030Agreement (i : ℕ) (lower : 1028 ≤ i) (upper : i < 1030) :
    FivePackedReplay.Through1030.observe i = (Through1030Caps i).check := by
  have whereAt : i = 1028 ∨ i = 1029 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1030Segment : ObservedSegment Through1030Caps 1028 1030 FivePackedReplay.Through1030.initial FivePackedReplay.Through1030.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1030.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1030.replay Through1030Agreement

private noncomputable def Through1032Caps : ℕ → Limits
  | 1030 => FivePackedReplay.Through1032.caps1030
  | 1031 => FivePackedReplay.Through1032.caps1031
  | _ => ⟨0, 0⟩

private theorem Through1032Agreement (i : ℕ) (lower : 1030 ≤ i) (upper : i < 1032) :
    FivePackedReplay.Through1032.observe i = (Through1032Caps i).check := by
  have whereAt : i = 1030 ∨ i = 1031 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1032Segment : ObservedSegment Through1032Caps 1030 1032 FivePackedReplay.Through1032.initial FivePackedReplay.Through1032.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1032.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1032.replay Through1032Agreement

private noncomputable def Through1034Caps : ℕ → Limits
  | 1032 => FivePackedReplay.Through1034.caps1032
  | 1033 => FivePackedReplay.Through1034.caps1033
  | _ => ⟨0, 0⟩

private theorem Through1034Agreement (i : ℕ) (lower : 1032 ≤ i) (upper : i < 1034) :
    FivePackedReplay.Through1034.observe i = (Through1034Caps i).check := by
  have whereAt : i = 1032 ∨ i = 1033 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1034Segment : ObservedSegment Through1034Caps 1032 1034 FivePackedReplay.Through1034.initial FivePackedReplay.Through1034.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1034.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1034.replay Through1034Agreement

private noncomputable def Through1036Caps : ℕ → Limits
  | 1034 => FivePackedReplay.Through1036.caps1034
  | 1035 => FivePackedReplay.Through1036.caps1035
  | _ => ⟨0, 0⟩

private theorem Through1036Agreement (i : ℕ) (lower : 1034 ≤ i) (upper : i < 1036) :
    FivePackedReplay.Through1036.observe i = (Through1036Caps i).check := by
  have whereAt : i = 1034 ∨ i = 1035 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1036Segment : ObservedSegment Through1036Caps 1034 1036 FivePackedReplay.Through1036.initial FivePackedReplay.Through1036.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1036.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1036.replay Through1036Agreement

private noncomputable def Through1038Caps : ℕ → Limits
  | 1036 => FivePackedReplay.Through1038.caps1036
  | 1037 => FivePackedReplay.Through1038.caps1037
  | _ => ⟨0, 0⟩

private theorem Through1038Agreement (i : ℕ) (lower : 1036 ≤ i) (upper : i < 1038) :
    FivePackedReplay.Through1038.observe i = (Through1038Caps i).check := by
  have whereAt : i = 1036 ∨ i = 1037 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1038Segment : ObservedSegment Through1038Caps 1036 1038 FivePackedReplay.Through1038.initial FivePackedReplay.Through1038.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1038.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1038.replay Through1038Agreement

private noncomputable def Through1040Caps : ℕ → Limits
  | 1038 => FivePackedReplay.Through1040.caps1038
  | 1039 => FivePackedReplay.Through1040.caps1039
  | _ => ⟨0, 0⟩

private theorem Through1040Agreement (i : ℕ) (lower : 1038 ≤ i) (upper : i < 1040) :
    FivePackedReplay.Through1040.observe i = (Through1040Caps i).check := by
  have whereAt : i = 1038 ∨ i = 1039 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1040Segment : ObservedSegment Through1040Caps 1038 1040 FivePackedReplay.Through1040.initial FivePackedReplay.Through1040.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1040.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1040.replay Through1040Agreement

private noncomputable def Through1042Caps : ℕ → Limits
  | 1040 => FivePackedReplay.Through1042.caps1040
  | 1041 => FivePackedReplay.Through1042.caps1041
  | _ => ⟨0, 0⟩

private theorem Through1042Agreement (i : ℕ) (lower : 1040 ≤ i) (upper : i < 1042) :
    FivePackedReplay.Through1042.observe i = (Through1042Caps i).check := by
  have whereAt : i = 1040 ∨ i = 1041 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1042Segment : ObservedSegment Through1042Caps 1040 1042 FivePackedReplay.Through1042.initial FivePackedReplay.Through1042.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1042.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1042.replay Through1042Agreement

private noncomputable def Through1044Caps : ℕ → Limits
  | 1042 => FivePackedReplay.Through1044.caps1042
  | 1043 => FivePackedReplay.Through1044.caps1043
  | _ => ⟨0, 0⟩

private theorem Through1044Agreement (i : ℕ) (lower : 1042 ≤ i) (upper : i < 1044) :
    FivePackedReplay.Through1044.observe i = (Through1044Caps i).check := by
  have whereAt : i = 1042 ∨ i = 1043 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1044Segment : ObservedSegment Through1044Caps 1042 1044 FivePackedReplay.Through1044.initial FivePackedReplay.Through1044.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1044.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1044.replay Through1044Agreement

private noncomputable def Through1046Caps : ℕ → Limits
  | 1044 => FivePackedReplay.Through1046.caps1044
  | 1045 => FivePackedReplay.Through1046.caps1045
  | _ => ⟨0, 0⟩

private theorem Through1046Agreement (i : ℕ) (lower : 1044 ≤ i) (upper : i < 1046) :
    FivePackedReplay.Through1046.observe i = (Through1046Caps i).check := by
  have whereAt : i = 1044 ∨ i = 1045 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1046Segment : ObservedSegment Through1046Caps 1044 1046 FivePackedReplay.Through1046.initial FivePackedReplay.Through1046.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1046.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1046.replay Through1046Agreement

private noncomputable def Through1048Caps : ℕ → Limits
  | 1046 => FivePackedReplay.Through1048.caps1046
  | 1047 => FivePackedReplay.Through1048.caps1047
  | _ => ⟨0, 0⟩

private theorem Through1048Agreement (i : ℕ) (lower : 1046 ≤ i) (upper : i < 1048) :
    FivePackedReplay.Through1048.observe i = (Through1048Caps i).check := by
  have whereAt : i = 1046 ∨ i = 1047 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1048Segment : ObservedSegment Through1048Caps 1046 1048 FivePackedReplay.Through1048.initial FivePackedReplay.Through1048.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1048.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1048.replay Through1048Agreement

private noncomputable def Through1050Caps : ℕ → Limits
  | 1048 => FivePackedReplay.Through1050.caps1048
  | 1049 => FivePackedReplay.Through1050.caps1049
  | _ => ⟨0, 0⟩

private theorem Through1050Agreement (i : ℕ) (lower : 1048 ≤ i) (upper : i < 1050) :
    FivePackedReplay.Through1050.observe i = (Through1050Caps i).check := by
  have whereAt : i = 1048 ∨ i = 1049 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1050Segment : ObservedSegment Through1050Caps 1048 1050 FivePackedReplay.Through1050.initial FivePackedReplay.Through1050.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1050.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1050.replay Through1050Agreement

private noncomputable def Through1052Caps : ℕ → Limits
  | 1050 => FivePackedReplay.Through1052.caps1050
  | 1051 => FivePackedReplay.Through1052.caps1051
  | _ => ⟨0, 0⟩

private theorem Through1052Agreement (i : ℕ) (lower : 1050 ≤ i) (upper : i < 1052) :
    FivePackedReplay.Through1052.observe i = (Through1052Caps i).check := by
  have whereAt : i = 1050 ∨ i = 1051 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1052Segment : ObservedSegment Through1052Caps 1050 1052 FivePackedReplay.Through1052.initial FivePackedReplay.Through1052.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1052.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1052.replay Through1052Agreement

private noncomputable def Through1054Caps : ℕ → Limits
  | 1052 => FivePackedReplay.Through1054.caps1052
  | 1053 => FivePackedReplay.Through1054.caps1053
  | _ => ⟨0, 0⟩

private theorem Through1054Agreement (i : ℕ) (lower : 1052 ≤ i) (upper : i < 1054) :
    FivePackedReplay.Through1054.observe i = (Through1054Caps i).check := by
  have whereAt : i = 1052 ∨ i = 1053 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1054Segment : ObservedSegment Through1054Caps 1052 1054 FivePackedReplay.Through1054.initial FivePackedReplay.Through1054.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1054.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1054.replay Through1054Agreement

private noncomputable def Through1056Caps : ℕ → Limits
  | 1054 => FivePackedReplay.Through1056.caps1054
  | 1055 => FivePackedReplay.Through1056.caps1055
  | _ => ⟨0, 0⟩

private theorem Through1056Agreement (i : ℕ) (lower : 1054 ≤ i) (upper : i < 1056) :
    FivePackedReplay.Through1056.observe i = (Through1056Caps i).check := by
  have whereAt : i = 1054 ∨ i = 1055 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1056Segment : ObservedSegment Through1056Caps 1054 1056 FivePackedReplay.Through1056.initial FivePackedReplay.Through1056.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1056.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1056.replay Through1056Agreement

private noncomputable def Through1058Caps : ℕ → Limits
  | 1056 => FivePackedReplay.Through1058.caps1056
  | 1057 => FivePackedReplay.Through1058.caps1057
  | _ => ⟨0, 0⟩

private theorem Through1058Agreement (i : ℕ) (lower : 1056 ≤ i) (upper : i < 1058) :
    FivePackedReplay.Through1058.observe i = (Through1058Caps i).check := by
  have whereAt : i = 1056 ∨ i = 1057 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1058Segment : ObservedSegment Through1058Caps 1056 1058 FivePackedReplay.Through1058.initial FivePackedReplay.Through1058.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1058.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1058.replay Through1058Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1034 (splitLimits 1022 (splitLimits 1016 (splitLimits 1012 Through1012Caps (splitLimits 1014 Through1014Caps Through1016Caps)) (splitLimits 1018 Through1018Caps (splitLimits 1020 Through1020Caps Through1022Caps))) (splitLimits 1028 (splitLimits 1024 Through1024Caps (splitLimits 1026 Through1026Caps Through1028Caps)) (splitLimits 1030 Through1030Caps (splitLimits 1032 Through1032Caps Through1034Caps)))) (splitLimits 1046 (splitLimits 1040 (splitLimits 1036 Through1036Caps (splitLimits 1038 Through1038Caps Through1040Caps)) (splitLimits 1042 Through1042Caps (splitLimits 1044 Through1044Caps Through1046Caps))) (splitLimits 1052 (splitLimits 1048 Through1048Caps (splitLimits 1050 Through1050Caps Through1052Caps)) (splitLimits 1054 Through1054Caps (splitLimits 1056 Through1056Caps Through1058Caps)))))

theorem segment : ObservedSegment limits 1010 1058
    FivePackedReplay.Through1012.initial FivePackedReplay.Through1058.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1012Segment (ObservedSegment.join Through1014Segment Through1016Segment)) (ObservedSegment.join Through1018Segment (ObservedSegment.join Through1020Segment Through1022Segment))) (ObservedSegment.join (ObservedSegment.join Through1024Segment (ObservedSegment.join Through1026Segment Through1028Segment)) (ObservedSegment.join Through1030Segment (ObservedSegment.join Through1032Segment Through1034Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1036Segment (ObservedSegment.join Through1038Segment Through1040Segment)) (ObservedSegment.join Through1042Segment (ObservedSegment.join Through1044Segment Through1046Segment))) (ObservedSegment.join (ObservedSegment.join Through1048Segment (ObservedSegment.join Through1050Segment Through1052Segment)) (ObservedSegment.join Through1054Segment (ObservedSegment.join Through1056Segment Through1058Segment)))))

end FiveObservedChunk1058
