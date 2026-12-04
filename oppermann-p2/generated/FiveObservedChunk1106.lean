import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1060
import Through1062
import Through1064
import Through1066
import Through1068
import Through1070
import Through1072
import Through1074
import Through1076
import Through1078
import Through1080
import Through1082
import Through1084
import Through1086
import Through1088
import Through1090
import Through1092
import Through1094
import Through1096
import Through1098
import Through1100
import Through1102
import Through1104
import Through1106
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1106

private noncomputable def Through1060Caps : ℕ → Limits
  | 1058 => FivePackedReplay.Through1060.caps1058
  | 1059 => FivePackedReplay.Through1060.caps1059
  | _ => ⟨0, 0⟩

private theorem Through1060Agreement (i : ℕ) (lower : 1058 ≤ i) (upper : i < 1060) :
    FivePackedReplay.Through1060.observe i = (Through1060Caps i).check := by
  have whereAt : i = 1058 ∨ i = 1059 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1060Segment : ObservedSegment Through1060Caps 1058 1060 FivePackedReplay.Through1060.initial FivePackedReplay.Through1060.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1060.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1060.replay Through1060Agreement

private noncomputable def Through1062Caps : ℕ → Limits
  | 1060 => FivePackedReplay.Through1062.caps1060
  | 1061 => FivePackedReplay.Through1062.caps1061
  | _ => ⟨0, 0⟩

private theorem Through1062Agreement (i : ℕ) (lower : 1060 ≤ i) (upper : i < 1062) :
    FivePackedReplay.Through1062.observe i = (Through1062Caps i).check := by
  have whereAt : i = 1060 ∨ i = 1061 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1062Segment : ObservedSegment Through1062Caps 1060 1062 FivePackedReplay.Through1062.initial FivePackedReplay.Through1062.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1062.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1062.replay Through1062Agreement

private noncomputable def Through1064Caps : ℕ → Limits
  | 1062 => FivePackedReplay.Through1064.caps1062
  | 1063 => FivePackedReplay.Through1064.caps1063
  | _ => ⟨0, 0⟩

private theorem Through1064Agreement (i : ℕ) (lower : 1062 ≤ i) (upper : i < 1064) :
    FivePackedReplay.Through1064.observe i = (Through1064Caps i).check := by
  have whereAt : i = 1062 ∨ i = 1063 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1064Segment : ObservedSegment Through1064Caps 1062 1064 FivePackedReplay.Through1064.initial FivePackedReplay.Through1064.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1064.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1064.replay Through1064Agreement

private noncomputable def Through1066Caps : ℕ → Limits
  | 1064 => FivePackedReplay.Through1066.caps1064
  | 1065 => FivePackedReplay.Through1066.caps1065
  | _ => ⟨0, 0⟩

private theorem Through1066Agreement (i : ℕ) (lower : 1064 ≤ i) (upper : i < 1066) :
    FivePackedReplay.Through1066.observe i = (Through1066Caps i).check := by
  have whereAt : i = 1064 ∨ i = 1065 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1066Segment : ObservedSegment Through1066Caps 1064 1066 FivePackedReplay.Through1066.initial FivePackedReplay.Through1066.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1066.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1066.replay Through1066Agreement

private noncomputable def Through1068Caps : ℕ → Limits
  | 1066 => FivePackedReplay.Through1068.caps1066
  | 1067 => FivePackedReplay.Through1068.caps1067
  | _ => ⟨0, 0⟩

private theorem Through1068Agreement (i : ℕ) (lower : 1066 ≤ i) (upper : i < 1068) :
    FivePackedReplay.Through1068.observe i = (Through1068Caps i).check := by
  have whereAt : i = 1066 ∨ i = 1067 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1068Segment : ObservedSegment Through1068Caps 1066 1068 FivePackedReplay.Through1068.initial FivePackedReplay.Through1068.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1068.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1068.replay Through1068Agreement

private noncomputable def Through1070Caps : ℕ → Limits
  | 1068 => FivePackedReplay.Through1070.caps1068
  | 1069 => FivePackedReplay.Through1070.caps1069
  | _ => ⟨0, 0⟩

private theorem Through1070Agreement (i : ℕ) (lower : 1068 ≤ i) (upper : i < 1070) :
    FivePackedReplay.Through1070.observe i = (Through1070Caps i).check := by
  have whereAt : i = 1068 ∨ i = 1069 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1070Segment : ObservedSegment Through1070Caps 1068 1070 FivePackedReplay.Through1070.initial FivePackedReplay.Through1070.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1070.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1070.replay Through1070Agreement

private noncomputable def Through1072Caps : ℕ → Limits
  | 1070 => FivePackedReplay.Through1072.caps1070
  | 1071 => FivePackedReplay.Through1072.caps1071
  | _ => ⟨0, 0⟩

private theorem Through1072Agreement (i : ℕ) (lower : 1070 ≤ i) (upper : i < 1072) :
    FivePackedReplay.Through1072.observe i = (Through1072Caps i).check := by
  have whereAt : i = 1070 ∨ i = 1071 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1072Segment : ObservedSegment Through1072Caps 1070 1072 FivePackedReplay.Through1072.initial FivePackedReplay.Through1072.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1072.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1072.replay Through1072Agreement

private noncomputable def Through1074Caps : ℕ → Limits
  | 1072 => FivePackedReplay.Through1074.caps1072
  | 1073 => FivePackedReplay.Through1074.caps1073
  | _ => ⟨0, 0⟩

private theorem Through1074Agreement (i : ℕ) (lower : 1072 ≤ i) (upper : i < 1074) :
    FivePackedReplay.Through1074.observe i = (Through1074Caps i).check := by
  have whereAt : i = 1072 ∨ i = 1073 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1074Segment : ObservedSegment Through1074Caps 1072 1074 FivePackedReplay.Through1074.initial FivePackedReplay.Through1074.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1074.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1074.replay Through1074Agreement

private noncomputable def Through1076Caps : ℕ → Limits
  | 1074 => FivePackedReplay.Through1076.caps1074
  | 1075 => FivePackedReplay.Through1076.caps1075
  | _ => ⟨0, 0⟩

private theorem Through1076Agreement (i : ℕ) (lower : 1074 ≤ i) (upper : i < 1076) :
    FivePackedReplay.Through1076.observe i = (Through1076Caps i).check := by
  have whereAt : i = 1074 ∨ i = 1075 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1076Segment : ObservedSegment Through1076Caps 1074 1076 FivePackedReplay.Through1076.initial FivePackedReplay.Through1076.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1076.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1076.replay Through1076Agreement

private noncomputable def Through1078Caps : ℕ → Limits
  | 1076 => FivePackedReplay.Through1078.caps1076
  | 1077 => FivePackedReplay.Through1078.caps1077
  | _ => ⟨0, 0⟩

private theorem Through1078Agreement (i : ℕ) (lower : 1076 ≤ i) (upper : i < 1078) :
    FivePackedReplay.Through1078.observe i = (Through1078Caps i).check := by
  have whereAt : i = 1076 ∨ i = 1077 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1078Segment : ObservedSegment Through1078Caps 1076 1078 FivePackedReplay.Through1078.initial FivePackedReplay.Through1078.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1078.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1078.replay Through1078Agreement

private noncomputable def Through1080Caps : ℕ → Limits
  | 1078 => FivePackedReplay.Through1080.caps1078
  | 1079 => FivePackedReplay.Through1080.caps1079
  | _ => ⟨0, 0⟩

private theorem Through1080Agreement (i : ℕ) (lower : 1078 ≤ i) (upper : i < 1080) :
    FivePackedReplay.Through1080.observe i = (Through1080Caps i).check := by
  have whereAt : i = 1078 ∨ i = 1079 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1080Segment : ObservedSegment Through1080Caps 1078 1080 FivePackedReplay.Through1080.initial FivePackedReplay.Through1080.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1080.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1080.replay Through1080Agreement

private noncomputable def Through1082Caps : ℕ → Limits
  | 1080 => FivePackedReplay.Through1082.caps1080
  | 1081 => FivePackedReplay.Through1082.caps1081
  | _ => ⟨0, 0⟩

private theorem Through1082Agreement (i : ℕ) (lower : 1080 ≤ i) (upper : i < 1082) :
    FivePackedReplay.Through1082.observe i = (Through1082Caps i).check := by
  have whereAt : i = 1080 ∨ i = 1081 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1082Segment : ObservedSegment Through1082Caps 1080 1082 FivePackedReplay.Through1082.initial FivePackedReplay.Through1082.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1082.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1082.replay Through1082Agreement

private noncomputable def Through1084Caps : ℕ → Limits
  | 1082 => FivePackedReplay.Through1084.caps1082
  | 1083 => FivePackedReplay.Through1084.caps1083
  | _ => ⟨0, 0⟩

private theorem Through1084Agreement (i : ℕ) (lower : 1082 ≤ i) (upper : i < 1084) :
    FivePackedReplay.Through1084.observe i = (Through1084Caps i).check := by
  have whereAt : i = 1082 ∨ i = 1083 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1084Segment : ObservedSegment Through1084Caps 1082 1084 FivePackedReplay.Through1084.initial FivePackedReplay.Through1084.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1084.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1084.replay Through1084Agreement

private noncomputable def Through1086Caps : ℕ → Limits
  | 1084 => FivePackedReplay.Through1086.caps1084
  | 1085 => FivePackedReplay.Through1086.caps1085
  | _ => ⟨0, 0⟩

private theorem Through1086Agreement (i : ℕ) (lower : 1084 ≤ i) (upper : i < 1086) :
    FivePackedReplay.Through1086.observe i = (Through1086Caps i).check := by
  have whereAt : i = 1084 ∨ i = 1085 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1086Segment : ObservedSegment Through1086Caps 1084 1086 FivePackedReplay.Through1086.initial FivePackedReplay.Through1086.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1086.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1086.replay Through1086Agreement

private noncomputable def Through1088Caps : ℕ → Limits
  | 1086 => FivePackedReplay.Through1088.caps1086
  | 1087 => FivePackedReplay.Through1088.caps1087
  | _ => ⟨0, 0⟩

private theorem Through1088Agreement (i : ℕ) (lower : 1086 ≤ i) (upper : i < 1088) :
    FivePackedReplay.Through1088.observe i = (Through1088Caps i).check := by
  have whereAt : i = 1086 ∨ i = 1087 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1088Segment : ObservedSegment Through1088Caps 1086 1088 FivePackedReplay.Through1088.initial FivePackedReplay.Through1088.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1088.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1088.replay Through1088Agreement

private noncomputable def Through1090Caps : ℕ → Limits
  | 1088 => FivePackedReplay.Through1090.caps1088
  | 1089 => FivePackedReplay.Through1090.caps1089
  | _ => ⟨0, 0⟩

private theorem Through1090Agreement (i : ℕ) (lower : 1088 ≤ i) (upper : i < 1090) :
    FivePackedReplay.Through1090.observe i = (Through1090Caps i).check := by
  have whereAt : i = 1088 ∨ i = 1089 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1090Segment : ObservedSegment Through1090Caps 1088 1090 FivePackedReplay.Through1090.initial FivePackedReplay.Through1090.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1090.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1090.replay Through1090Agreement

private noncomputable def Through1092Caps : ℕ → Limits
  | 1090 => FivePackedReplay.Through1092.caps1090
  | 1091 => FivePackedReplay.Through1092.caps1091
  | _ => ⟨0, 0⟩

private theorem Through1092Agreement (i : ℕ) (lower : 1090 ≤ i) (upper : i < 1092) :
    FivePackedReplay.Through1092.observe i = (Through1092Caps i).check := by
  have whereAt : i = 1090 ∨ i = 1091 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1092Segment : ObservedSegment Through1092Caps 1090 1092 FivePackedReplay.Through1092.initial FivePackedReplay.Through1092.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1092.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1092.replay Through1092Agreement

private noncomputable def Through1094Caps : ℕ → Limits
  | 1092 => FivePackedReplay.Through1094.caps1092
  | 1093 => FivePackedReplay.Through1094.caps1093
  | _ => ⟨0, 0⟩

private theorem Through1094Agreement (i : ℕ) (lower : 1092 ≤ i) (upper : i < 1094) :
    FivePackedReplay.Through1094.observe i = (Through1094Caps i).check := by
  have whereAt : i = 1092 ∨ i = 1093 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1094Segment : ObservedSegment Through1094Caps 1092 1094 FivePackedReplay.Through1094.initial FivePackedReplay.Through1094.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1094.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1094.replay Through1094Agreement

private noncomputable def Through1096Caps : ℕ → Limits
  | 1094 => FivePackedReplay.Through1096.caps1094
  | 1095 => FivePackedReplay.Through1096.caps1095
  | _ => ⟨0, 0⟩

private theorem Through1096Agreement (i : ℕ) (lower : 1094 ≤ i) (upper : i < 1096) :
    FivePackedReplay.Through1096.observe i = (Through1096Caps i).check := by
  have whereAt : i = 1094 ∨ i = 1095 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1096Segment : ObservedSegment Through1096Caps 1094 1096 FivePackedReplay.Through1096.initial FivePackedReplay.Through1096.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1096.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1096.replay Through1096Agreement

private noncomputable def Through1098Caps : ℕ → Limits
  | 1096 => FivePackedReplay.Through1098.caps1096
  | 1097 => FivePackedReplay.Through1098.caps1097
  | _ => ⟨0, 0⟩

private theorem Through1098Agreement (i : ℕ) (lower : 1096 ≤ i) (upper : i < 1098) :
    FivePackedReplay.Through1098.observe i = (Through1098Caps i).check := by
  have whereAt : i = 1096 ∨ i = 1097 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1098Segment : ObservedSegment Through1098Caps 1096 1098 FivePackedReplay.Through1098.initial FivePackedReplay.Through1098.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1098.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1098.replay Through1098Agreement

private noncomputable def Through1100Caps : ℕ → Limits
  | 1098 => FivePackedReplay.Through1100.caps1098
  | 1099 => FivePackedReplay.Through1100.caps1099
  | _ => ⟨0, 0⟩

private theorem Through1100Agreement (i : ℕ) (lower : 1098 ≤ i) (upper : i < 1100) :
    FivePackedReplay.Through1100.observe i = (Through1100Caps i).check := by
  have whereAt : i = 1098 ∨ i = 1099 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1100Segment : ObservedSegment Through1100Caps 1098 1100 FivePackedReplay.Through1100.initial FivePackedReplay.Through1100.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1100.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1100.replay Through1100Agreement

private noncomputable def Through1102Caps : ℕ → Limits
  | 1100 => FivePackedReplay.Through1102.caps1100
  | 1101 => FivePackedReplay.Through1102.caps1101
  | _ => ⟨0, 0⟩

private theorem Through1102Agreement (i : ℕ) (lower : 1100 ≤ i) (upper : i < 1102) :
    FivePackedReplay.Through1102.observe i = (Through1102Caps i).check := by
  have whereAt : i = 1100 ∨ i = 1101 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1102Segment : ObservedSegment Through1102Caps 1100 1102 FivePackedReplay.Through1102.initial FivePackedReplay.Through1102.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1102.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1102.replay Through1102Agreement

private noncomputable def Through1104Caps : ℕ → Limits
  | 1102 => FivePackedReplay.Through1104.caps1102
  | 1103 => FivePackedReplay.Through1104.caps1103
  | _ => ⟨0, 0⟩

private theorem Through1104Agreement (i : ℕ) (lower : 1102 ≤ i) (upper : i < 1104) :
    FivePackedReplay.Through1104.observe i = (Through1104Caps i).check := by
  have whereAt : i = 1102 ∨ i = 1103 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1104Segment : ObservedSegment Through1104Caps 1102 1104 FivePackedReplay.Through1104.initial FivePackedReplay.Through1104.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1104.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1104.replay Through1104Agreement

private noncomputable def Through1106Caps : ℕ → Limits
  | 1104 => FivePackedReplay.Through1106.caps1104
  | 1105 => FivePackedReplay.Through1106.caps1105
  | _ => ⟨0, 0⟩

private theorem Through1106Agreement (i : ℕ) (lower : 1104 ≤ i) (upper : i < 1106) :
    FivePackedReplay.Through1106.observe i = (Through1106Caps i).check := by
  have whereAt : i = 1104 ∨ i = 1105 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1106Segment : ObservedSegment Through1106Caps 1104 1106 FivePackedReplay.Through1106.initial FivePackedReplay.Through1106.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1106.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1106.replay Through1106Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1082 (splitLimits 1070 (splitLimits 1064 (splitLimits 1060 Through1060Caps (splitLimits 1062 Through1062Caps Through1064Caps)) (splitLimits 1066 Through1066Caps (splitLimits 1068 Through1068Caps Through1070Caps))) (splitLimits 1076 (splitLimits 1072 Through1072Caps (splitLimits 1074 Through1074Caps Through1076Caps)) (splitLimits 1078 Through1078Caps (splitLimits 1080 Through1080Caps Through1082Caps)))) (splitLimits 1094 (splitLimits 1088 (splitLimits 1084 Through1084Caps (splitLimits 1086 Through1086Caps Through1088Caps)) (splitLimits 1090 Through1090Caps (splitLimits 1092 Through1092Caps Through1094Caps))) (splitLimits 1100 (splitLimits 1096 Through1096Caps (splitLimits 1098 Through1098Caps Through1100Caps)) (splitLimits 1102 Through1102Caps (splitLimits 1104 Through1104Caps Through1106Caps)))))

theorem segment : ObservedSegment limits 1058 1106
    FivePackedReplay.Through1060.initial FivePackedReplay.Through1106.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1060Segment (ObservedSegment.join Through1062Segment Through1064Segment)) (ObservedSegment.join Through1066Segment (ObservedSegment.join Through1068Segment Through1070Segment))) (ObservedSegment.join (ObservedSegment.join Through1072Segment (ObservedSegment.join Through1074Segment Through1076Segment)) (ObservedSegment.join Through1078Segment (ObservedSegment.join Through1080Segment Through1082Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1084Segment (ObservedSegment.join Through1086Segment Through1088Segment)) (ObservedSegment.join Through1090Segment (ObservedSegment.join Through1092Segment Through1094Segment))) (ObservedSegment.join (ObservedSegment.join Through1096Segment (ObservedSegment.join Through1098Segment Through1100Segment)) (ObservedSegment.join Through1102Segment (ObservedSegment.join Through1104Segment Through1106Segment)))))

end FiveObservedChunk1106
