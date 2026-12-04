import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1108
import Through1110
import Through1112
import Through1114
import Through1116
import Through1118
import Through1120
import Through1122
import Through1124
import Through1126
import Through1128
import Through1130
import Through1132
import Through1134
import Through1136
import Through1138
import Through1140
import Through1142
import Through1144
import Through1146
import Through1148
import Through1150
import Through1152
import Through1154
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1154

private noncomputable def Through1108Caps : ℕ → Limits
  | 1106 => FivePackedReplay.Through1108.caps1106
  | 1107 => FivePackedReplay.Through1108.caps1107
  | _ => ⟨0, 0⟩

private theorem Through1108Agreement (i : ℕ) (lower : 1106 ≤ i) (upper : i < 1108) :
    FivePackedReplay.Through1108.observe i = (Through1108Caps i).check := by
  have whereAt : i = 1106 ∨ i = 1107 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1108Segment : ObservedSegment Through1108Caps 1106 1108 FivePackedReplay.Through1108.initial FivePackedReplay.Through1108.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1108.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1108.replay Through1108Agreement

private noncomputable def Through1110Caps : ℕ → Limits
  | 1108 => FivePackedReplay.Through1110.caps1108
  | 1109 => FivePackedReplay.Through1110.caps1109
  | _ => ⟨0, 0⟩

private theorem Through1110Agreement (i : ℕ) (lower : 1108 ≤ i) (upper : i < 1110) :
    FivePackedReplay.Through1110.observe i = (Through1110Caps i).check := by
  have whereAt : i = 1108 ∨ i = 1109 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1110Segment : ObservedSegment Through1110Caps 1108 1110 FivePackedReplay.Through1110.initial FivePackedReplay.Through1110.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1110.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1110.replay Through1110Agreement

private noncomputable def Through1112Caps : ℕ → Limits
  | 1110 => FivePackedReplay.Through1112.caps1110
  | 1111 => FivePackedReplay.Through1112.caps1111
  | _ => ⟨0, 0⟩

private theorem Through1112Agreement (i : ℕ) (lower : 1110 ≤ i) (upper : i < 1112) :
    FivePackedReplay.Through1112.observe i = (Through1112Caps i).check := by
  have whereAt : i = 1110 ∨ i = 1111 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1112Segment : ObservedSegment Through1112Caps 1110 1112 FivePackedReplay.Through1112.initial FivePackedReplay.Through1112.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1112.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1112.replay Through1112Agreement

private noncomputable def Through1114Caps : ℕ → Limits
  | 1112 => FivePackedReplay.Through1114.caps1112
  | 1113 => FivePackedReplay.Through1114.caps1113
  | _ => ⟨0, 0⟩

private theorem Through1114Agreement (i : ℕ) (lower : 1112 ≤ i) (upper : i < 1114) :
    FivePackedReplay.Through1114.observe i = (Through1114Caps i).check := by
  have whereAt : i = 1112 ∨ i = 1113 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1114Segment : ObservedSegment Through1114Caps 1112 1114 FivePackedReplay.Through1114.initial FivePackedReplay.Through1114.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1114.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1114.replay Through1114Agreement

private noncomputable def Through1116Caps : ℕ → Limits
  | 1114 => FivePackedReplay.Through1116.caps1114
  | 1115 => FivePackedReplay.Through1116.caps1115
  | _ => ⟨0, 0⟩

private theorem Through1116Agreement (i : ℕ) (lower : 1114 ≤ i) (upper : i < 1116) :
    FivePackedReplay.Through1116.observe i = (Through1116Caps i).check := by
  have whereAt : i = 1114 ∨ i = 1115 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1116Segment : ObservedSegment Through1116Caps 1114 1116 FivePackedReplay.Through1116.initial FivePackedReplay.Through1116.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1116.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1116.replay Through1116Agreement

private noncomputable def Through1118Caps : ℕ → Limits
  | 1116 => FivePackedReplay.Through1118.caps1116
  | 1117 => FivePackedReplay.Through1118.caps1117
  | _ => ⟨0, 0⟩

private theorem Through1118Agreement (i : ℕ) (lower : 1116 ≤ i) (upper : i < 1118) :
    FivePackedReplay.Through1118.observe i = (Through1118Caps i).check := by
  have whereAt : i = 1116 ∨ i = 1117 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1118Segment : ObservedSegment Through1118Caps 1116 1118 FivePackedReplay.Through1118.initial FivePackedReplay.Through1118.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1118.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1118.replay Through1118Agreement

private noncomputable def Through1120Caps : ℕ → Limits
  | 1118 => FivePackedReplay.Through1120.caps1118
  | 1119 => FivePackedReplay.Through1120.caps1119
  | _ => ⟨0, 0⟩

private theorem Through1120Agreement (i : ℕ) (lower : 1118 ≤ i) (upper : i < 1120) :
    FivePackedReplay.Through1120.observe i = (Through1120Caps i).check := by
  have whereAt : i = 1118 ∨ i = 1119 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1120Segment : ObservedSegment Through1120Caps 1118 1120 FivePackedReplay.Through1120.initial FivePackedReplay.Through1120.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1120.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1120.replay Through1120Agreement

private noncomputable def Through1122Caps : ℕ → Limits
  | 1120 => FivePackedReplay.Through1122.caps1120
  | 1121 => FivePackedReplay.Through1122.caps1121
  | _ => ⟨0, 0⟩

private theorem Through1122Agreement (i : ℕ) (lower : 1120 ≤ i) (upper : i < 1122) :
    FivePackedReplay.Through1122.observe i = (Through1122Caps i).check := by
  have whereAt : i = 1120 ∨ i = 1121 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1122Segment : ObservedSegment Through1122Caps 1120 1122 FivePackedReplay.Through1122.initial FivePackedReplay.Through1122.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1122.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1122.replay Through1122Agreement

private noncomputable def Through1124Caps : ℕ → Limits
  | 1122 => FivePackedReplay.Through1124.caps1122
  | 1123 => FivePackedReplay.Through1124.caps1123
  | _ => ⟨0, 0⟩

private theorem Through1124Agreement (i : ℕ) (lower : 1122 ≤ i) (upper : i < 1124) :
    FivePackedReplay.Through1124.observe i = (Through1124Caps i).check := by
  have whereAt : i = 1122 ∨ i = 1123 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1124Segment : ObservedSegment Through1124Caps 1122 1124 FivePackedReplay.Through1124.initial FivePackedReplay.Through1124.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1124.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1124.replay Through1124Agreement

private noncomputable def Through1126Caps : ℕ → Limits
  | 1124 => FivePackedReplay.Through1126.caps1124
  | 1125 => FivePackedReplay.Through1126.caps1125
  | _ => ⟨0, 0⟩

private theorem Through1126Agreement (i : ℕ) (lower : 1124 ≤ i) (upper : i < 1126) :
    FivePackedReplay.Through1126.observe i = (Through1126Caps i).check := by
  have whereAt : i = 1124 ∨ i = 1125 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1126Segment : ObservedSegment Through1126Caps 1124 1126 FivePackedReplay.Through1126.initial FivePackedReplay.Through1126.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1126.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1126.replay Through1126Agreement

private noncomputable def Through1128Caps : ℕ → Limits
  | 1126 => FivePackedReplay.Through1128.caps1126
  | 1127 => FivePackedReplay.Through1128.caps1127
  | _ => ⟨0, 0⟩

private theorem Through1128Agreement (i : ℕ) (lower : 1126 ≤ i) (upper : i < 1128) :
    FivePackedReplay.Through1128.observe i = (Through1128Caps i).check := by
  have whereAt : i = 1126 ∨ i = 1127 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1128Segment : ObservedSegment Through1128Caps 1126 1128 FivePackedReplay.Through1128.initial FivePackedReplay.Through1128.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1128.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1128.replay Through1128Agreement

private noncomputable def Through1130Caps : ℕ → Limits
  | 1128 => FivePackedReplay.Through1130.caps1128
  | 1129 => FivePackedReplay.Through1130.caps1129
  | _ => ⟨0, 0⟩

private theorem Through1130Agreement (i : ℕ) (lower : 1128 ≤ i) (upper : i < 1130) :
    FivePackedReplay.Through1130.observe i = (Through1130Caps i).check := by
  have whereAt : i = 1128 ∨ i = 1129 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1130Segment : ObservedSegment Through1130Caps 1128 1130 FivePackedReplay.Through1130.initial FivePackedReplay.Through1130.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1130.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1130.replay Through1130Agreement

private noncomputable def Through1132Caps : ℕ → Limits
  | 1130 => FivePackedReplay.Through1132.caps1130
  | 1131 => FivePackedReplay.Through1132.caps1131
  | _ => ⟨0, 0⟩

private theorem Through1132Agreement (i : ℕ) (lower : 1130 ≤ i) (upper : i < 1132) :
    FivePackedReplay.Through1132.observe i = (Through1132Caps i).check := by
  have whereAt : i = 1130 ∨ i = 1131 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1132Segment : ObservedSegment Through1132Caps 1130 1132 FivePackedReplay.Through1132.initial FivePackedReplay.Through1132.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1132.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1132.replay Through1132Agreement

private noncomputable def Through1134Caps : ℕ → Limits
  | 1132 => FivePackedReplay.Through1134.caps1132
  | 1133 => FivePackedReplay.Through1134.caps1133
  | _ => ⟨0, 0⟩

private theorem Through1134Agreement (i : ℕ) (lower : 1132 ≤ i) (upper : i < 1134) :
    FivePackedReplay.Through1134.observe i = (Through1134Caps i).check := by
  have whereAt : i = 1132 ∨ i = 1133 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1134Segment : ObservedSegment Through1134Caps 1132 1134 FivePackedReplay.Through1134.initial FivePackedReplay.Through1134.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1134.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1134.replay Through1134Agreement

private noncomputable def Through1136Caps : ℕ → Limits
  | 1134 => FivePackedReplay.Through1136.caps1134
  | 1135 => FivePackedReplay.Through1136.caps1135
  | _ => ⟨0, 0⟩

private theorem Through1136Agreement (i : ℕ) (lower : 1134 ≤ i) (upper : i < 1136) :
    FivePackedReplay.Through1136.observe i = (Through1136Caps i).check := by
  have whereAt : i = 1134 ∨ i = 1135 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1136Segment : ObservedSegment Through1136Caps 1134 1136 FivePackedReplay.Through1136.initial FivePackedReplay.Through1136.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1136.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1136.replay Through1136Agreement

private noncomputable def Through1138Caps : ℕ → Limits
  | 1136 => FivePackedReplay.Through1138.caps1136
  | 1137 => FivePackedReplay.Through1138.caps1137
  | _ => ⟨0, 0⟩

private theorem Through1138Agreement (i : ℕ) (lower : 1136 ≤ i) (upper : i < 1138) :
    FivePackedReplay.Through1138.observe i = (Through1138Caps i).check := by
  have whereAt : i = 1136 ∨ i = 1137 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1138Segment : ObservedSegment Through1138Caps 1136 1138 FivePackedReplay.Through1138.initial FivePackedReplay.Through1138.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1138.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1138.replay Through1138Agreement

private noncomputable def Through1140Caps : ℕ → Limits
  | 1138 => FivePackedReplay.Through1140.caps1138
  | 1139 => FivePackedReplay.Through1140.caps1139
  | _ => ⟨0, 0⟩

private theorem Through1140Agreement (i : ℕ) (lower : 1138 ≤ i) (upper : i < 1140) :
    FivePackedReplay.Through1140.observe i = (Through1140Caps i).check := by
  have whereAt : i = 1138 ∨ i = 1139 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1140Segment : ObservedSegment Through1140Caps 1138 1140 FivePackedReplay.Through1140.initial FivePackedReplay.Through1140.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1140.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1140.replay Through1140Agreement

private noncomputable def Through1142Caps : ℕ → Limits
  | 1140 => FivePackedReplay.Through1142.caps1140
  | 1141 => FivePackedReplay.Through1142.caps1141
  | _ => ⟨0, 0⟩

private theorem Through1142Agreement (i : ℕ) (lower : 1140 ≤ i) (upper : i < 1142) :
    FivePackedReplay.Through1142.observe i = (Through1142Caps i).check := by
  have whereAt : i = 1140 ∨ i = 1141 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1142Segment : ObservedSegment Through1142Caps 1140 1142 FivePackedReplay.Through1142.initial FivePackedReplay.Through1142.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1142.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1142.replay Through1142Agreement

private noncomputable def Through1144Caps : ℕ → Limits
  | 1142 => FivePackedReplay.Through1144.caps1142
  | 1143 => FivePackedReplay.Through1144.caps1143
  | _ => ⟨0, 0⟩

private theorem Through1144Agreement (i : ℕ) (lower : 1142 ≤ i) (upper : i < 1144) :
    FivePackedReplay.Through1144.observe i = (Through1144Caps i).check := by
  have whereAt : i = 1142 ∨ i = 1143 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1144Segment : ObservedSegment Through1144Caps 1142 1144 FivePackedReplay.Through1144.initial FivePackedReplay.Through1144.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1144.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1144.replay Through1144Agreement

private noncomputable def Through1146Caps : ℕ → Limits
  | 1144 => FivePackedReplay.Through1146.caps1144
  | 1145 => FivePackedReplay.Through1146.caps1145
  | _ => ⟨0, 0⟩

private theorem Through1146Agreement (i : ℕ) (lower : 1144 ≤ i) (upper : i < 1146) :
    FivePackedReplay.Through1146.observe i = (Through1146Caps i).check := by
  have whereAt : i = 1144 ∨ i = 1145 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1146Segment : ObservedSegment Through1146Caps 1144 1146 FivePackedReplay.Through1146.initial FivePackedReplay.Through1146.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1146.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1146.replay Through1146Agreement

private noncomputable def Through1148Caps : ℕ → Limits
  | 1146 => FivePackedReplay.Through1148.caps1146
  | 1147 => FivePackedReplay.Through1148.caps1147
  | _ => ⟨0, 0⟩

private theorem Through1148Agreement (i : ℕ) (lower : 1146 ≤ i) (upper : i < 1148) :
    FivePackedReplay.Through1148.observe i = (Through1148Caps i).check := by
  have whereAt : i = 1146 ∨ i = 1147 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1148Segment : ObservedSegment Through1148Caps 1146 1148 FivePackedReplay.Through1148.initial FivePackedReplay.Through1148.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1148.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1148.replay Through1148Agreement

private noncomputable def Through1150Caps : ℕ → Limits
  | 1148 => FivePackedReplay.Through1150.caps1148
  | 1149 => FivePackedReplay.Through1150.caps1149
  | _ => ⟨0, 0⟩

private theorem Through1150Agreement (i : ℕ) (lower : 1148 ≤ i) (upper : i < 1150) :
    FivePackedReplay.Through1150.observe i = (Through1150Caps i).check := by
  have whereAt : i = 1148 ∨ i = 1149 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1150Segment : ObservedSegment Through1150Caps 1148 1150 FivePackedReplay.Through1150.initial FivePackedReplay.Through1150.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1150.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1150.replay Through1150Agreement

private noncomputable def Through1152Caps : ℕ → Limits
  | 1150 => FivePackedReplay.Through1152.caps1150
  | 1151 => FivePackedReplay.Through1152.caps1151
  | _ => ⟨0, 0⟩

private theorem Through1152Agreement (i : ℕ) (lower : 1150 ≤ i) (upper : i < 1152) :
    FivePackedReplay.Through1152.observe i = (Through1152Caps i).check := by
  have whereAt : i = 1150 ∨ i = 1151 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1152Segment : ObservedSegment Through1152Caps 1150 1152 FivePackedReplay.Through1152.initial FivePackedReplay.Through1152.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1152.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1152.replay Through1152Agreement

private noncomputable def Through1154Caps : ℕ → Limits
  | 1152 => FivePackedReplay.Through1154.caps1152
  | 1153 => FivePackedReplay.Through1154.caps1153
  | _ => ⟨0, 0⟩

private theorem Through1154Agreement (i : ℕ) (lower : 1152 ≤ i) (upper : i < 1154) :
    FivePackedReplay.Through1154.observe i = (Through1154Caps i).check := by
  have whereAt : i = 1152 ∨ i = 1153 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1154Segment : ObservedSegment Through1154Caps 1152 1154 FivePackedReplay.Through1154.initial FivePackedReplay.Through1154.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1154.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1154.replay Through1154Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1130 (splitLimits 1118 (splitLimits 1112 (splitLimits 1108 Through1108Caps (splitLimits 1110 Through1110Caps Through1112Caps)) (splitLimits 1114 Through1114Caps (splitLimits 1116 Through1116Caps Through1118Caps))) (splitLimits 1124 (splitLimits 1120 Through1120Caps (splitLimits 1122 Through1122Caps Through1124Caps)) (splitLimits 1126 Through1126Caps (splitLimits 1128 Through1128Caps Through1130Caps)))) (splitLimits 1142 (splitLimits 1136 (splitLimits 1132 Through1132Caps (splitLimits 1134 Through1134Caps Through1136Caps)) (splitLimits 1138 Through1138Caps (splitLimits 1140 Through1140Caps Through1142Caps))) (splitLimits 1148 (splitLimits 1144 Through1144Caps (splitLimits 1146 Through1146Caps Through1148Caps)) (splitLimits 1150 Through1150Caps (splitLimits 1152 Through1152Caps Through1154Caps)))))

theorem segment : ObservedSegment limits 1106 1154
    FivePackedReplay.Through1108.initial FivePackedReplay.Through1154.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1108Segment (ObservedSegment.join Through1110Segment Through1112Segment)) (ObservedSegment.join Through1114Segment (ObservedSegment.join Through1116Segment Through1118Segment))) (ObservedSegment.join (ObservedSegment.join Through1120Segment (ObservedSegment.join Through1122Segment Through1124Segment)) (ObservedSegment.join Through1126Segment (ObservedSegment.join Through1128Segment Through1130Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1132Segment (ObservedSegment.join Through1134Segment Through1136Segment)) (ObservedSegment.join Through1138Segment (ObservedSegment.join Through1140Segment Through1142Segment))) (ObservedSegment.join (ObservedSegment.join Through1144Segment (ObservedSegment.join Through1146Segment Through1148Segment)) (ObservedSegment.join Through1150Segment (ObservedSegment.join Through1152Segment Through1154Segment)))))

end FiveObservedChunk1154
