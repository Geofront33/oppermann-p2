import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1156
import Through1158
import Through1160
import Through1162
import Through1164
import Through1166
import Through1168
import Through1170
import Through1172
import Through1174
import Through1176
import Through1178
import Through1180
import Through1182
import Through1184
import Through1186
import Through1188
import Through1190
import Through1192
import Through1194
import Through1196
import Through1198
import Through1200
import Through1202
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1202

private noncomputable def Through1156Caps : ℕ → Limits
  | 1154 => FivePackedReplay.Through1156.caps1154
  | 1155 => FivePackedReplay.Through1156.caps1155
  | _ => ⟨0, 0⟩

private theorem Through1156Agreement (i : ℕ) (lower : 1154 ≤ i) (upper : i < 1156) :
    FivePackedReplay.Through1156.observe i = (Through1156Caps i).check := by
  have whereAt : i = 1154 ∨ i = 1155 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1156Segment : ObservedSegment Through1156Caps 1154 1156 FivePackedReplay.Through1156.initial FivePackedReplay.Through1156.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1156.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1156.replay Through1156Agreement

private noncomputable def Through1158Caps : ℕ → Limits
  | 1156 => FivePackedReplay.Through1158.caps1156
  | 1157 => FivePackedReplay.Through1158.caps1157
  | _ => ⟨0, 0⟩

private theorem Through1158Agreement (i : ℕ) (lower : 1156 ≤ i) (upper : i < 1158) :
    FivePackedReplay.Through1158.observe i = (Through1158Caps i).check := by
  have whereAt : i = 1156 ∨ i = 1157 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1158Segment : ObservedSegment Through1158Caps 1156 1158 FivePackedReplay.Through1158.initial FivePackedReplay.Through1158.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1158.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1158.replay Through1158Agreement

private noncomputable def Through1160Caps : ℕ → Limits
  | 1158 => FivePackedReplay.Through1160.caps1158
  | 1159 => FivePackedReplay.Through1160.caps1159
  | _ => ⟨0, 0⟩

private theorem Through1160Agreement (i : ℕ) (lower : 1158 ≤ i) (upper : i < 1160) :
    FivePackedReplay.Through1160.observe i = (Through1160Caps i).check := by
  have whereAt : i = 1158 ∨ i = 1159 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1160Segment : ObservedSegment Through1160Caps 1158 1160 FivePackedReplay.Through1160.initial FivePackedReplay.Through1160.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1160.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1160.replay Through1160Agreement

private noncomputable def Through1162Caps : ℕ → Limits
  | 1160 => FivePackedReplay.Through1162.caps1160
  | 1161 => FivePackedReplay.Through1162.caps1161
  | _ => ⟨0, 0⟩

private theorem Through1162Agreement (i : ℕ) (lower : 1160 ≤ i) (upper : i < 1162) :
    FivePackedReplay.Through1162.observe i = (Through1162Caps i).check := by
  have whereAt : i = 1160 ∨ i = 1161 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1162Segment : ObservedSegment Through1162Caps 1160 1162 FivePackedReplay.Through1162.initial FivePackedReplay.Through1162.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1162.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1162.replay Through1162Agreement

private noncomputable def Through1164Caps : ℕ → Limits
  | 1162 => FivePackedReplay.Through1164.caps1162
  | 1163 => FivePackedReplay.Through1164.caps1163
  | _ => ⟨0, 0⟩

private theorem Through1164Agreement (i : ℕ) (lower : 1162 ≤ i) (upper : i < 1164) :
    FivePackedReplay.Through1164.observe i = (Through1164Caps i).check := by
  have whereAt : i = 1162 ∨ i = 1163 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1164Segment : ObservedSegment Through1164Caps 1162 1164 FivePackedReplay.Through1164.initial FivePackedReplay.Through1164.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1164.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1164.replay Through1164Agreement

private noncomputable def Through1166Caps : ℕ → Limits
  | 1164 => FivePackedReplay.Through1166.caps1164
  | 1165 => FivePackedReplay.Through1166.caps1165
  | _ => ⟨0, 0⟩

private theorem Through1166Agreement (i : ℕ) (lower : 1164 ≤ i) (upper : i < 1166) :
    FivePackedReplay.Through1166.observe i = (Through1166Caps i).check := by
  have whereAt : i = 1164 ∨ i = 1165 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1166Segment : ObservedSegment Through1166Caps 1164 1166 FivePackedReplay.Through1166.initial FivePackedReplay.Through1166.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1166.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1166.replay Through1166Agreement

private noncomputable def Through1168Caps : ℕ → Limits
  | 1166 => FivePackedReplay.Through1168.caps1166
  | 1167 => FivePackedReplay.Through1168.caps1167
  | _ => ⟨0, 0⟩

private theorem Through1168Agreement (i : ℕ) (lower : 1166 ≤ i) (upper : i < 1168) :
    FivePackedReplay.Through1168.observe i = (Through1168Caps i).check := by
  have whereAt : i = 1166 ∨ i = 1167 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1168Segment : ObservedSegment Through1168Caps 1166 1168 FivePackedReplay.Through1168.initial FivePackedReplay.Through1168.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1168.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1168.replay Through1168Agreement

private noncomputable def Through1170Caps : ℕ → Limits
  | 1168 => FivePackedReplay.Through1170.caps1168
  | 1169 => FivePackedReplay.Through1170.caps1169
  | _ => ⟨0, 0⟩

private theorem Through1170Agreement (i : ℕ) (lower : 1168 ≤ i) (upper : i < 1170) :
    FivePackedReplay.Through1170.observe i = (Through1170Caps i).check := by
  have whereAt : i = 1168 ∨ i = 1169 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1170Segment : ObservedSegment Through1170Caps 1168 1170 FivePackedReplay.Through1170.initial FivePackedReplay.Through1170.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1170.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1170.replay Through1170Agreement

private noncomputable def Through1172Caps : ℕ → Limits
  | 1170 => FivePackedReplay.Through1172.caps1170
  | 1171 => FivePackedReplay.Through1172.caps1171
  | _ => ⟨0, 0⟩

private theorem Through1172Agreement (i : ℕ) (lower : 1170 ≤ i) (upper : i < 1172) :
    FivePackedReplay.Through1172.observe i = (Through1172Caps i).check := by
  have whereAt : i = 1170 ∨ i = 1171 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1172Segment : ObservedSegment Through1172Caps 1170 1172 FivePackedReplay.Through1172.initial FivePackedReplay.Through1172.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1172.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1172.replay Through1172Agreement

private noncomputable def Through1174Caps : ℕ → Limits
  | 1172 => FivePackedReplay.Through1174.caps1172
  | 1173 => FivePackedReplay.Through1174.caps1173
  | _ => ⟨0, 0⟩

private theorem Through1174Agreement (i : ℕ) (lower : 1172 ≤ i) (upper : i < 1174) :
    FivePackedReplay.Through1174.observe i = (Through1174Caps i).check := by
  have whereAt : i = 1172 ∨ i = 1173 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1174Segment : ObservedSegment Through1174Caps 1172 1174 FivePackedReplay.Through1174.initial FivePackedReplay.Through1174.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1174.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1174.replay Through1174Agreement

private noncomputable def Through1176Caps : ℕ → Limits
  | 1174 => FivePackedReplay.Through1176.caps1174
  | 1175 => FivePackedReplay.Through1176.caps1175
  | _ => ⟨0, 0⟩

private theorem Through1176Agreement (i : ℕ) (lower : 1174 ≤ i) (upper : i < 1176) :
    FivePackedReplay.Through1176.observe i = (Through1176Caps i).check := by
  have whereAt : i = 1174 ∨ i = 1175 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1176Segment : ObservedSegment Through1176Caps 1174 1176 FivePackedReplay.Through1176.initial FivePackedReplay.Through1176.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1176.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1176.replay Through1176Agreement

private noncomputable def Through1178Caps : ℕ → Limits
  | 1176 => FivePackedReplay.Through1178.caps1176
  | 1177 => FivePackedReplay.Through1178.caps1177
  | _ => ⟨0, 0⟩

private theorem Through1178Agreement (i : ℕ) (lower : 1176 ≤ i) (upper : i < 1178) :
    FivePackedReplay.Through1178.observe i = (Through1178Caps i).check := by
  have whereAt : i = 1176 ∨ i = 1177 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1178Segment : ObservedSegment Through1178Caps 1176 1178 FivePackedReplay.Through1178.initial FivePackedReplay.Through1178.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1178.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1178.replay Through1178Agreement

private noncomputable def Through1180Caps : ℕ → Limits
  | 1178 => FivePackedReplay.Through1180.caps1178
  | 1179 => FivePackedReplay.Through1180.caps1179
  | _ => ⟨0, 0⟩

private theorem Through1180Agreement (i : ℕ) (lower : 1178 ≤ i) (upper : i < 1180) :
    FivePackedReplay.Through1180.observe i = (Through1180Caps i).check := by
  have whereAt : i = 1178 ∨ i = 1179 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1180Segment : ObservedSegment Through1180Caps 1178 1180 FivePackedReplay.Through1180.initial FivePackedReplay.Through1180.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1180.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1180.replay Through1180Agreement

private noncomputable def Through1182Caps : ℕ → Limits
  | 1180 => FivePackedReplay.Through1182.caps1180
  | 1181 => FivePackedReplay.Through1182.caps1181
  | _ => ⟨0, 0⟩

private theorem Through1182Agreement (i : ℕ) (lower : 1180 ≤ i) (upper : i < 1182) :
    FivePackedReplay.Through1182.observe i = (Through1182Caps i).check := by
  have whereAt : i = 1180 ∨ i = 1181 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1182Segment : ObservedSegment Through1182Caps 1180 1182 FivePackedReplay.Through1182.initial FivePackedReplay.Through1182.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1182.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1182.replay Through1182Agreement

private noncomputable def Through1184Caps : ℕ → Limits
  | 1182 => FivePackedReplay.Through1184.caps1182
  | 1183 => FivePackedReplay.Through1184.caps1183
  | _ => ⟨0, 0⟩

private theorem Through1184Agreement (i : ℕ) (lower : 1182 ≤ i) (upper : i < 1184) :
    FivePackedReplay.Through1184.observe i = (Through1184Caps i).check := by
  have whereAt : i = 1182 ∨ i = 1183 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1184Segment : ObservedSegment Through1184Caps 1182 1184 FivePackedReplay.Through1184.initial FivePackedReplay.Through1184.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1184.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1184.replay Through1184Agreement

private noncomputable def Through1186Caps : ℕ → Limits
  | 1184 => FivePackedReplay.Through1186.caps1184
  | 1185 => FivePackedReplay.Through1186.caps1185
  | _ => ⟨0, 0⟩

private theorem Through1186Agreement (i : ℕ) (lower : 1184 ≤ i) (upper : i < 1186) :
    FivePackedReplay.Through1186.observe i = (Through1186Caps i).check := by
  have whereAt : i = 1184 ∨ i = 1185 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1186Segment : ObservedSegment Through1186Caps 1184 1186 FivePackedReplay.Through1186.initial FivePackedReplay.Through1186.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1186.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1186.replay Through1186Agreement

private noncomputable def Through1188Caps : ℕ → Limits
  | 1186 => FivePackedReplay.Through1188.caps1186
  | 1187 => FivePackedReplay.Through1188.caps1187
  | _ => ⟨0, 0⟩

private theorem Through1188Agreement (i : ℕ) (lower : 1186 ≤ i) (upper : i < 1188) :
    FivePackedReplay.Through1188.observe i = (Through1188Caps i).check := by
  have whereAt : i = 1186 ∨ i = 1187 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1188Segment : ObservedSegment Through1188Caps 1186 1188 FivePackedReplay.Through1188.initial FivePackedReplay.Through1188.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1188.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1188.replay Through1188Agreement

private noncomputable def Through1190Caps : ℕ → Limits
  | 1188 => FivePackedReplay.Through1190.caps1188
  | 1189 => FivePackedReplay.Through1190.caps1189
  | _ => ⟨0, 0⟩

private theorem Through1190Agreement (i : ℕ) (lower : 1188 ≤ i) (upper : i < 1190) :
    FivePackedReplay.Through1190.observe i = (Through1190Caps i).check := by
  have whereAt : i = 1188 ∨ i = 1189 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1190Segment : ObservedSegment Through1190Caps 1188 1190 FivePackedReplay.Through1190.initial FivePackedReplay.Through1190.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1190.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1190.replay Through1190Agreement

private noncomputable def Through1192Caps : ℕ → Limits
  | 1190 => FivePackedReplay.Through1192.caps1190
  | 1191 => FivePackedReplay.Through1192.caps1191
  | _ => ⟨0, 0⟩

private theorem Through1192Agreement (i : ℕ) (lower : 1190 ≤ i) (upper : i < 1192) :
    FivePackedReplay.Through1192.observe i = (Through1192Caps i).check := by
  have whereAt : i = 1190 ∨ i = 1191 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1192Segment : ObservedSegment Through1192Caps 1190 1192 FivePackedReplay.Through1192.initial FivePackedReplay.Through1192.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1192.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1192.replay Through1192Agreement

private noncomputable def Through1194Caps : ℕ → Limits
  | 1192 => FivePackedReplay.Through1194.caps1192
  | 1193 => FivePackedReplay.Through1194.caps1193
  | _ => ⟨0, 0⟩

private theorem Through1194Agreement (i : ℕ) (lower : 1192 ≤ i) (upper : i < 1194) :
    FivePackedReplay.Through1194.observe i = (Through1194Caps i).check := by
  have whereAt : i = 1192 ∨ i = 1193 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1194Segment : ObservedSegment Through1194Caps 1192 1194 FivePackedReplay.Through1194.initial FivePackedReplay.Through1194.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1194.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1194.replay Through1194Agreement

private noncomputable def Through1196Caps : ℕ → Limits
  | 1194 => FivePackedReplay.Through1196.caps1194
  | 1195 => FivePackedReplay.Through1196.caps1195
  | _ => ⟨0, 0⟩

private theorem Through1196Agreement (i : ℕ) (lower : 1194 ≤ i) (upper : i < 1196) :
    FivePackedReplay.Through1196.observe i = (Through1196Caps i).check := by
  have whereAt : i = 1194 ∨ i = 1195 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1196Segment : ObservedSegment Through1196Caps 1194 1196 FivePackedReplay.Through1196.initial FivePackedReplay.Through1196.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1196.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1196.replay Through1196Agreement

private noncomputable def Through1198Caps : ℕ → Limits
  | 1196 => FivePackedReplay.Through1198.caps1196
  | 1197 => FivePackedReplay.Through1198.caps1197
  | _ => ⟨0, 0⟩

private theorem Through1198Agreement (i : ℕ) (lower : 1196 ≤ i) (upper : i < 1198) :
    FivePackedReplay.Through1198.observe i = (Through1198Caps i).check := by
  have whereAt : i = 1196 ∨ i = 1197 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1198Segment : ObservedSegment Through1198Caps 1196 1198 FivePackedReplay.Through1198.initial FivePackedReplay.Through1198.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1198.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1198.replay Through1198Agreement

private noncomputable def Through1200Caps : ℕ → Limits
  | 1198 => FivePackedReplay.Through1200.caps1198
  | 1199 => FivePackedReplay.Through1200.caps1199
  | _ => ⟨0, 0⟩

private theorem Through1200Agreement (i : ℕ) (lower : 1198 ≤ i) (upper : i < 1200) :
    FivePackedReplay.Through1200.observe i = (Through1200Caps i).check := by
  have whereAt : i = 1198 ∨ i = 1199 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1200Segment : ObservedSegment Through1200Caps 1198 1200 FivePackedReplay.Through1200.initial FivePackedReplay.Through1200.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1200.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1200.replay Through1200Agreement

private noncomputable def Through1202Caps : ℕ → Limits
  | 1200 => FivePackedReplay.Through1202.caps1200
  | 1201 => FivePackedReplay.Through1202.caps1201
  | _ => ⟨0, 0⟩

private theorem Through1202Agreement (i : ℕ) (lower : 1200 ≤ i) (upper : i < 1202) :
    FivePackedReplay.Through1202.observe i = (Through1202Caps i).check := by
  have whereAt : i = 1200 ∨ i = 1201 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1202Segment : ObservedSegment Through1202Caps 1200 1202 FivePackedReplay.Through1202.initial FivePackedReplay.Through1202.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1202.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1202.replay Through1202Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1178 (splitLimits 1166 (splitLimits 1160 (splitLimits 1156 Through1156Caps (splitLimits 1158 Through1158Caps Through1160Caps)) (splitLimits 1162 Through1162Caps (splitLimits 1164 Through1164Caps Through1166Caps))) (splitLimits 1172 (splitLimits 1168 Through1168Caps (splitLimits 1170 Through1170Caps Through1172Caps)) (splitLimits 1174 Through1174Caps (splitLimits 1176 Through1176Caps Through1178Caps)))) (splitLimits 1190 (splitLimits 1184 (splitLimits 1180 Through1180Caps (splitLimits 1182 Through1182Caps Through1184Caps)) (splitLimits 1186 Through1186Caps (splitLimits 1188 Through1188Caps Through1190Caps))) (splitLimits 1196 (splitLimits 1192 Through1192Caps (splitLimits 1194 Through1194Caps Through1196Caps)) (splitLimits 1198 Through1198Caps (splitLimits 1200 Through1200Caps Through1202Caps)))))

theorem segment : ObservedSegment limits 1154 1202
    FivePackedReplay.Through1156.initial FivePackedReplay.Through1202.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1156Segment (ObservedSegment.join Through1158Segment Through1160Segment)) (ObservedSegment.join Through1162Segment (ObservedSegment.join Through1164Segment Through1166Segment))) (ObservedSegment.join (ObservedSegment.join Through1168Segment (ObservedSegment.join Through1170Segment Through1172Segment)) (ObservedSegment.join Through1174Segment (ObservedSegment.join Through1176Segment Through1178Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1180Segment (ObservedSegment.join Through1182Segment Through1184Segment)) (ObservedSegment.join Through1186Segment (ObservedSegment.join Through1188Segment Through1190Segment))) (ObservedSegment.join (ObservedSegment.join Through1192Segment (ObservedSegment.join Through1194Segment Through1196Segment)) (ObservedSegment.join Through1198Segment (ObservedSegment.join Through1200Segment Through1202Segment)))))

end FiveObservedChunk1202
