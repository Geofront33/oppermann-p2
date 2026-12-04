import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1204
import Through1206
import Through1208
import Through1210
import Through1212
import Through1214
import Through1216
import Through1218
import Through1220
import Through1222
import Through1224
import Through1226
import Through1228
import Through1230
import Through1232
import Through1234
import Through1236
import Through1238
import Through1240
import Through1242
import Through1244
import Through1246
import Through1248
import Through1250
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1250

private noncomputable def Through1204Caps : ℕ → Limits
  | 1202 => FivePackedReplay.Through1204.caps1202
  | 1203 => FivePackedReplay.Through1204.caps1203
  | _ => ⟨0, 0⟩

private theorem Through1204Agreement (i : ℕ) (lower : 1202 ≤ i) (upper : i < 1204) :
    FivePackedReplay.Through1204.observe i = (Through1204Caps i).check := by
  have whereAt : i = 1202 ∨ i = 1203 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1204Segment : ObservedSegment Through1204Caps 1202 1204 FivePackedReplay.Through1204.initial FivePackedReplay.Through1204.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1204.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1204.replay Through1204Agreement

private noncomputable def Through1206Caps : ℕ → Limits
  | 1204 => FivePackedReplay.Through1206.caps1204
  | 1205 => FivePackedReplay.Through1206.caps1205
  | _ => ⟨0, 0⟩

private theorem Through1206Agreement (i : ℕ) (lower : 1204 ≤ i) (upper : i < 1206) :
    FivePackedReplay.Through1206.observe i = (Through1206Caps i).check := by
  have whereAt : i = 1204 ∨ i = 1205 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1206Segment : ObservedSegment Through1206Caps 1204 1206 FivePackedReplay.Through1206.initial FivePackedReplay.Through1206.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1206.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1206.replay Through1206Agreement

private noncomputable def Through1208Caps : ℕ → Limits
  | 1206 => FivePackedReplay.Through1208.caps1206
  | 1207 => FivePackedReplay.Through1208.caps1207
  | _ => ⟨0, 0⟩

private theorem Through1208Agreement (i : ℕ) (lower : 1206 ≤ i) (upper : i < 1208) :
    FivePackedReplay.Through1208.observe i = (Through1208Caps i).check := by
  have whereAt : i = 1206 ∨ i = 1207 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1208Segment : ObservedSegment Through1208Caps 1206 1208 FivePackedReplay.Through1208.initial FivePackedReplay.Through1208.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1208.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1208.replay Through1208Agreement

private noncomputable def Through1210Caps : ℕ → Limits
  | 1208 => FivePackedReplay.Through1210.caps1208
  | 1209 => FivePackedReplay.Through1210.caps1209
  | _ => ⟨0, 0⟩

private theorem Through1210Agreement (i : ℕ) (lower : 1208 ≤ i) (upper : i < 1210) :
    FivePackedReplay.Through1210.observe i = (Through1210Caps i).check := by
  have whereAt : i = 1208 ∨ i = 1209 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1210Segment : ObservedSegment Through1210Caps 1208 1210 FivePackedReplay.Through1210.initial FivePackedReplay.Through1210.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1210.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1210.replay Through1210Agreement

private noncomputable def Through1212Caps : ℕ → Limits
  | 1210 => FivePackedReplay.Through1212.caps1210
  | 1211 => FivePackedReplay.Through1212.caps1211
  | _ => ⟨0, 0⟩

private theorem Through1212Agreement (i : ℕ) (lower : 1210 ≤ i) (upper : i < 1212) :
    FivePackedReplay.Through1212.observe i = (Through1212Caps i).check := by
  have whereAt : i = 1210 ∨ i = 1211 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1212Segment : ObservedSegment Through1212Caps 1210 1212 FivePackedReplay.Through1212.initial FivePackedReplay.Through1212.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1212.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1212.replay Through1212Agreement

private noncomputable def Through1214Caps : ℕ → Limits
  | 1212 => FivePackedReplay.Through1214.caps1212
  | 1213 => FivePackedReplay.Through1214.caps1213
  | _ => ⟨0, 0⟩

private theorem Through1214Agreement (i : ℕ) (lower : 1212 ≤ i) (upper : i < 1214) :
    FivePackedReplay.Through1214.observe i = (Through1214Caps i).check := by
  have whereAt : i = 1212 ∨ i = 1213 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1214Segment : ObservedSegment Through1214Caps 1212 1214 FivePackedReplay.Through1214.initial FivePackedReplay.Through1214.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1214.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1214.replay Through1214Agreement

private noncomputable def Through1216Caps : ℕ → Limits
  | 1214 => FivePackedReplay.Through1216.caps1214
  | 1215 => FivePackedReplay.Through1216.caps1215
  | _ => ⟨0, 0⟩

private theorem Through1216Agreement (i : ℕ) (lower : 1214 ≤ i) (upper : i < 1216) :
    FivePackedReplay.Through1216.observe i = (Through1216Caps i).check := by
  have whereAt : i = 1214 ∨ i = 1215 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1216Segment : ObservedSegment Through1216Caps 1214 1216 FivePackedReplay.Through1216.initial FivePackedReplay.Through1216.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1216.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1216.replay Through1216Agreement

private noncomputable def Through1218Caps : ℕ → Limits
  | 1216 => FivePackedReplay.Through1218.caps1216
  | 1217 => FivePackedReplay.Through1218.caps1217
  | _ => ⟨0, 0⟩

private theorem Through1218Agreement (i : ℕ) (lower : 1216 ≤ i) (upper : i < 1218) :
    FivePackedReplay.Through1218.observe i = (Through1218Caps i).check := by
  have whereAt : i = 1216 ∨ i = 1217 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1218Segment : ObservedSegment Through1218Caps 1216 1218 FivePackedReplay.Through1218.initial FivePackedReplay.Through1218.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1218.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1218.replay Through1218Agreement

private noncomputable def Through1220Caps : ℕ → Limits
  | 1218 => FivePackedReplay.Through1220.caps1218
  | 1219 => FivePackedReplay.Through1220.caps1219
  | _ => ⟨0, 0⟩

private theorem Through1220Agreement (i : ℕ) (lower : 1218 ≤ i) (upper : i < 1220) :
    FivePackedReplay.Through1220.observe i = (Through1220Caps i).check := by
  have whereAt : i = 1218 ∨ i = 1219 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1220Segment : ObservedSegment Through1220Caps 1218 1220 FivePackedReplay.Through1220.initial FivePackedReplay.Through1220.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1220.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1220.replay Through1220Agreement

private noncomputable def Through1222Caps : ℕ → Limits
  | 1220 => FivePackedReplay.Through1222.caps1220
  | 1221 => FivePackedReplay.Through1222.caps1221
  | _ => ⟨0, 0⟩

private theorem Through1222Agreement (i : ℕ) (lower : 1220 ≤ i) (upper : i < 1222) :
    FivePackedReplay.Through1222.observe i = (Through1222Caps i).check := by
  have whereAt : i = 1220 ∨ i = 1221 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1222Segment : ObservedSegment Through1222Caps 1220 1222 FivePackedReplay.Through1222.initial FivePackedReplay.Through1222.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1222.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1222.replay Through1222Agreement

private noncomputable def Through1224Caps : ℕ → Limits
  | 1222 => FivePackedReplay.Through1224.caps1222
  | 1223 => FivePackedReplay.Through1224.caps1223
  | _ => ⟨0, 0⟩

private theorem Through1224Agreement (i : ℕ) (lower : 1222 ≤ i) (upper : i < 1224) :
    FivePackedReplay.Through1224.observe i = (Through1224Caps i).check := by
  have whereAt : i = 1222 ∨ i = 1223 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1224Segment : ObservedSegment Through1224Caps 1222 1224 FivePackedReplay.Through1224.initial FivePackedReplay.Through1224.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1224.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1224.replay Through1224Agreement

private noncomputable def Through1226Caps : ℕ → Limits
  | 1224 => FivePackedReplay.Through1226.caps1224
  | 1225 => FivePackedReplay.Through1226.caps1225
  | _ => ⟨0, 0⟩

private theorem Through1226Agreement (i : ℕ) (lower : 1224 ≤ i) (upper : i < 1226) :
    FivePackedReplay.Through1226.observe i = (Through1226Caps i).check := by
  have whereAt : i = 1224 ∨ i = 1225 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1226Segment : ObservedSegment Through1226Caps 1224 1226 FivePackedReplay.Through1226.initial FivePackedReplay.Through1226.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1226.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1226.replay Through1226Agreement

private noncomputable def Through1228Caps : ℕ → Limits
  | 1226 => FivePackedReplay.Through1228.caps1226
  | 1227 => FivePackedReplay.Through1228.caps1227
  | _ => ⟨0, 0⟩

private theorem Through1228Agreement (i : ℕ) (lower : 1226 ≤ i) (upper : i < 1228) :
    FivePackedReplay.Through1228.observe i = (Through1228Caps i).check := by
  have whereAt : i = 1226 ∨ i = 1227 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1228Segment : ObservedSegment Through1228Caps 1226 1228 FivePackedReplay.Through1228.initial FivePackedReplay.Through1228.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1228.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1228.replay Through1228Agreement

private noncomputable def Through1230Caps : ℕ → Limits
  | 1228 => FivePackedReplay.Through1230.caps1228
  | 1229 => FivePackedReplay.Through1230.caps1229
  | _ => ⟨0, 0⟩

private theorem Through1230Agreement (i : ℕ) (lower : 1228 ≤ i) (upper : i < 1230) :
    FivePackedReplay.Through1230.observe i = (Through1230Caps i).check := by
  have whereAt : i = 1228 ∨ i = 1229 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1230Segment : ObservedSegment Through1230Caps 1228 1230 FivePackedReplay.Through1230.initial FivePackedReplay.Through1230.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1230.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1230.replay Through1230Agreement

private noncomputable def Through1232Caps : ℕ → Limits
  | 1230 => FivePackedReplay.Through1232.caps1230
  | 1231 => FivePackedReplay.Through1232.caps1231
  | _ => ⟨0, 0⟩

private theorem Through1232Agreement (i : ℕ) (lower : 1230 ≤ i) (upper : i < 1232) :
    FivePackedReplay.Through1232.observe i = (Through1232Caps i).check := by
  have whereAt : i = 1230 ∨ i = 1231 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1232Segment : ObservedSegment Through1232Caps 1230 1232 FivePackedReplay.Through1232.initial FivePackedReplay.Through1232.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1232.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1232.replay Through1232Agreement

private noncomputable def Through1234Caps : ℕ → Limits
  | 1232 => FivePackedReplay.Through1234.caps1232
  | 1233 => FivePackedReplay.Through1234.caps1233
  | _ => ⟨0, 0⟩

private theorem Through1234Agreement (i : ℕ) (lower : 1232 ≤ i) (upper : i < 1234) :
    FivePackedReplay.Through1234.observe i = (Through1234Caps i).check := by
  have whereAt : i = 1232 ∨ i = 1233 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1234Segment : ObservedSegment Through1234Caps 1232 1234 FivePackedReplay.Through1234.initial FivePackedReplay.Through1234.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1234.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1234.replay Through1234Agreement

private noncomputable def Through1236Caps : ℕ → Limits
  | 1234 => FivePackedReplay.Through1236.caps1234
  | 1235 => FivePackedReplay.Through1236.caps1235
  | _ => ⟨0, 0⟩

private theorem Through1236Agreement (i : ℕ) (lower : 1234 ≤ i) (upper : i < 1236) :
    FivePackedReplay.Through1236.observe i = (Through1236Caps i).check := by
  have whereAt : i = 1234 ∨ i = 1235 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1236Segment : ObservedSegment Through1236Caps 1234 1236 FivePackedReplay.Through1236.initial FivePackedReplay.Through1236.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1236.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1236.replay Through1236Agreement

private noncomputable def Through1238Caps : ℕ → Limits
  | 1236 => FivePackedReplay.Through1238.caps1236
  | 1237 => FivePackedReplay.Through1238.caps1237
  | _ => ⟨0, 0⟩

private theorem Through1238Agreement (i : ℕ) (lower : 1236 ≤ i) (upper : i < 1238) :
    FivePackedReplay.Through1238.observe i = (Through1238Caps i).check := by
  have whereAt : i = 1236 ∨ i = 1237 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1238Segment : ObservedSegment Through1238Caps 1236 1238 FivePackedReplay.Through1238.initial FivePackedReplay.Through1238.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1238.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1238.replay Through1238Agreement

private noncomputable def Through1240Caps : ℕ → Limits
  | 1238 => FivePackedReplay.Through1240.caps1238
  | 1239 => FivePackedReplay.Through1240.caps1239
  | _ => ⟨0, 0⟩

private theorem Through1240Agreement (i : ℕ) (lower : 1238 ≤ i) (upper : i < 1240) :
    FivePackedReplay.Through1240.observe i = (Through1240Caps i).check := by
  have whereAt : i = 1238 ∨ i = 1239 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1240Segment : ObservedSegment Through1240Caps 1238 1240 FivePackedReplay.Through1240.initial FivePackedReplay.Through1240.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1240.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1240.replay Through1240Agreement

private noncomputable def Through1242Caps : ℕ → Limits
  | 1240 => FivePackedReplay.Through1242.caps1240
  | 1241 => FivePackedReplay.Through1242.caps1241
  | _ => ⟨0, 0⟩

private theorem Through1242Agreement (i : ℕ) (lower : 1240 ≤ i) (upper : i < 1242) :
    FivePackedReplay.Through1242.observe i = (Through1242Caps i).check := by
  have whereAt : i = 1240 ∨ i = 1241 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1242Segment : ObservedSegment Through1242Caps 1240 1242 FivePackedReplay.Through1242.initial FivePackedReplay.Through1242.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1242.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1242.replay Through1242Agreement

private noncomputable def Through1244Caps : ℕ → Limits
  | 1242 => FivePackedReplay.Through1244.caps1242
  | 1243 => FivePackedReplay.Through1244.caps1243
  | _ => ⟨0, 0⟩

private theorem Through1244Agreement (i : ℕ) (lower : 1242 ≤ i) (upper : i < 1244) :
    FivePackedReplay.Through1244.observe i = (Through1244Caps i).check := by
  have whereAt : i = 1242 ∨ i = 1243 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1244Segment : ObservedSegment Through1244Caps 1242 1244 FivePackedReplay.Through1244.initial FivePackedReplay.Through1244.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1244.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1244.replay Through1244Agreement

private noncomputable def Through1246Caps : ℕ → Limits
  | 1244 => FivePackedReplay.Through1246.caps1244
  | 1245 => FivePackedReplay.Through1246.caps1245
  | _ => ⟨0, 0⟩

private theorem Through1246Agreement (i : ℕ) (lower : 1244 ≤ i) (upper : i < 1246) :
    FivePackedReplay.Through1246.observe i = (Through1246Caps i).check := by
  have whereAt : i = 1244 ∨ i = 1245 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1246Segment : ObservedSegment Through1246Caps 1244 1246 FivePackedReplay.Through1246.initial FivePackedReplay.Through1246.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1246.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1246.replay Through1246Agreement

private noncomputable def Through1248Caps : ℕ → Limits
  | 1246 => FivePackedReplay.Through1248.caps1246
  | 1247 => FivePackedReplay.Through1248.caps1247
  | _ => ⟨0, 0⟩

private theorem Through1248Agreement (i : ℕ) (lower : 1246 ≤ i) (upper : i < 1248) :
    FivePackedReplay.Through1248.observe i = (Through1248Caps i).check := by
  have whereAt : i = 1246 ∨ i = 1247 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1248Segment : ObservedSegment Through1248Caps 1246 1248 FivePackedReplay.Through1248.initial FivePackedReplay.Through1248.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1248.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1248.replay Through1248Agreement

private noncomputable def Through1250Caps : ℕ → Limits
  | 1248 => FivePackedReplay.Through1250.caps1248
  | 1249 => FivePackedReplay.Through1250.caps1249
  | _ => ⟨0, 0⟩

private theorem Through1250Agreement (i : ℕ) (lower : 1248 ≤ i) (upper : i < 1250) :
    FivePackedReplay.Through1250.observe i = (Through1250Caps i).check := by
  have whereAt : i = 1248 ∨ i = 1249 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1250Segment : ObservedSegment Through1250Caps 1248 1250 FivePackedReplay.Through1250.initial FivePackedReplay.Through1250.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1250.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1250.replay Through1250Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1226 (splitLimits 1214 (splitLimits 1208 (splitLimits 1204 Through1204Caps (splitLimits 1206 Through1206Caps Through1208Caps)) (splitLimits 1210 Through1210Caps (splitLimits 1212 Through1212Caps Through1214Caps))) (splitLimits 1220 (splitLimits 1216 Through1216Caps (splitLimits 1218 Through1218Caps Through1220Caps)) (splitLimits 1222 Through1222Caps (splitLimits 1224 Through1224Caps Through1226Caps)))) (splitLimits 1238 (splitLimits 1232 (splitLimits 1228 Through1228Caps (splitLimits 1230 Through1230Caps Through1232Caps)) (splitLimits 1234 Through1234Caps (splitLimits 1236 Through1236Caps Through1238Caps))) (splitLimits 1244 (splitLimits 1240 Through1240Caps (splitLimits 1242 Through1242Caps Through1244Caps)) (splitLimits 1246 Through1246Caps (splitLimits 1248 Through1248Caps Through1250Caps)))))

theorem segment : ObservedSegment limits 1202 1250
    FivePackedReplay.Through1204.initial FivePackedReplay.Through1250.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1204Segment (ObservedSegment.join Through1206Segment Through1208Segment)) (ObservedSegment.join Through1210Segment (ObservedSegment.join Through1212Segment Through1214Segment))) (ObservedSegment.join (ObservedSegment.join Through1216Segment (ObservedSegment.join Through1218Segment Through1220Segment)) (ObservedSegment.join Through1222Segment (ObservedSegment.join Through1224Segment Through1226Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1228Segment (ObservedSegment.join Through1230Segment Through1232Segment)) (ObservedSegment.join Through1234Segment (ObservedSegment.join Through1236Segment Through1238Segment))) (ObservedSegment.join (ObservedSegment.join Through1240Segment (ObservedSegment.join Through1242Segment Through1244Segment)) (ObservedSegment.join Through1246Segment (ObservedSegment.join Through1248Segment Through1250Segment)))))

end FiveObservedChunk1250
