import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1252
import Through1254
import Through1256
import Through1258
import Through1260
import Through1262
import Through1264
import Through1266
import Through1268
import Through1270
import Through1272
import Through1274
import Through1276
import Through1278
import Through1280
import Through1282
import Through1284
import Through1286
import Through1288
import Through1290
import Through1292
import Through1294
import Through1296
import Through1298
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1298

private noncomputable def Through1252Caps : ℕ → Limits
  | 1250 => FivePackedReplay.Through1252.caps1250
  | 1251 => FivePackedReplay.Through1252.caps1251
  | _ => ⟨0, 0⟩

private theorem Through1252Agreement (i : ℕ) (lower : 1250 ≤ i) (upper : i < 1252) :
    FivePackedReplay.Through1252.observe i = (Through1252Caps i).check := by
  have whereAt : i = 1250 ∨ i = 1251 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1252Segment : ObservedSegment Through1252Caps 1250 1252 FivePackedReplay.Through1252.initial FivePackedReplay.Through1252.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1252.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1252.replay Through1252Agreement

private noncomputable def Through1254Caps : ℕ → Limits
  | 1252 => FivePackedReplay.Through1254.caps1252
  | 1253 => FivePackedReplay.Through1254.caps1253
  | _ => ⟨0, 0⟩

private theorem Through1254Agreement (i : ℕ) (lower : 1252 ≤ i) (upper : i < 1254) :
    FivePackedReplay.Through1254.observe i = (Through1254Caps i).check := by
  have whereAt : i = 1252 ∨ i = 1253 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1254Segment : ObservedSegment Through1254Caps 1252 1254 FivePackedReplay.Through1254.initial FivePackedReplay.Through1254.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1254.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1254.replay Through1254Agreement

private noncomputable def Through1256Caps : ℕ → Limits
  | 1254 => FivePackedReplay.Through1256.caps1254
  | 1255 => FivePackedReplay.Through1256.caps1255
  | _ => ⟨0, 0⟩

private theorem Through1256Agreement (i : ℕ) (lower : 1254 ≤ i) (upper : i < 1256) :
    FivePackedReplay.Through1256.observe i = (Through1256Caps i).check := by
  have whereAt : i = 1254 ∨ i = 1255 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1256Segment : ObservedSegment Through1256Caps 1254 1256 FivePackedReplay.Through1256.initial FivePackedReplay.Through1256.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1256.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1256.replay Through1256Agreement

private noncomputable def Through1258Caps : ℕ → Limits
  | 1256 => FivePackedReplay.Through1258.caps1256
  | 1257 => FivePackedReplay.Through1258.caps1257
  | _ => ⟨0, 0⟩

private theorem Through1258Agreement (i : ℕ) (lower : 1256 ≤ i) (upper : i < 1258) :
    FivePackedReplay.Through1258.observe i = (Through1258Caps i).check := by
  have whereAt : i = 1256 ∨ i = 1257 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1258Segment : ObservedSegment Through1258Caps 1256 1258 FivePackedReplay.Through1258.initial FivePackedReplay.Through1258.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1258.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1258.replay Through1258Agreement

private noncomputable def Through1260Caps : ℕ → Limits
  | 1258 => FivePackedReplay.Through1260.caps1258
  | 1259 => FivePackedReplay.Through1260.caps1259
  | _ => ⟨0, 0⟩

private theorem Through1260Agreement (i : ℕ) (lower : 1258 ≤ i) (upper : i < 1260) :
    FivePackedReplay.Through1260.observe i = (Through1260Caps i).check := by
  have whereAt : i = 1258 ∨ i = 1259 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1260Segment : ObservedSegment Through1260Caps 1258 1260 FivePackedReplay.Through1260.initial FivePackedReplay.Through1260.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1260.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1260.replay Through1260Agreement

private noncomputable def Through1262Caps : ℕ → Limits
  | 1260 => FivePackedReplay.Through1262.caps1260
  | 1261 => FivePackedReplay.Through1262.caps1261
  | _ => ⟨0, 0⟩

private theorem Through1262Agreement (i : ℕ) (lower : 1260 ≤ i) (upper : i < 1262) :
    FivePackedReplay.Through1262.observe i = (Through1262Caps i).check := by
  have whereAt : i = 1260 ∨ i = 1261 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1262Segment : ObservedSegment Through1262Caps 1260 1262 FivePackedReplay.Through1262.initial FivePackedReplay.Through1262.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1262.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1262.replay Through1262Agreement

private noncomputable def Through1264Caps : ℕ → Limits
  | 1262 => FivePackedReplay.Through1264.caps1262
  | 1263 => FivePackedReplay.Through1264.caps1263
  | _ => ⟨0, 0⟩

private theorem Through1264Agreement (i : ℕ) (lower : 1262 ≤ i) (upper : i < 1264) :
    FivePackedReplay.Through1264.observe i = (Through1264Caps i).check := by
  have whereAt : i = 1262 ∨ i = 1263 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1264Segment : ObservedSegment Through1264Caps 1262 1264 FivePackedReplay.Through1264.initial FivePackedReplay.Through1264.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1264.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1264.replay Through1264Agreement

private noncomputable def Through1266Caps : ℕ → Limits
  | 1264 => FivePackedReplay.Through1266.caps1264
  | 1265 => FivePackedReplay.Through1266.caps1265
  | _ => ⟨0, 0⟩

private theorem Through1266Agreement (i : ℕ) (lower : 1264 ≤ i) (upper : i < 1266) :
    FivePackedReplay.Through1266.observe i = (Through1266Caps i).check := by
  have whereAt : i = 1264 ∨ i = 1265 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1266Segment : ObservedSegment Through1266Caps 1264 1266 FivePackedReplay.Through1266.initial FivePackedReplay.Through1266.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1266.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1266.replay Through1266Agreement

private noncomputable def Through1268Caps : ℕ → Limits
  | 1266 => FivePackedReplay.Through1268.caps1266
  | 1267 => FivePackedReplay.Through1268.caps1267
  | _ => ⟨0, 0⟩

private theorem Through1268Agreement (i : ℕ) (lower : 1266 ≤ i) (upper : i < 1268) :
    FivePackedReplay.Through1268.observe i = (Through1268Caps i).check := by
  have whereAt : i = 1266 ∨ i = 1267 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1268Segment : ObservedSegment Through1268Caps 1266 1268 FivePackedReplay.Through1268.initial FivePackedReplay.Through1268.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1268.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1268.replay Through1268Agreement

private noncomputable def Through1270Caps : ℕ → Limits
  | 1268 => FivePackedReplay.Through1270.caps1268
  | 1269 => FivePackedReplay.Through1270.caps1269
  | _ => ⟨0, 0⟩

private theorem Through1270Agreement (i : ℕ) (lower : 1268 ≤ i) (upper : i < 1270) :
    FivePackedReplay.Through1270.observe i = (Through1270Caps i).check := by
  have whereAt : i = 1268 ∨ i = 1269 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1270Segment : ObservedSegment Through1270Caps 1268 1270 FivePackedReplay.Through1270.initial FivePackedReplay.Through1270.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1270.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1270.replay Through1270Agreement

private noncomputable def Through1272Caps : ℕ → Limits
  | 1270 => FivePackedReplay.Through1272.caps1270
  | 1271 => FivePackedReplay.Through1272.caps1271
  | _ => ⟨0, 0⟩

private theorem Through1272Agreement (i : ℕ) (lower : 1270 ≤ i) (upper : i < 1272) :
    FivePackedReplay.Through1272.observe i = (Through1272Caps i).check := by
  have whereAt : i = 1270 ∨ i = 1271 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1272Segment : ObservedSegment Through1272Caps 1270 1272 FivePackedReplay.Through1272.initial FivePackedReplay.Through1272.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1272.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1272.replay Through1272Agreement

private noncomputable def Through1274Caps : ℕ → Limits
  | 1272 => FivePackedReplay.Through1274.caps1272
  | 1273 => FivePackedReplay.Through1274.caps1273
  | _ => ⟨0, 0⟩

private theorem Through1274Agreement (i : ℕ) (lower : 1272 ≤ i) (upper : i < 1274) :
    FivePackedReplay.Through1274.observe i = (Through1274Caps i).check := by
  have whereAt : i = 1272 ∨ i = 1273 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1274Segment : ObservedSegment Through1274Caps 1272 1274 FivePackedReplay.Through1274.initial FivePackedReplay.Through1274.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1274.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1274.replay Through1274Agreement

private noncomputable def Through1276Caps : ℕ → Limits
  | 1274 => FivePackedReplay.Through1276.caps1274
  | 1275 => FivePackedReplay.Through1276.caps1275
  | _ => ⟨0, 0⟩

private theorem Through1276Agreement (i : ℕ) (lower : 1274 ≤ i) (upper : i < 1276) :
    FivePackedReplay.Through1276.observe i = (Through1276Caps i).check := by
  have whereAt : i = 1274 ∨ i = 1275 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1276Segment : ObservedSegment Through1276Caps 1274 1276 FivePackedReplay.Through1276.initial FivePackedReplay.Through1276.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1276.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1276.replay Through1276Agreement

private noncomputable def Through1278Caps : ℕ → Limits
  | 1276 => FivePackedReplay.Through1278.caps1276
  | 1277 => FivePackedReplay.Through1278.caps1277
  | _ => ⟨0, 0⟩

private theorem Through1278Agreement (i : ℕ) (lower : 1276 ≤ i) (upper : i < 1278) :
    FivePackedReplay.Through1278.observe i = (Through1278Caps i).check := by
  have whereAt : i = 1276 ∨ i = 1277 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1278Segment : ObservedSegment Through1278Caps 1276 1278 FivePackedReplay.Through1278.initial FivePackedReplay.Through1278.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1278.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1278.replay Through1278Agreement

private noncomputable def Through1280Caps : ℕ → Limits
  | 1278 => FivePackedReplay.Through1280.caps1278
  | 1279 => FivePackedReplay.Through1280.caps1279
  | _ => ⟨0, 0⟩

private theorem Through1280Agreement (i : ℕ) (lower : 1278 ≤ i) (upper : i < 1280) :
    FivePackedReplay.Through1280.observe i = (Through1280Caps i).check := by
  have whereAt : i = 1278 ∨ i = 1279 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1280Segment : ObservedSegment Through1280Caps 1278 1280 FivePackedReplay.Through1280.initial FivePackedReplay.Through1280.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1280.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1280.replay Through1280Agreement

private noncomputable def Through1282Caps : ℕ → Limits
  | 1280 => FivePackedReplay.Through1282.caps1280
  | 1281 => FivePackedReplay.Through1282.caps1281
  | _ => ⟨0, 0⟩

private theorem Through1282Agreement (i : ℕ) (lower : 1280 ≤ i) (upper : i < 1282) :
    FivePackedReplay.Through1282.observe i = (Through1282Caps i).check := by
  have whereAt : i = 1280 ∨ i = 1281 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1282Segment : ObservedSegment Through1282Caps 1280 1282 FivePackedReplay.Through1282.initial FivePackedReplay.Through1282.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1282.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1282.replay Through1282Agreement

private noncomputable def Through1284Caps : ℕ → Limits
  | 1282 => FivePackedReplay.Through1284.caps1282
  | 1283 => FivePackedReplay.Through1284.caps1283
  | _ => ⟨0, 0⟩

private theorem Through1284Agreement (i : ℕ) (lower : 1282 ≤ i) (upper : i < 1284) :
    FivePackedReplay.Through1284.observe i = (Through1284Caps i).check := by
  have whereAt : i = 1282 ∨ i = 1283 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1284Segment : ObservedSegment Through1284Caps 1282 1284 FivePackedReplay.Through1284.initial FivePackedReplay.Through1284.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1284.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1284.replay Through1284Agreement

private noncomputable def Through1286Caps : ℕ → Limits
  | 1284 => FivePackedReplay.Through1286.caps1284
  | 1285 => FivePackedReplay.Through1286.caps1285
  | _ => ⟨0, 0⟩

private theorem Through1286Agreement (i : ℕ) (lower : 1284 ≤ i) (upper : i < 1286) :
    FivePackedReplay.Through1286.observe i = (Through1286Caps i).check := by
  have whereAt : i = 1284 ∨ i = 1285 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1286Segment : ObservedSegment Through1286Caps 1284 1286 FivePackedReplay.Through1286.initial FivePackedReplay.Through1286.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1286.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1286.replay Through1286Agreement

private noncomputable def Through1288Caps : ℕ → Limits
  | 1286 => FivePackedReplay.Through1288.caps1286
  | 1287 => FivePackedReplay.Through1288.caps1287
  | _ => ⟨0, 0⟩

private theorem Through1288Agreement (i : ℕ) (lower : 1286 ≤ i) (upper : i < 1288) :
    FivePackedReplay.Through1288.observe i = (Through1288Caps i).check := by
  have whereAt : i = 1286 ∨ i = 1287 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1288Segment : ObservedSegment Through1288Caps 1286 1288 FivePackedReplay.Through1288.initial FivePackedReplay.Through1288.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1288.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1288.replay Through1288Agreement

private noncomputable def Through1290Caps : ℕ → Limits
  | 1288 => FivePackedReplay.Through1290.caps1288
  | 1289 => FivePackedReplay.Through1290.caps1289
  | _ => ⟨0, 0⟩

private theorem Through1290Agreement (i : ℕ) (lower : 1288 ≤ i) (upper : i < 1290) :
    FivePackedReplay.Through1290.observe i = (Through1290Caps i).check := by
  have whereAt : i = 1288 ∨ i = 1289 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1290Segment : ObservedSegment Through1290Caps 1288 1290 FivePackedReplay.Through1290.initial FivePackedReplay.Through1290.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1290.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1290.replay Through1290Agreement

private noncomputable def Through1292Caps : ℕ → Limits
  | 1290 => FivePackedReplay.Through1292.caps1290
  | 1291 => FivePackedReplay.Through1292.caps1291
  | _ => ⟨0, 0⟩

private theorem Through1292Agreement (i : ℕ) (lower : 1290 ≤ i) (upper : i < 1292) :
    FivePackedReplay.Through1292.observe i = (Through1292Caps i).check := by
  have whereAt : i = 1290 ∨ i = 1291 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1292Segment : ObservedSegment Through1292Caps 1290 1292 FivePackedReplay.Through1292.initial FivePackedReplay.Through1292.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1292.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1292.replay Through1292Agreement

private noncomputable def Through1294Caps : ℕ → Limits
  | 1292 => FivePackedReplay.Through1294.caps1292
  | 1293 => FivePackedReplay.Through1294.caps1293
  | _ => ⟨0, 0⟩

private theorem Through1294Agreement (i : ℕ) (lower : 1292 ≤ i) (upper : i < 1294) :
    FivePackedReplay.Through1294.observe i = (Through1294Caps i).check := by
  have whereAt : i = 1292 ∨ i = 1293 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1294Segment : ObservedSegment Through1294Caps 1292 1294 FivePackedReplay.Through1294.initial FivePackedReplay.Through1294.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1294.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1294.replay Through1294Agreement

private noncomputable def Through1296Caps : ℕ → Limits
  | 1294 => FivePackedReplay.Through1296.caps1294
  | 1295 => FivePackedReplay.Through1296.caps1295
  | _ => ⟨0, 0⟩

private theorem Through1296Agreement (i : ℕ) (lower : 1294 ≤ i) (upper : i < 1296) :
    FivePackedReplay.Through1296.observe i = (Through1296Caps i).check := by
  have whereAt : i = 1294 ∨ i = 1295 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1296Segment : ObservedSegment Through1296Caps 1294 1296 FivePackedReplay.Through1296.initial FivePackedReplay.Through1296.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1296.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1296.replay Through1296Agreement

private noncomputable def Through1298Caps : ℕ → Limits
  | 1296 => FivePackedReplay.Through1298.caps1296
  | 1297 => FivePackedReplay.Through1298.caps1297
  | _ => ⟨0, 0⟩

private theorem Through1298Agreement (i : ℕ) (lower : 1296 ≤ i) (upper : i < 1298) :
    FivePackedReplay.Through1298.observe i = (Through1298Caps i).check := by
  have whereAt : i = 1296 ∨ i = 1297 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1298Segment : ObservedSegment Through1298Caps 1296 1298 FivePackedReplay.Through1298.initial FivePackedReplay.Through1298.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1298.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1298.replay Through1298Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1274 (splitLimits 1262 (splitLimits 1256 (splitLimits 1252 Through1252Caps (splitLimits 1254 Through1254Caps Through1256Caps)) (splitLimits 1258 Through1258Caps (splitLimits 1260 Through1260Caps Through1262Caps))) (splitLimits 1268 (splitLimits 1264 Through1264Caps (splitLimits 1266 Through1266Caps Through1268Caps)) (splitLimits 1270 Through1270Caps (splitLimits 1272 Through1272Caps Through1274Caps)))) (splitLimits 1286 (splitLimits 1280 (splitLimits 1276 Through1276Caps (splitLimits 1278 Through1278Caps Through1280Caps)) (splitLimits 1282 Through1282Caps (splitLimits 1284 Through1284Caps Through1286Caps))) (splitLimits 1292 (splitLimits 1288 Through1288Caps (splitLimits 1290 Through1290Caps Through1292Caps)) (splitLimits 1294 Through1294Caps (splitLimits 1296 Through1296Caps Through1298Caps)))))

theorem segment : ObservedSegment limits 1250 1298
    FivePackedReplay.Through1252.initial FivePackedReplay.Through1298.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1252Segment (ObservedSegment.join Through1254Segment Through1256Segment)) (ObservedSegment.join Through1258Segment (ObservedSegment.join Through1260Segment Through1262Segment))) (ObservedSegment.join (ObservedSegment.join Through1264Segment (ObservedSegment.join Through1266Segment Through1268Segment)) (ObservedSegment.join Through1270Segment (ObservedSegment.join Through1272Segment Through1274Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1276Segment (ObservedSegment.join Through1278Segment Through1280Segment)) (ObservedSegment.join Through1282Segment (ObservedSegment.join Through1284Segment Through1286Segment))) (ObservedSegment.join (ObservedSegment.join Through1288Segment (ObservedSegment.join Through1290Segment Through1292Segment)) (ObservedSegment.join Through1294Segment (ObservedSegment.join Through1296Segment Through1298Segment)))))

end FiveObservedChunk1298
