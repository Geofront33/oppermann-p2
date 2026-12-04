import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1300
import Through1302
import Through1304
import Through1306
import Through1308
import Through1310
import Through1312
import Through1314
import Through1316
import Through1318
import Through1320
import Through1322
import Through1324
import Through1326
import Through1328
import Through1330
import Through1332
import Through1334
import Through1336
import Through1338
import Through1340
import Through1342
import Through1344
import Through1346
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1346

private noncomputable def Through1300Caps : ℕ → Limits
  | 1298 => FivePackedReplay.Through1300.caps1298
  | 1299 => FivePackedReplay.Through1300.caps1299
  | _ => ⟨0, 0⟩

private theorem Through1300Agreement (i : ℕ) (lower : 1298 ≤ i) (upper : i < 1300) :
    FivePackedReplay.Through1300.observe i = (Through1300Caps i).check := by
  have whereAt : i = 1298 ∨ i = 1299 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1300Segment : ObservedSegment Through1300Caps 1298 1300 FivePackedReplay.Through1300.initial FivePackedReplay.Through1300.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1300.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1300.replay Through1300Agreement

private noncomputable def Through1302Caps : ℕ → Limits
  | 1300 => FivePackedReplay.Through1302.caps1300
  | 1301 => FivePackedReplay.Through1302.caps1301
  | _ => ⟨0, 0⟩

private theorem Through1302Agreement (i : ℕ) (lower : 1300 ≤ i) (upper : i < 1302) :
    FivePackedReplay.Through1302.observe i = (Through1302Caps i).check := by
  have whereAt : i = 1300 ∨ i = 1301 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1302Segment : ObservedSegment Through1302Caps 1300 1302 FivePackedReplay.Through1302.initial FivePackedReplay.Through1302.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1302.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1302.replay Through1302Agreement

private noncomputable def Through1304Caps : ℕ → Limits
  | 1302 => FivePackedReplay.Through1304.caps1302
  | 1303 => FivePackedReplay.Through1304.caps1303
  | _ => ⟨0, 0⟩

private theorem Through1304Agreement (i : ℕ) (lower : 1302 ≤ i) (upper : i < 1304) :
    FivePackedReplay.Through1304.observe i = (Through1304Caps i).check := by
  have whereAt : i = 1302 ∨ i = 1303 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1304Segment : ObservedSegment Through1304Caps 1302 1304 FivePackedReplay.Through1304.initial FivePackedReplay.Through1304.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1304.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1304.replay Through1304Agreement

private noncomputable def Through1306Caps : ℕ → Limits
  | 1304 => FivePackedReplay.Through1306.caps1304
  | 1305 => FivePackedReplay.Through1306.caps1305
  | _ => ⟨0, 0⟩

private theorem Through1306Agreement (i : ℕ) (lower : 1304 ≤ i) (upper : i < 1306) :
    FivePackedReplay.Through1306.observe i = (Through1306Caps i).check := by
  have whereAt : i = 1304 ∨ i = 1305 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1306Segment : ObservedSegment Through1306Caps 1304 1306 FivePackedReplay.Through1306.initial FivePackedReplay.Through1306.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1306.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1306.replay Through1306Agreement

private noncomputable def Through1308Caps : ℕ → Limits
  | 1306 => FivePackedReplay.Through1308.caps1306
  | 1307 => FivePackedReplay.Through1308.caps1307
  | _ => ⟨0, 0⟩

private theorem Through1308Agreement (i : ℕ) (lower : 1306 ≤ i) (upper : i < 1308) :
    FivePackedReplay.Through1308.observe i = (Through1308Caps i).check := by
  have whereAt : i = 1306 ∨ i = 1307 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1308Segment : ObservedSegment Through1308Caps 1306 1308 FivePackedReplay.Through1308.initial FivePackedReplay.Through1308.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1308.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1308.replay Through1308Agreement

private noncomputable def Through1310Caps : ℕ → Limits
  | 1308 => FivePackedReplay.Through1310.caps1308
  | 1309 => FivePackedReplay.Through1310.caps1309
  | _ => ⟨0, 0⟩

private theorem Through1310Agreement (i : ℕ) (lower : 1308 ≤ i) (upper : i < 1310) :
    FivePackedReplay.Through1310.observe i = (Through1310Caps i).check := by
  have whereAt : i = 1308 ∨ i = 1309 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1310Segment : ObservedSegment Through1310Caps 1308 1310 FivePackedReplay.Through1310.initial FivePackedReplay.Through1310.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1310.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1310.replay Through1310Agreement

private noncomputable def Through1312Caps : ℕ → Limits
  | 1310 => FivePackedReplay.Through1312.caps1310
  | 1311 => FivePackedReplay.Through1312.caps1311
  | _ => ⟨0, 0⟩

private theorem Through1312Agreement (i : ℕ) (lower : 1310 ≤ i) (upper : i < 1312) :
    FivePackedReplay.Through1312.observe i = (Through1312Caps i).check := by
  have whereAt : i = 1310 ∨ i = 1311 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1312Segment : ObservedSegment Through1312Caps 1310 1312 FivePackedReplay.Through1312.initial FivePackedReplay.Through1312.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1312.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1312.replay Through1312Agreement

private noncomputable def Through1314Caps : ℕ → Limits
  | 1312 => FivePackedReplay.Through1314.caps1312
  | 1313 => FivePackedReplay.Through1314.caps1313
  | _ => ⟨0, 0⟩

private theorem Through1314Agreement (i : ℕ) (lower : 1312 ≤ i) (upper : i < 1314) :
    FivePackedReplay.Through1314.observe i = (Through1314Caps i).check := by
  have whereAt : i = 1312 ∨ i = 1313 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1314Segment : ObservedSegment Through1314Caps 1312 1314 FivePackedReplay.Through1314.initial FivePackedReplay.Through1314.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1314.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1314.replay Through1314Agreement

private noncomputable def Through1316Caps : ℕ → Limits
  | 1314 => FivePackedReplay.Through1316.caps1314
  | 1315 => FivePackedReplay.Through1316.caps1315
  | _ => ⟨0, 0⟩

private theorem Through1316Agreement (i : ℕ) (lower : 1314 ≤ i) (upper : i < 1316) :
    FivePackedReplay.Through1316.observe i = (Through1316Caps i).check := by
  have whereAt : i = 1314 ∨ i = 1315 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1316Segment : ObservedSegment Through1316Caps 1314 1316 FivePackedReplay.Through1316.initial FivePackedReplay.Through1316.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1316.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1316.replay Through1316Agreement

private noncomputable def Through1318Caps : ℕ → Limits
  | 1316 => FivePackedReplay.Through1318.caps1316
  | 1317 => FivePackedReplay.Through1318.caps1317
  | _ => ⟨0, 0⟩

private theorem Through1318Agreement (i : ℕ) (lower : 1316 ≤ i) (upper : i < 1318) :
    FivePackedReplay.Through1318.observe i = (Through1318Caps i).check := by
  have whereAt : i = 1316 ∨ i = 1317 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1318Segment : ObservedSegment Through1318Caps 1316 1318 FivePackedReplay.Through1318.initial FivePackedReplay.Through1318.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1318.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1318.replay Through1318Agreement

private noncomputable def Through1320Caps : ℕ → Limits
  | 1318 => FivePackedReplay.Through1320.caps1318
  | 1319 => FivePackedReplay.Through1320.caps1319
  | _ => ⟨0, 0⟩

private theorem Through1320Agreement (i : ℕ) (lower : 1318 ≤ i) (upper : i < 1320) :
    FivePackedReplay.Through1320.observe i = (Through1320Caps i).check := by
  have whereAt : i = 1318 ∨ i = 1319 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1320Segment : ObservedSegment Through1320Caps 1318 1320 FivePackedReplay.Through1320.initial FivePackedReplay.Through1320.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1320.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1320.replay Through1320Agreement

private noncomputable def Through1322Caps : ℕ → Limits
  | 1320 => FivePackedReplay.Through1322.caps1320
  | 1321 => FivePackedReplay.Through1322.caps1321
  | _ => ⟨0, 0⟩

private theorem Through1322Agreement (i : ℕ) (lower : 1320 ≤ i) (upper : i < 1322) :
    FivePackedReplay.Through1322.observe i = (Through1322Caps i).check := by
  have whereAt : i = 1320 ∨ i = 1321 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1322Segment : ObservedSegment Through1322Caps 1320 1322 FivePackedReplay.Through1322.initial FivePackedReplay.Through1322.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1322.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1322.replay Through1322Agreement

private noncomputable def Through1324Caps : ℕ → Limits
  | 1322 => FivePackedReplay.Through1324.caps1322
  | 1323 => FivePackedReplay.Through1324.caps1323
  | _ => ⟨0, 0⟩

private theorem Through1324Agreement (i : ℕ) (lower : 1322 ≤ i) (upper : i < 1324) :
    FivePackedReplay.Through1324.observe i = (Through1324Caps i).check := by
  have whereAt : i = 1322 ∨ i = 1323 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1324Segment : ObservedSegment Through1324Caps 1322 1324 FivePackedReplay.Through1324.initial FivePackedReplay.Through1324.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1324.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1324.replay Through1324Agreement

private noncomputable def Through1326Caps : ℕ → Limits
  | 1324 => FivePackedReplay.Through1326.caps1324
  | 1325 => FivePackedReplay.Through1326.caps1325
  | _ => ⟨0, 0⟩

private theorem Through1326Agreement (i : ℕ) (lower : 1324 ≤ i) (upper : i < 1326) :
    FivePackedReplay.Through1326.observe i = (Through1326Caps i).check := by
  have whereAt : i = 1324 ∨ i = 1325 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1326Segment : ObservedSegment Through1326Caps 1324 1326 FivePackedReplay.Through1326.initial FivePackedReplay.Through1326.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1326.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1326.replay Through1326Agreement

private noncomputable def Through1328Caps : ℕ → Limits
  | 1326 => FivePackedReplay.Through1328.caps1326
  | 1327 => FivePackedReplay.Through1328.caps1327
  | _ => ⟨0, 0⟩

private theorem Through1328Agreement (i : ℕ) (lower : 1326 ≤ i) (upper : i < 1328) :
    FivePackedReplay.Through1328.observe i = (Through1328Caps i).check := by
  have whereAt : i = 1326 ∨ i = 1327 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1328Segment : ObservedSegment Through1328Caps 1326 1328 FivePackedReplay.Through1328.initial FivePackedReplay.Through1328.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1328.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1328.replay Through1328Agreement

private noncomputable def Through1330Caps : ℕ → Limits
  | 1328 => FivePackedReplay.Through1330.caps1328
  | 1329 => FivePackedReplay.Through1330.caps1329
  | _ => ⟨0, 0⟩

private theorem Through1330Agreement (i : ℕ) (lower : 1328 ≤ i) (upper : i < 1330) :
    FivePackedReplay.Through1330.observe i = (Through1330Caps i).check := by
  have whereAt : i = 1328 ∨ i = 1329 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1330Segment : ObservedSegment Through1330Caps 1328 1330 FivePackedReplay.Through1330.initial FivePackedReplay.Through1330.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1330.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1330.replay Through1330Agreement

private noncomputable def Through1332Caps : ℕ → Limits
  | 1330 => FivePackedReplay.Through1332.caps1330
  | 1331 => FivePackedReplay.Through1332.caps1331
  | _ => ⟨0, 0⟩

private theorem Through1332Agreement (i : ℕ) (lower : 1330 ≤ i) (upper : i < 1332) :
    FivePackedReplay.Through1332.observe i = (Through1332Caps i).check := by
  have whereAt : i = 1330 ∨ i = 1331 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1332Segment : ObservedSegment Through1332Caps 1330 1332 FivePackedReplay.Through1332.initial FivePackedReplay.Through1332.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1332.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1332.replay Through1332Agreement

private noncomputable def Through1334Caps : ℕ → Limits
  | 1332 => FivePackedReplay.Through1334.caps1332
  | 1333 => FivePackedReplay.Through1334.caps1333
  | _ => ⟨0, 0⟩

private theorem Through1334Agreement (i : ℕ) (lower : 1332 ≤ i) (upper : i < 1334) :
    FivePackedReplay.Through1334.observe i = (Through1334Caps i).check := by
  have whereAt : i = 1332 ∨ i = 1333 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1334Segment : ObservedSegment Through1334Caps 1332 1334 FivePackedReplay.Through1334.initial FivePackedReplay.Through1334.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1334.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1334.replay Through1334Agreement

private noncomputable def Through1336Caps : ℕ → Limits
  | 1334 => FivePackedReplay.Through1336.caps1334
  | 1335 => FivePackedReplay.Through1336.caps1335
  | _ => ⟨0, 0⟩

private theorem Through1336Agreement (i : ℕ) (lower : 1334 ≤ i) (upper : i < 1336) :
    FivePackedReplay.Through1336.observe i = (Through1336Caps i).check := by
  have whereAt : i = 1334 ∨ i = 1335 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1336Segment : ObservedSegment Through1336Caps 1334 1336 FivePackedReplay.Through1336.initial FivePackedReplay.Through1336.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1336.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1336.replay Through1336Agreement

private noncomputable def Through1338Caps : ℕ → Limits
  | 1336 => FivePackedReplay.Through1338.caps1336
  | 1337 => FivePackedReplay.Through1338.caps1337
  | _ => ⟨0, 0⟩

private theorem Through1338Agreement (i : ℕ) (lower : 1336 ≤ i) (upper : i < 1338) :
    FivePackedReplay.Through1338.observe i = (Through1338Caps i).check := by
  have whereAt : i = 1336 ∨ i = 1337 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1338Segment : ObservedSegment Through1338Caps 1336 1338 FivePackedReplay.Through1338.initial FivePackedReplay.Through1338.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1338.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1338.replay Through1338Agreement

private noncomputable def Through1340Caps : ℕ → Limits
  | 1338 => FivePackedReplay.Through1340.caps1338
  | 1339 => FivePackedReplay.Through1340.caps1339
  | _ => ⟨0, 0⟩

private theorem Through1340Agreement (i : ℕ) (lower : 1338 ≤ i) (upper : i < 1340) :
    FivePackedReplay.Through1340.observe i = (Through1340Caps i).check := by
  have whereAt : i = 1338 ∨ i = 1339 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1340Segment : ObservedSegment Through1340Caps 1338 1340 FivePackedReplay.Through1340.initial FivePackedReplay.Through1340.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1340.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1340.replay Through1340Agreement

private noncomputable def Through1342Caps : ℕ → Limits
  | 1340 => FivePackedReplay.Through1342.caps1340
  | 1341 => FivePackedReplay.Through1342.caps1341
  | _ => ⟨0, 0⟩

private theorem Through1342Agreement (i : ℕ) (lower : 1340 ≤ i) (upper : i < 1342) :
    FivePackedReplay.Through1342.observe i = (Through1342Caps i).check := by
  have whereAt : i = 1340 ∨ i = 1341 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1342Segment : ObservedSegment Through1342Caps 1340 1342 FivePackedReplay.Through1342.initial FivePackedReplay.Through1342.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1342.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1342.replay Through1342Agreement

private noncomputable def Through1344Caps : ℕ → Limits
  | 1342 => FivePackedReplay.Through1344.caps1342
  | 1343 => FivePackedReplay.Through1344.caps1343
  | _ => ⟨0, 0⟩

private theorem Through1344Agreement (i : ℕ) (lower : 1342 ≤ i) (upper : i < 1344) :
    FivePackedReplay.Through1344.observe i = (Through1344Caps i).check := by
  have whereAt : i = 1342 ∨ i = 1343 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1344Segment : ObservedSegment Through1344Caps 1342 1344 FivePackedReplay.Through1344.initial FivePackedReplay.Through1344.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1344.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1344.replay Through1344Agreement

private noncomputable def Through1346Caps : ℕ → Limits
  | 1344 => FivePackedReplay.Through1346.caps1344
  | 1345 => FivePackedReplay.Through1346.caps1345
  | _ => ⟨0, 0⟩

private theorem Through1346Agreement (i : ℕ) (lower : 1344 ≤ i) (upper : i < 1346) :
    FivePackedReplay.Through1346.observe i = (Through1346Caps i).check := by
  have whereAt : i = 1344 ∨ i = 1345 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1346Segment : ObservedSegment Through1346Caps 1344 1346 FivePackedReplay.Through1346.initial FivePackedReplay.Through1346.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1346.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1346.replay Through1346Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1322 (splitLimits 1310 (splitLimits 1304 (splitLimits 1300 Through1300Caps (splitLimits 1302 Through1302Caps Through1304Caps)) (splitLimits 1306 Through1306Caps (splitLimits 1308 Through1308Caps Through1310Caps))) (splitLimits 1316 (splitLimits 1312 Through1312Caps (splitLimits 1314 Through1314Caps Through1316Caps)) (splitLimits 1318 Through1318Caps (splitLimits 1320 Through1320Caps Through1322Caps)))) (splitLimits 1334 (splitLimits 1328 (splitLimits 1324 Through1324Caps (splitLimits 1326 Through1326Caps Through1328Caps)) (splitLimits 1330 Through1330Caps (splitLimits 1332 Through1332Caps Through1334Caps))) (splitLimits 1340 (splitLimits 1336 Through1336Caps (splitLimits 1338 Through1338Caps Through1340Caps)) (splitLimits 1342 Through1342Caps (splitLimits 1344 Through1344Caps Through1346Caps)))))

theorem segment : ObservedSegment limits 1298 1346
    FivePackedReplay.Through1300.initial FivePackedReplay.Through1346.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1300Segment (ObservedSegment.join Through1302Segment Through1304Segment)) (ObservedSegment.join Through1306Segment (ObservedSegment.join Through1308Segment Through1310Segment))) (ObservedSegment.join (ObservedSegment.join Through1312Segment (ObservedSegment.join Through1314Segment Through1316Segment)) (ObservedSegment.join Through1318Segment (ObservedSegment.join Through1320Segment Through1322Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1324Segment (ObservedSegment.join Through1326Segment Through1328Segment)) (ObservedSegment.join Through1330Segment (ObservedSegment.join Through1332Segment Through1334Segment))) (ObservedSegment.join (ObservedSegment.join Through1336Segment (ObservedSegment.join Through1338Segment Through1340Segment)) (ObservedSegment.join Through1342Segment (ObservedSegment.join Through1344Segment Through1346Segment)))))

end FiveObservedChunk1346
