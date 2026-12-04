import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1348
import Through1350
import Through1352
import Through1354
import Through1356
import Through1358
import Through1360
import Through1362
import Through1364
import Through1366
import Through1368
import Through1370
import Through1372
import Through1374
import Through1376
import Through1378
import Through1380
import Through1382
import Through1384
import Through1386
import Through1388
import Through1390
import Through1392
import Through1394
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1394

private noncomputable def Through1348Caps : ℕ → Limits
  | 1346 => FivePackedReplay.Through1348.caps1346
  | 1347 => FivePackedReplay.Through1348.caps1347
  | _ => ⟨0, 0⟩

private theorem Through1348Agreement (i : ℕ) (lower : 1346 ≤ i) (upper : i < 1348) :
    FivePackedReplay.Through1348.observe i = (Through1348Caps i).check := by
  have whereAt : i = 1346 ∨ i = 1347 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1348Segment : ObservedSegment Through1348Caps 1346 1348 FivePackedReplay.Through1348.initial FivePackedReplay.Through1348.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1348.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1348.replay Through1348Agreement

private noncomputable def Through1350Caps : ℕ → Limits
  | 1348 => FivePackedReplay.Through1350.caps1348
  | 1349 => FivePackedReplay.Through1350.caps1349
  | _ => ⟨0, 0⟩

private theorem Through1350Agreement (i : ℕ) (lower : 1348 ≤ i) (upper : i < 1350) :
    FivePackedReplay.Through1350.observe i = (Through1350Caps i).check := by
  have whereAt : i = 1348 ∨ i = 1349 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1350Segment : ObservedSegment Through1350Caps 1348 1350 FivePackedReplay.Through1350.initial FivePackedReplay.Through1350.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1350.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1350.replay Through1350Agreement

private noncomputable def Through1352Caps : ℕ → Limits
  | 1350 => FivePackedReplay.Through1352.caps1350
  | 1351 => FivePackedReplay.Through1352.caps1351
  | _ => ⟨0, 0⟩

private theorem Through1352Agreement (i : ℕ) (lower : 1350 ≤ i) (upper : i < 1352) :
    FivePackedReplay.Through1352.observe i = (Through1352Caps i).check := by
  have whereAt : i = 1350 ∨ i = 1351 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1352Segment : ObservedSegment Through1352Caps 1350 1352 FivePackedReplay.Through1352.initial FivePackedReplay.Through1352.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1352.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1352.replay Through1352Agreement

private noncomputable def Through1354Caps : ℕ → Limits
  | 1352 => FivePackedReplay.Through1354.caps1352
  | 1353 => FivePackedReplay.Through1354.caps1353
  | _ => ⟨0, 0⟩

private theorem Through1354Agreement (i : ℕ) (lower : 1352 ≤ i) (upper : i < 1354) :
    FivePackedReplay.Through1354.observe i = (Through1354Caps i).check := by
  have whereAt : i = 1352 ∨ i = 1353 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1354Segment : ObservedSegment Through1354Caps 1352 1354 FivePackedReplay.Through1354.initial FivePackedReplay.Through1354.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1354.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1354.replay Through1354Agreement

private noncomputable def Through1356Caps : ℕ → Limits
  | 1354 => FivePackedReplay.Through1356.caps1354
  | 1355 => FivePackedReplay.Through1356.caps1355
  | _ => ⟨0, 0⟩

private theorem Through1356Agreement (i : ℕ) (lower : 1354 ≤ i) (upper : i < 1356) :
    FivePackedReplay.Through1356.observe i = (Through1356Caps i).check := by
  have whereAt : i = 1354 ∨ i = 1355 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1356Segment : ObservedSegment Through1356Caps 1354 1356 FivePackedReplay.Through1356.initial FivePackedReplay.Through1356.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1356.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1356.replay Through1356Agreement

private noncomputable def Through1358Caps : ℕ → Limits
  | 1356 => FivePackedReplay.Through1358.caps1356
  | 1357 => FivePackedReplay.Through1358.caps1357
  | _ => ⟨0, 0⟩

private theorem Through1358Agreement (i : ℕ) (lower : 1356 ≤ i) (upper : i < 1358) :
    FivePackedReplay.Through1358.observe i = (Through1358Caps i).check := by
  have whereAt : i = 1356 ∨ i = 1357 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1358Segment : ObservedSegment Through1358Caps 1356 1358 FivePackedReplay.Through1358.initial FivePackedReplay.Through1358.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1358.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1358.replay Through1358Agreement

private noncomputable def Through1360Caps : ℕ → Limits
  | 1358 => FivePackedReplay.Through1360.caps1358
  | 1359 => FivePackedReplay.Through1360.caps1359
  | _ => ⟨0, 0⟩

private theorem Through1360Agreement (i : ℕ) (lower : 1358 ≤ i) (upper : i < 1360) :
    FivePackedReplay.Through1360.observe i = (Through1360Caps i).check := by
  have whereAt : i = 1358 ∨ i = 1359 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1360Segment : ObservedSegment Through1360Caps 1358 1360 FivePackedReplay.Through1360.initial FivePackedReplay.Through1360.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1360.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1360.replay Through1360Agreement

private noncomputable def Through1362Caps : ℕ → Limits
  | 1360 => FivePackedReplay.Through1362.caps1360
  | 1361 => FivePackedReplay.Through1362.caps1361
  | _ => ⟨0, 0⟩

private theorem Through1362Agreement (i : ℕ) (lower : 1360 ≤ i) (upper : i < 1362) :
    FivePackedReplay.Through1362.observe i = (Through1362Caps i).check := by
  have whereAt : i = 1360 ∨ i = 1361 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1362Segment : ObservedSegment Through1362Caps 1360 1362 FivePackedReplay.Through1362.initial FivePackedReplay.Through1362.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1362.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1362.replay Through1362Agreement

private noncomputable def Through1364Caps : ℕ → Limits
  | 1362 => FivePackedReplay.Through1364.caps1362
  | 1363 => FivePackedReplay.Through1364.caps1363
  | _ => ⟨0, 0⟩

private theorem Through1364Agreement (i : ℕ) (lower : 1362 ≤ i) (upper : i < 1364) :
    FivePackedReplay.Through1364.observe i = (Through1364Caps i).check := by
  have whereAt : i = 1362 ∨ i = 1363 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1364Segment : ObservedSegment Through1364Caps 1362 1364 FivePackedReplay.Through1364.initial FivePackedReplay.Through1364.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1364.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1364.replay Through1364Agreement

private noncomputable def Through1366Caps : ℕ → Limits
  | 1364 => FivePackedReplay.Through1366.caps1364
  | 1365 => FivePackedReplay.Through1366.caps1365
  | _ => ⟨0, 0⟩

private theorem Through1366Agreement (i : ℕ) (lower : 1364 ≤ i) (upper : i < 1366) :
    FivePackedReplay.Through1366.observe i = (Through1366Caps i).check := by
  have whereAt : i = 1364 ∨ i = 1365 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1366Segment : ObservedSegment Through1366Caps 1364 1366 FivePackedReplay.Through1366.initial FivePackedReplay.Through1366.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1366.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1366.replay Through1366Agreement

private noncomputable def Through1368Caps : ℕ → Limits
  | 1366 => FivePackedReplay.Through1368.caps1366
  | 1367 => FivePackedReplay.Through1368.caps1367
  | _ => ⟨0, 0⟩

private theorem Through1368Agreement (i : ℕ) (lower : 1366 ≤ i) (upper : i < 1368) :
    FivePackedReplay.Through1368.observe i = (Through1368Caps i).check := by
  have whereAt : i = 1366 ∨ i = 1367 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1368Segment : ObservedSegment Through1368Caps 1366 1368 FivePackedReplay.Through1368.initial FivePackedReplay.Through1368.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1368.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1368.replay Through1368Agreement

private noncomputable def Through1370Caps : ℕ → Limits
  | 1368 => FivePackedReplay.Through1370.caps1368
  | 1369 => FivePackedReplay.Through1370.caps1369
  | _ => ⟨0, 0⟩

private theorem Through1370Agreement (i : ℕ) (lower : 1368 ≤ i) (upper : i < 1370) :
    FivePackedReplay.Through1370.observe i = (Through1370Caps i).check := by
  have whereAt : i = 1368 ∨ i = 1369 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1370Segment : ObservedSegment Through1370Caps 1368 1370 FivePackedReplay.Through1370.initial FivePackedReplay.Through1370.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1370.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1370.replay Through1370Agreement

private noncomputable def Through1372Caps : ℕ → Limits
  | 1370 => FivePackedReplay.Through1372.caps1370
  | 1371 => FivePackedReplay.Through1372.caps1371
  | _ => ⟨0, 0⟩

private theorem Through1372Agreement (i : ℕ) (lower : 1370 ≤ i) (upper : i < 1372) :
    FivePackedReplay.Through1372.observe i = (Through1372Caps i).check := by
  have whereAt : i = 1370 ∨ i = 1371 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1372Segment : ObservedSegment Through1372Caps 1370 1372 FivePackedReplay.Through1372.initial FivePackedReplay.Through1372.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1372.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1372.replay Through1372Agreement

private noncomputable def Through1374Caps : ℕ → Limits
  | 1372 => FivePackedReplay.Through1374.caps1372
  | 1373 => FivePackedReplay.Through1374.caps1373
  | _ => ⟨0, 0⟩

private theorem Through1374Agreement (i : ℕ) (lower : 1372 ≤ i) (upper : i < 1374) :
    FivePackedReplay.Through1374.observe i = (Through1374Caps i).check := by
  have whereAt : i = 1372 ∨ i = 1373 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1374Segment : ObservedSegment Through1374Caps 1372 1374 FivePackedReplay.Through1374.initial FivePackedReplay.Through1374.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1374.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1374.replay Through1374Agreement

private noncomputable def Through1376Caps : ℕ → Limits
  | 1374 => FivePackedReplay.Through1376.caps1374
  | 1375 => FivePackedReplay.Through1376.caps1375
  | _ => ⟨0, 0⟩

private theorem Through1376Agreement (i : ℕ) (lower : 1374 ≤ i) (upper : i < 1376) :
    FivePackedReplay.Through1376.observe i = (Through1376Caps i).check := by
  have whereAt : i = 1374 ∨ i = 1375 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1376Segment : ObservedSegment Through1376Caps 1374 1376 FivePackedReplay.Through1376.initial FivePackedReplay.Through1376.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1376.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1376.replay Through1376Agreement

private noncomputable def Through1378Caps : ℕ → Limits
  | 1376 => FivePackedReplay.Through1378.caps1376
  | 1377 => FivePackedReplay.Through1378.caps1377
  | _ => ⟨0, 0⟩

private theorem Through1378Agreement (i : ℕ) (lower : 1376 ≤ i) (upper : i < 1378) :
    FivePackedReplay.Through1378.observe i = (Through1378Caps i).check := by
  have whereAt : i = 1376 ∨ i = 1377 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1378Segment : ObservedSegment Through1378Caps 1376 1378 FivePackedReplay.Through1378.initial FivePackedReplay.Through1378.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1378.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1378.replay Through1378Agreement

private noncomputable def Through1380Caps : ℕ → Limits
  | 1378 => FivePackedReplay.Through1380.caps1378
  | 1379 => FivePackedReplay.Through1380.caps1379
  | _ => ⟨0, 0⟩

private theorem Through1380Agreement (i : ℕ) (lower : 1378 ≤ i) (upper : i < 1380) :
    FivePackedReplay.Through1380.observe i = (Through1380Caps i).check := by
  have whereAt : i = 1378 ∨ i = 1379 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1380Segment : ObservedSegment Through1380Caps 1378 1380 FivePackedReplay.Through1380.initial FivePackedReplay.Through1380.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1380.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1380.replay Through1380Agreement

private noncomputable def Through1382Caps : ℕ → Limits
  | 1380 => FivePackedReplay.Through1382.caps1380
  | 1381 => FivePackedReplay.Through1382.caps1381
  | _ => ⟨0, 0⟩

private theorem Through1382Agreement (i : ℕ) (lower : 1380 ≤ i) (upper : i < 1382) :
    FivePackedReplay.Through1382.observe i = (Through1382Caps i).check := by
  have whereAt : i = 1380 ∨ i = 1381 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1382Segment : ObservedSegment Through1382Caps 1380 1382 FivePackedReplay.Through1382.initial FivePackedReplay.Through1382.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1382.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1382.replay Through1382Agreement

private noncomputable def Through1384Caps : ℕ → Limits
  | 1382 => FivePackedReplay.Through1384.caps1382
  | 1383 => FivePackedReplay.Through1384.caps1383
  | _ => ⟨0, 0⟩

private theorem Through1384Agreement (i : ℕ) (lower : 1382 ≤ i) (upper : i < 1384) :
    FivePackedReplay.Through1384.observe i = (Through1384Caps i).check := by
  have whereAt : i = 1382 ∨ i = 1383 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1384Segment : ObservedSegment Through1384Caps 1382 1384 FivePackedReplay.Through1384.initial FivePackedReplay.Through1384.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1384.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1384.replay Through1384Agreement

private noncomputable def Through1386Caps : ℕ → Limits
  | 1384 => FivePackedReplay.Through1386.caps1384
  | 1385 => FivePackedReplay.Through1386.caps1385
  | _ => ⟨0, 0⟩

private theorem Through1386Agreement (i : ℕ) (lower : 1384 ≤ i) (upper : i < 1386) :
    FivePackedReplay.Through1386.observe i = (Through1386Caps i).check := by
  have whereAt : i = 1384 ∨ i = 1385 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1386Segment : ObservedSegment Through1386Caps 1384 1386 FivePackedReplay.Through1386.initial FivePackedReplay.Through1386.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1386.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1386.replay Through1386Agreement

private noncomputable def Through1388Caps : ℕ → Limits
  | 1386 => FivePackedReplay.Through1388.caps1386
  | 1387 => FivePackedReplay.Through1388.caps1387
  | _ => ⟨0, 0⟩

private theorem Through1388Agreement (i : ℕ) (lower : 1386 ≤ i) (upper : i < 1388) :
    FivePackedReplay.Through1388.observe i = (Through1388Caps i).check := by
  have whereAt : i = 1386 ∨ i = 1387 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1388Segment : ObservedSegment Through1388Caps 1386 1388 FivePackedReplay.Through1388.initial FivePackedReplay.Through1388.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1388.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1388.replay Through1388Agreement

private noncomputable def Through1390Caps : ℕ → Limits
  | 1388 => FivePackedReplay.Through1390.caps1388
  | 1389 => FivePackedReplay.Through1390.caps1389
  | _ => ⟨0, 0⟩

private theorem Through1390Agreement (i : ℕ) (lower : 1388 ≤ i) (upper : i < 1390) :
    FivePackedReplay.Through1390.observe i = (Through1390Caps i).check := by
  have whereAt : i = 1388 ∨ i = 1389 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1390Segment : ObservedSegment Through1390Caps 1388 1390 FivePackedReplay.Through1390.initial FivePackedReplay.Through1390.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1390.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1390.replay Through1390Agreement

private noncomputable def Through1392Caps : ℕ → Limits
  | 1390 => FivePackedReplay.Through1392.caps1390
  | 1391 => FivePackedReplay.Through1392.caps1391
  | _ => ⟨0, 0⟩

private theorem Through1392Agreement (i : ℕ) (lower : 1390 ≤ i) (upper : i < 1392) :
    FivePackedReplay.Through1392.observe i = (Through1392Caps i).check := by
  have whereAt : i = 1390 ∨ i = 1391 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1392Segment : ObservedSegment Through1392Caps 1390 1392 FivePackedReplay.Through1392.initial FivePackedReplay.Through1392.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1392.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1392.replay Through1392Agreement

private noncomputable def Through1394Caps : ℕ → Limits
  | 1392 => FivePackedReplay.Through1394.caps1392
  | 1393 => FivePackedReplay.Through1394.caps1393
  | _ => ⟨0, 0⟩

private theorem Through1394Agreement (i : ℕ) (lower : 1392 ≤ i) (upper : i < 1394) :
    FivePackedReplay.Through1394.observe i = (Through1394Caps i).check := by
  have whereAt : i = 1392 ∨ i = 1393 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1394Segment : ObservedSegment Through1394Caps 1392 1394 FivePackedReplay.Through1394.initial FivePackedReplay.Through1394.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1394.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1394.replay Through1394Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1370 (splitLimits 1358 (splitLimits 1352 (splitLimits 1348 Through1348Caps (splitLimits 1350 Through1350Caps Through1352Caps)) (splitLimits 1354 Through1354Caps (splitLimits 1356 Through1356Caps Through1358Caps))) (splitLimits 1364 (splitLimits 1360 Through1360Caps (splitLimits 1362 Through1362Caps Through1364Caps)) (splitLimits 1366 Through1366Caps (splitLimits 1368 Through1368Caps Through1370Caps)))) (splitLimits 1382 (splitLimits 1376 (splitLimits 1372 Through1372Caps (splitLimits 1374 Through1374Caps Through1376Caps)) (splitLimits 1378 Through1378Caps (splitLimits 1380 Through1380Caps Through1382Caps))) (splitLimits 1388 (splitLimits 1384 Through1384Caps (splitLimits 1386 Through1386Caps Through1388Caps)) (splitLimits 1390 Through1390Caps (splitLimits 1392 Through1392Caps Through1394Caps)))))

theorem segment : ObservedSegment limits 1346 1394
    FivePackedReplay.Through1348.initial FivePackedReplay.Through1394.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1348Segment (ObservedSegment.join Through1350Segment Through1352Segment)) (ObservedSegment.join Through1354Segment (ObservedSegment.join Through1356Segment Through1358Segment))) (ObservedSegment.join (ObservedSegment.join Through1360Segment (ObservedSegment.join Through1362Segment Through1364Segment)) (ObservedSegment.join Through1366Segment (ObservedSegment.join Through1368Segment Through1370Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1372Segment (ObservedSegment.join Through1374Segment Through1376Segment)) (ObservedSegment.join Through1378Segment (ObservedSegment.join Through1380Segment Through1382Segment))) (ObservedSegment.join (ObservedSegment.join Through1384Segment (ObservedSegment.join Through1386Segment Through1388Segment)) (ObservedSegment.join Through1390Segment (ObservedSegment.join Through1392Segment Through1394Segment)))))

end FiveObservedChunk1394
