import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1396
import Through1398
import Through1400
import Through1402
import Through1404
import Through1406
import Through1408
import Through1410
import Through1412
import Through1414
import Through1416
import Through1418
import Through1420
import Through1422
import Through1424
import Through1426
import Through1428
import Through1430
import Through1432
import Through1434
import Through1436
import Through1438
import Through1440
import Through1442
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1442

private noncomputable def Through1396Caps : ℕ → Limits
  | 1394 => FivePackedReplay.Through1396.caps1394
  | 1395 => FivePackedReplay.Through1396.caps1395
  | _ => ⟨0, 0⟩

private theorem Through1396Agreement (i : ℕ) (lower : 1394 ≤ i) (upper : i < 1396) :
    FivePackedReplay.Through1396.observe i = (Through1396Caps i).check := by
  have whereAt : i = 1394 ∨ i = 1395 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1396Segment : ObservedSegment Through1396Caps 1394 1396 FivePackedReplay.Through1396.initial FivePackedReplay.Through1396.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1396.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1396.replay Through1396Agreement

private noncomputable def Through1398Caps : ℕ → Limits
  | 1396 => FivePackedReplay.Through1398.caps1396
  | 1397 => FivePackedReplay.Through1398.caps1397
  | _ => ⟨0, 0⟩

private theorem Through1398Agreement (i : ℕ) (lower : 1396 ≤ i) (upper : i < 1398) :
    FivePackedReplay.Through1398.observe i = (Through1398Caps i).check := by
  have whereAt : i = 1396 ∨ i = 1397 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1398Segment : ObservedSegment Through1398Caps 1396 1398 FivePackedReplay.Through1398.initial FivePackedReplay.Through1398.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1398.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1398.replay Through1398Agreement

private noncomputable def Through1400Caps : ℕ → Limits
  | 1398 => FivePackedReplay.Through1400.caps1398
  | 1399 => FivePackedReplay.Through1400.caps1399
  | _ => ⟨0, 0⟩

private theorem Through1400Agreement (i : ℕ) (lower : 1398 ≤ i) (upper : i < 1400) :
    FivePackedReplay.Through1400.observe i = (Through1400Caps i).check := by
  have whereAt : i = 1398 ∨ i = 1399 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1400Segment : ObservedSegment Through1400Caps 1398 1400 FivePackedReplay.Through1400.initial FivePackedReplay.Through1400.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1400.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1400.replay Through1400Agreement

private noncomputable def Through1402Caps : ℕ → Limits
  | 1400 => FivePackedReplay.Through1402.caps1400
  | 1401 => FivePackedReplay.Through1402.caps1401
  | _ => ⟨0, 0⟩

private theorem Through1402Agreement (i : ℕ) (lower : 1400 ≤ i) (upper : i < 1402) :
    FivePackedReplay.Through1402.observe i = (Through1402Caps i).check := by
  have whereAt : i = 1400 ∨ i = 1401 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1402Segment : ObservedSegment Through1402Caps 1400 1402 FivePackedReplay.Through1402.initial FivePackedReplay.Through1402.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1402.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1402.replay Through1402Agreement

private noncomputable def Through1404Caps : ℕ → Limits
  | 1402 => FivePackedReplay.Through1404.caps1402
  | 1403 => FivePackedReplay.Through1404.caps1403
  | _ => ⟨0, 0⟩

private theorem Through1404Agreement (i : ℕ) (lower : 1402 ≤ i) (upper : i < 1404) :
    FivePackedReplay.Through1404.observe i = (Through1404Caps i).check := by
  have whereAt : i = 1402 ∨ i = 1403 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1404Segment : ObservedSegment Through1404Caps 1402 1404 FivePackedReplay.Through1404.initial FivePackedReplay.Through1404.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1404.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1404.replay Through1404Agreement

private noncomputable def Through1406Caps : ℕ → Limits
  | 1404 => FivePackedReplay.Through1406.caps1404
  | 1405 => FivePackedReplay.Through1406.caps1405
  | _ => ⟨0, 0⟩

private theorem Through1406Agreement (i : ℕ) (lower : 1404 ≤ i) (upper : i < 1406) :
    FivePackedReplay.Through1406.observe i = (Through1406Caps i).check := by
  have whereAt : i = 1404 ∨ i = 1405 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1406Segment : ObservedSegment Through1406Caps 1404 1406 FivePackedReplay.Through1406.initial FivePackedReplay.Through1406.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1406.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1406.replay Through1406Agreement

private noncomputable def Through1408Caps : ℕ → Limits
  | 1406 => FivePackedReplay.Through1408.caps1406
  | 1407 => FivePackedReplay.Through1408.caps1407
  | _ => ⟨0, 0⟩

private theorem Through1408Agreement (i : ℕ) (lower : 1406 ≤ i) (upper : i < 1408) :
    FivePackedReplay.Through1408.observe i = (Through1408Caps i).check := by
  have whereAt : i = 1406 ∨ i = 1407 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1408Segment : ObservedSegment Through1408Caps 1406 1408 FivePackedReplay.Through1408.initial FivePackedReplay.Through1408.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1408.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1408.replay Through1408Agreement

private noncomputable def Through1410Caps : ℕ → Limits
  | 1408 => FivePackedReplay.Through1410.caps1408
  | 1409 => FivePackedReplay.Through1410.caps1409
  | _ => ⟨0, 0⟩

private theorem Through1410Agreement (i : ℕ) (lower : 1408 ≤ i) (upper : i < 1410) :
    FivePackedReplay.Through1410.observe i = (Through1410Caps i).check := by
  have whereAt : i = 1408 ∨ i = 1409 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1410Segment : ObservedSegment Through1410Caps 1408 1410 FivePackedReplay.Through1410.initial FivePackedReplay.Through1410.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1410.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1410.replay Through1410Agreement

private noncomputable def Through1412Caps : ℕ → Limits
  | 1410 => FivePackedReplay.Through1412.caps1410
  | 1411 => FivePackedReplay.Through1412.caps1411
  | _ => ⟨0, 0⟩

private theorem Through1412Agreement (i : ℕ) (lower : 1410 ≤ i) (upper : i < 1412) :
    FivePackedReplay.Through1412.observe i = (Through1412Caps i).check := by
  have whereAt : i = 1410 ∨ i = 1411 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1412Segment : ObservedSegment Through1412Caps 1410 1412 FivePackedReplay.Through1412.initial FivePackedReplay.Through1412.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1412.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1412.replay Through1412Agreement

private noncomputable def Through1414Caps : ℕ → Limits
  | 1412 => FivePackedReplay.Through1414.caps1412
  | 1413 => FivePackedReplay.Through1414.caps1413
  | _ => ⟨0, 0⟩

private theorem Through1414Agreement (i : ℕ) (lower : 1412 ≤ i) (upper : i < 1414) :
    FivePackedReplay.Through1414.observe i = (Through1414Caps i).check := by
  have whereAt : i = 1412 ∨ i = 1413 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1414Segment : ObservedSegment Through1414Caps 1412 1414 FivePackedReplay.Through1414.initial FivePackedReplay.Through1414.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1414.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1414.replay Through1414Agreement

private noncomputable def Through1416Caps : ℕ → Limits
  | 1414 => FivePackedReplay.Through1416.caps1414
  | 1415 => FivePackedReplay.Through1416.caps1415
  | _ => ⟨0, 0⟩

private theorem Through1416Agreement (i : ℕ) (lower : 1414 ≤ i) (upper : i < 1416) :
    FivePackedReplay.Through1416.observe i = (Through1416Caps i).check := by
  have whereAt : i = 1414 ∨ i = 1415 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1416Segment : ObservedSegment Through1416Caps 1414 1416 FivePackedReplay.Through1416.initial FivePackedReplay.Through1416.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1416.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1416.replay Through1416Agreement

private noncomputable def Through1418Caps : ℕ → Limits
  | 1416 => FivePackedReplay.Through1418.caps1416
  | 1417 => FivePackedReplay.Through1418.caps1417
  | _ => ⟨0, 0⟩

private theorem Through1418Agreement (i : ℕ) (lower : 1416 ≤ i) (upper : i < 1418) :
    FivePackedReplay.Through1418.observe i = (Through1418Caps i).check := by
  have whereAt : i = 1416 ∨ i = 1417 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1418Segment : ObservedSegment Through1418Caps 1416 1418 FivePackedReplay.Through1418.initial FivePackedReplay.Through1418.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1418.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1418.replay Through1418Agreement

private noncomputable def Through1420Caps : ℕ → Limits
  | 1418 => FivePackedReplay.Through1420.caps1418
  | 1419 => FivePackedReplay.Through1420.caps1419
  | _ => ⟨0, 0⟩

private theorem Through1420Agreement (i : ℕ) (lower : 1418 ≤ i) (upper : i < 1420) :
    FivePackedReplay.Through1420.observe i = (Through1420Caps i).check := by
  have whereAt : i = 1418 ∨ i = 1419 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1420Segment : ObservedSegment Through1420Caps 1418 1420 FivePackedReplay.Through1420.initial FivePackedReplay.Through1420.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1420.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1420.replay Through1420Agreement

private noncomputable def Through1422Caps : ℕ → Limits
  | 1420 => FivePackedReplay.Through1422.caps1420
  | 1421 => FivePackedReplay.Through1422.caps1421
  | _ => ⟨0, 0⟩

private theorem Through1422Agreement (i : ℕ) (lower : 1420 ≤ i) (upper : i < 1422) :
    FivePackedReplay.Through1422.observe i = (Through1422Caps i).check := by
  have whereAt : i = 1420 ∨ i = 1421 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1422Segment : ObservedSegment Through1422Caps 1420 1422 FivePackedReplay.Through1422.initial FivePackedReplay.Through1422.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1422.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1422.replay Through1422Agreement

private noncomputable def Through1424Caps : ℕ → Limits
  | 1422 => FivePackedReplay.Through1424.caps1422
  | 1423 => FivePackedReplay.Through1424.caps1423
  | _ => ⟨0, 0⟩

private theorem Through1424Agreement (i : ℕ) (lower : 1422 ≤ i) (upper : i < 1424) :
    FivePackedReplay.Through1424.observe i = (Through1424Caps i).check := by
  have whereAt : i = 1422 ∨ i = 1423 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1424Segment : ObservedSegment Through1424Caps 1422 1424 FivePackedReplay.Through1424.initial FivePackedReplay.Through1424.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1424.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1424.replay Through1424Agreement

private noncomputable def Through1426Caps : ℕ → Limits
  | 1424 => FivePackedReplay.Through1426.caps1424
  | 1425 => FivePackedReplay.Through1426.caps1425
  | _ => ⟨0, 0⟩

private theorem Through1426Agreement (i : ℕ) (lower : 1424 ≤ i) (upper : i < 1426) :
    FivePackedReplay.Through1426.observe i = (Through1426Caps i).check := by
  have whereAt : i = 1424 ∨ i = 1425 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1426Segment : ObservedSegment Through1426Caps 1424 1426 FivePackedReplay.Through1426.initial FivePackedReplay.Through1426.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1426.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1426.replay Through1426Agreement

private noncomputable def Through1428Caps : ℕ → Limits
  | 1426 => FivePackedReplay.Through1428.caps1426
  | 1427 => FivePackedReplay.Through1428.caps1427
  | _ => ⟨0, 0⟩

private theorem Through1428Agreement (i : ℕ) (lower : 1426 ≤ i) (upper : i < 1428) :
    FivePackedReplay.Through1428.observe i = (Through1428Caps i).check := by
  have whereAt : i = 1426 ∨ i = 1427 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1428Segment : ObservedSegment Through1428Caps 1426 1428 FivePackedReplay.Through1428.initial FivePackedReplay.Through1428.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1428.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1428.replay Through1428Agreement

private noncomputable def Through1430Caps : ℕ → Limits
  | 1428 => FivePackedReplay.Through1430.caps1428
  | 1429 => FivePackedReplay.Through1430.caps1429
  | _ => ⟨0, 0⟩

private theorem Through1430Agreement (i : ℕ) (lower : 1428 ≤ i) (upper : i < 1430) :
    FivePackedReplay.Through1430.observe i = (Through1430Caps i).check := by
  have whereAt : i = 1428 ∨ i = 1429 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1430Segment : ObservedSegment Through1430Caps 1428 1430 FivePackedReplay.Through1430.initial FivePackedReplay.Through1430.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1430.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1430.replay Through1430Agreement

private noncomputable def Through1432Caps : ℕ → Limits
  | 1430 => FivePackedReplay.Through1432.caps1430
  | 1431 => FivePackedReplay.Through1432.caps1431
  | _ => ⟨0, 0⟩

private theorem Through1432Agreement (i : ℕ) (lower : 1430 ≤ i) (upper : i < 1432) :
    FivePackedReplay.Through1432.observe i = (Through1432Caps i).check := by
  have whereAt : i = 1430 ∨ i = 1431 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1432Segment : ObservedSegment Through1432Caps 1430 1432 FivePackedReplay.Through1432.initial FivePackedReplay.Through1432.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1432.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1432.replay Through1432Agreement

private noncomputable def Through1434Caps : ℕ → Limits
  | 1432 => FivePackedReplay.Through1434.caps1432
  | 1433 => FivePackedReplay.Through1434.caps1433
  | _ => ⟨0, 0⟩

private theorem Through1434Agreement (i : ℕ) (lower : 1432 ≤ i) (upper : i < 1434) :
    FivePackedReplay.Through1434.observe i = (Through1434Caps i).check := by
  have whereAt : i = 1432 ∨ i = 1433 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1434Segment : ObservedSegment Through1434Caps 1432 1434 FivePackedReplay.Through1434.initial FivePackedReplay.Through1434.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1434.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1434.replay Through1434Agreement

private noncomputable def Through1436Caps : ℕ → Limits
  | 1434 => FivePackedReplay.Through1436.caps1434
  | 1435 => FivePackedReplay.Through1436.caps1435
  | _ => ⟨0, 0⟩

private theorem Through1436Agreement (i : ℕ) (lower : 1434 ≤ i) (upper : i < 1436) :
    FivePackedReplay.Through1436.observe i = (Through1436Caps i).check := by
  have whereAt : i = 1434 ∨ i = 1435 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1436Segment : ObservedSegment Through1436Caps 1434 1436 FivePackedReplay.Through1436.initial FivePackedReplay.Through1436.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1436.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1436.replay Through1436Agreement

private noncomputable def Through1438Caps : ℕ → Limits
  | 1436 => FivePackedReplay.Through1438.caps1436
  | 1437 => FivePackedReplay.Through1438.caps1437
  | _ => ⟨0, 0⟩

private theorem Through1438Agreement (i : ℕ) (lower : 1436 ≤ i) (upper : i < 1438) :
    FivePackedReplay.Through1438.observe i = (Through1438Caps i).check := by
  have whereAt : i = 1436 ∨ i = 1437 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1438Segment : ObservedSegment Through1438Caps 1436 1438 FivePackedReplay.Through1438.initial FivePackedReplay.Through1438.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1438.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1438.replay Through1438Agreement

private noncomputable def Through1440Caps : ℕ → Limits
  | 1438 => FivePackedReplay.Through1440.caps1438
  | 1439 => FivePackedReplay.Through1440.caps1439
  | _ => ⟨0, 0⟩

private theorem Through1440Agreement (i : ℕ) (lower : 1438 ≤ i) (upper : i < 1440) :
    FivePackedReplay.Through1440.observe i = (Through1440Caps i).check := by
  have whereAt : i = 1438 ∨ i = 1439 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1440Segment : ObservedSegment Through1440Caps 1438 1440 FivePackedReplay.Through1440.initial FivePackedReplay.Through1440.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1440.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1440.replay Through1440Agreement

private noncomputable def Through1442Caps : ℕ → Limits
  | 1440 => FivePackedReplay.Through1442.caps1440
  | 1441 => FivePackedReplay.Through1442.caps1441
  | _ => ⟨0, 0⟩

private theorem Through1442Agreement (i : ℕ) (lower : 1440 ≤ i) (upper : i < 1442) :
    FivePackedReplay.Through1442.observe i = (Through1442Caps i).check := by
  have whereAt : i = 1440 ∨ i = 1441 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1442Segment : ObservedSegment Through1442Caps 1440 1442 FivePackedReplay.Through1442.initial FivePackedReplay.Through1442.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1442.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1442.replay Through1442Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 1418 (splitLimits 1406 (splitLimits 1400 (splitLimits 1396 Through1396Caps (splitLimits 1398 Through1398Caps Through1400Caps)) (splitLimits 1402 Through1402Caps (splitLimits 1404 Through1404Caps Through1406Caps))) (splitLimits 1412 (splitLimits 1408 Through1408Caps (splitLimits 1410 Through1410Caps Through1412Caps)) (splitLimits 1414 Through1414Caps (splitLimits 1416 Through1416Caps Through1418Caps)))) (splitLimits 1430 (splitLimits 1424 (splitLimits 1420 Through1420Caps (splitLimits 1422 Through1422Caps Through1424Caps)) (splitLimits 1426 Through1426Caps (splitLimits 1428 Through1428Caps Through1430Caps))) (splitLimits 1436 (splitLimits 1432 Through1432Caps (splitLimits 1434 Through1434Caps Through1436Caps)) (splitLimits 1438 Through1438Caps (splitLimits 1440 Through1440Caps Through1442Caps)))))

theorem segment : ObservedSegment limits 1394 1442
    FivePackedReplay.Through1396.initial FivePackedReplay.Through1442.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1396Segment (ObservedSegment.join Through1398Segment Through1400Segment)) (ObservedSegment.join Through1402Segment (ObservedSegment.join Through1404Segment Through1406Segment))) (ObservedSegment.join (ObservedSegment.join Through1408Segment (ObservedSegment.join Through1410Segment Through1412Segment)) (ObservedSegment.join Through1414Segment (ObservedSegment.join Through1416Segment Through1418Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through1420Segment (ObservedSegment.join Through1422Segment Through1424Segment)) (ObservedSegment.join Through1426Segment (ObservedSegment.join Through1428Segment Through1430Segment))) (ObservedSegment.join (ObservedSegment.join Through1432Segment (ObservedSegment.join Through1434Segment Through1436Segment)) (ObservedSegment.join Through1438Segment (ObservedSegment.join Through1440Segment Through1442Segment)))))

end FiveObservedChunk1442
