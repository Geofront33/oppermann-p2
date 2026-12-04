import OppermannP2.HalfTerminalFiveObservedAssembly
import Through2392
import Through2394
import Through2396
import Through2398
import Through2400
import Through2402
import Through2404
import Through2406
import Through2408
import Through2410
import Through2412
import Through2414
import Through2416
import Through2418
import Through2420
import Through2422
import Through2424
import Through2426
import Through2428
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk2428

private noncomputable def Through2392Caps : ℕ → Limits
  | 2390 => FivePackedReplay.Through2392.caps2390
  | 2391 => FivePackedReplay.Through2392.caps2391
  | _ => ⟨0, 0⟩

private theorem Through2392Agreement (i : ℕ) (lower : 2390 ≤ i) (upper : i < 2392) :
    FivePackedReplay.Through2392.observe i = (Through2392Caps i).check := by
  have whereAt : i = 2390 ∨ i = 2391 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2392Segment : ObservedSegment Through2392Caps 2390 2392 FivePackedReplay.Through2392.initial FivePackedReplay.Through2392.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2392.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2392.replay Through2392Agreement

private noncomputable def Through2394Caps : ℕ → Limits
  | 2392 => FivePackedReplay.Through2394.caps2392
  | 2393 => FivePackedReplay.Through2394.caps2393
  | _ => ⟨0, 0⟩

private theorem Through2394Agreement (i : ℕ) (lower : 2392 ≤ i) (upper : i < 2394) :
    FivePackedReplay.Through2394.observe i = (Through2394Caps i).check := by
  have whereAt : i = 2392 ∨ i = 2393 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2394Segment : ObservedSegment Through2394Caps 2392 2394 FivePackedReplay.Through2394.initial FivePackedReplay.Through2394.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2394.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2394.replay Through2394Agreement

private noncomputable def Through2396Caps : ℕ → Limits
  | 2394 => FivePackedReplay.Through2396.caps2394
  | 2395 => FivePackedReplay.Through2396.caps2395
  | _ => ⟨0, 0⟩

private theorem Through2396Agreement (i : ℕ) (lower : 2394 ≤ i) (upper : i < 2396) :
    FivePackedReplay.Through2396.observe i = (Through2396Caps i).check := by
  have whereAt : i = 2394 ∨ i = 2395 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2396Segment : ObservedSegment Through2396Caps 2394 2396 FivePackedReplay.Through2396.initial FivePackedReplay.Through2396.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2396.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2396.replay Through2396Agreement

private noncomputable def Through2398Caps : ℕ → Limits
  | 2396 => FivePackedReplay.Through2398.caps2396
  | 2397 => FivePackedReplay.Through2398.caps2397
  | _ => ⟨0, 0⟩

private theorem Through2398Agreement (i : ℕ) (lower : 2396 ≤ i) (upper : i < 2398) :
    FivePackedReplay.Through2398.observe i = (Through2398Caps i).check := by
  have whereAt : i = 2396 ∨ i = 2397 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2398Segment : ObservedSegment Through2398Caps 2396 2398 FivePackedReplay.Through2398.initial FivePackedReplay.Through2398.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2398.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2398.replay Through2398Agreement

private noncomputable def Through2400Caps : ℕ → Limits
  | 2398 => FivePackedReplay.Through2400.caps2398
  | 2399 => FivePackedReplay.Through2400.caps2399
  | _ => ⟨0, 0⟩

private theorem Through2400Agreement (i : ℕ) (lower : 2398 ≤ i) (upper : i < 2400) :
    FivePackedReplay.Through2400.observe i = (Through2400Caps i).check := by
  have whereAt : i = 2398 ∨ i = 2399 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2400Segment : ObservedSegment Through2400Caps 2398 2400 FivePackedReplay.Through2400.initial FivePackedReplay.Through2400.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2400.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2400.replay Through2400Agreement

private noncomputable def Through2402Caps : ℕ → Limits
  | 2400 => FivePackedReplay.Through2402.caps2400
  | 2401 => FivePackedReplay.Through2402.caps2401
  | _ => ⟨0, 0⟩

private theorem Through2402Agreement (i : ℕ) (lower : 2400 ≤ i) (upper : i < 2402) :
    FivePackedReplay.Through2402.observe i = (Through2402Caps i).check := by
  have whereAt : i = 2400 ∨ i = 2401 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2402Segment : ObservedSegment Through2402Caps 2400 2402 FivePackedReplay.Through2402.initial FivePackedReplay.Through2402.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2402.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2402.replay Through2402Agreement

private noncomputable def Through2404Caps : ℕ → Limits
  | 2402 => FivePackedReplay.Through2404.caps2402
  | 2403 => FivePackedReplay.Through2404.caps2403
  | _ => ⟨0, 0⟩

private theorem Through2404Agreement (i : ℕ) (lower : 2402 ≤ i) (upper : i < 2404) :
    FivePackedReplay.Through2404.observe i = (Through2404Caps i).check := by
  have whereAt : i = 2402 ∨ i = 2403 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2404Segment : ObservedSegment Through2404Caps 2402 2404 FivePackedReplay.Through2404.initial FivePackedReplay.Through2404.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2404.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2404.replay Through2404Agreement

private noncomputable def Through2406Caps : ℕ → Limits
  | 2404 => FivePackedReplay.Through2406.caps2404
  | 2405 => FivePackedReplay.Through2406.caps2405
  | _ => ⟨0, 0⟩

private theorem Through2406Agreement (i : ℕ) (lower : 2404 ≤ i) (upper : i < 2406) :
    FivePackedReplay.Through2406.observe i = (Through2406Caps i).check := by
  have whereAt : i = 2404 ∨ i = 2405 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2406Segment : ObservedSegment Through2406Caps 2404 2406 FivePackedReplay.Through2406.initial FivePackedReplay.Through2406.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2406.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2406.replay Through2406Agreement

private noncomputable def Through2408Caps : ℕ → Limits
  | 2406 => FivePackedReplay.Through2408.caps2406
  | 2407 => FivePackedReplay.Through2408.caps2407
  | _ => ⟨0, 0⟩

private theorem Through2408Agreement (i : ℕ) (lower : 2406 ≤ i) (upper : i < 2408) :
    FivePackedReplay.Through2408.observe i = (Through2408Caps i).check := by
  have whereAt : i = 2406 ∨ i = 2407 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2408Segment : ObservedSegment Through2408Caps 2406 2408 FivePackedReplay.Through2408.initial FivePackedReplay.Through2408.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2408.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2408.replay Through2408Agreement

private noncomputable def Through2410Caps : ℕ → Limits
  | 2408 => FivePackedReplay.Through2410.caps2408
  | 2409 => FivePackedReplay.Through2410.caps2409
  | _ => ⟨0, 0⟩

private theorem Through2410Agreement (i : ℕ) (lower : 2408 ≤ i) (upper : i < 2410) :
    FivePackedReplay.Through2410.observe i = (Through2410Caps i).check := by
  have whereAt : i = 2408 ∨ i = 2409 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2410Segment : ObservedSegment Through2410Caps 2408 2410 FivePackedReplay.Through2410.initial FivePackedReplay.Through2410.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2410.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2410.replay Through2410Agreement

private noncomputable def Through2412Caps : ℕ → Limits
  | 2410 => FivePackedReplay.Through2412.caps2410
  | 2411 => FivePackedReplay.Through2412.caps2411
  | _ => ⟨0, 0⟩

private theorem Through2412Agreement (i : ℕ) (lower : 2410 ≤ i) (upper : i < 2412) :
    FivePackedReplay.Through2412.observe i = (Through2412Caps i).check := by
  have whereAt : i = 2410 ∨ i = 2411 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2412Segment : ObservedSegment Through2412Caps 2410 2412 FivePackedReplay.Through2412.initial FivePackedReplay.Through2412.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2412.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2412.replay Through2412Agreement

private noncomputable def Through2414Caps : ℕ → Limits
  | 2412 => FivePackedReplay.Through2414.caps2412
  | 2413 => FivePackedReplay.Through2414.caps2413
  | _ => ⟨0, 0⟩

private theorem Through2414Agreement (i : ℕ) (lower : 2412 ≤ i) (upper : i < 2414) :
    FivePackedReplay.Through2414.observe i = (Through2414Caps i).check := by
  have whereAt : i = 2412 ∨ i = 2413 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2414Segment : ObservedSegment Through2414Caps 2412 2414 FivePackedReplay.Through2414.initial FivePackedReplay.Through2414.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2414.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2414.replay Through2414Agreement

private noncomputable def Through2416Caps : ℕ → Limits
  | 2414 => FivePackedReplay.Through2416.caps2414
  | 2415 => FivePackedReplay.Through2416.caps2415
  | _ => ⟨0, 0⟩

private theorem Through2416Agreement (i : ℕ) (lower : 2414 ≤ i) (upper : i < 2416) :
    FivePackedReplay.Through2416.observe i = (Through2416Caps i).check := by
  have whereAt : i = 2414 ∨ i = 2415 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2416Segment : ObservedSegment Through2416Caps 2414 2416 FivePackedReplay.Through2416.initial FivePackedReplay.Through2416.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2416.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2416.replay Through2416Agreement

private noncomputable def Through2418Caps : ℕ → Limits
  | 2416 => FivePackedReplay.Through2418.caps2416
  | 2417 => FivePackedReplay.Through2418.caps2417
  | _ => ⟨0, 0⟩

private theorem Through2418Agreement (i : ℕ) (lower : 2416 ≤ i) (upper : i < 2418) :
    FivePackedReplay.Through2418.observe i = (Through2418Caps i).check := by
  have whereAt : i = 2416 ∨ i = 2417 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2418Segment : ObservedSegment Through2418Caps 2416 2418 FivePackedReplay.Through2418.initial FivePackedReplay.Through2418.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2418.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2418.replay Through2418Agreement

private noncomputable def Through2420Caps : ℕ → Limits
  | 2418 => FivePackedReplay.Through2420.caps2418
  | 2419 => FivePackedReplay.Through2420.caps2419
  | _ => ⟨0, 0⟩

private theorem Through2420Agreement (i : ℕ) (lower : 2418 ≤ i) (upper : i < 2420) :
    FivePackedReplay.Through2420.observe i = (Through2420Caps i).check := by
  have whereAt : i = 2418 ∨ i = 2419 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2420Segment : ObservedSegment Through2420Caps 2418 2420 FivePackedReplay.Through2420.initial FivePackedReplay.Through2420.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2420.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2420.replay Through2420Agreement

private noncomputable def Through2422Caps : ℕ → Limits
  | 2420 => FivePackedReplay.Through2422.caps2420
  | 2421 => FivePackedReplay.Through2422.caps2421
  | _ => ⟨0, 0⟩

private theorem Through2422Agreement (i : ℕ) (lower : 2420 ≤ i) (upper : i < 2422) :
    FivePackedReplay.Through2422.observe i = (Through2422Caps i).check := by
  have whereAt : i = 2420 ∨ i = 2421 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2422Segment : ObservedSegment Through2422Caps 2420 2422 FivePackedReplay.Through2422.initial FivePackedReplay.Through2422.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2422.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2422.replay Through2422Agreement

private noncomputable def Through2424Caps : ℕ → Limits
  | 2422 => FivePackedReplay.Through2424.caps2422
  | 2423 => FivePackedReplay.Through2424.caps2423
  | _ => ⟨0, 0⟩

private theorem Through2424Agreement (i : ℕ) (lower : 2422 ≤ i) (upper : i < 2424) :
    FivePackedReplay.Through2424.observe i = (Through2424Caps i).check := by
  have whereAt : i = 2422 ∨ i = 2423 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2424Segment : ObservedSegment Through2424Caps 2422 2424 FivePackedReplay.Through2424.initial FivePackedReplay.Through2424.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2424.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2424.replay Through2424Agreement

private noncomputable def Through2426Caps : ℕ → Limits
  | 2424 => FivePackedReplay.Through2426.caps2424
  | 2425 => FivePackedReplay.Through2426.caps2425
  | _ => ⟨0, 0⟩

private theorem Through2426Agreement (i : ℕ) (lower : 2424 ≤ i) (upper : i < 2426) :
    FivePackedReplay.Through2426.observe i = (Through2426Caps i).check := by
  have whereAt : i = 2424 ∨ i = 2425 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2426Segment : ObservedSegment Through2426Caps 2424 2426 FivePackedReplay.Through2426.initial FivePackedReplay.Through2426.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2426.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2426.replay Through2426Agreement

private noncomputable def Through2428Caps : ℕ → Limits
  | 2426 => FivePackedReplay.Through2428.caps2426
  | 2427 => FivePackedReplay.Through2428.caps2427
  | _ => ⟨0, 0⟩

private theorem Through2428Agreement (i : ℕ) (lower : 2426 ≤ i) (upper : i < 2428) :
    FivePackedReplay.Through2428.observe i = (Through2428Caps i).check := by
  have whereAt : i = 2426 ∨ i = 2427 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2428Segment : ObservedSegment Through2428Caps 2426 2428 FivePackedReplay.Through2428.initial FivePackedReplay.Through2428.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2428.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2428.replay Through2428Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 2408 (splitLimits 2398 (splitLimits 2394 (splitLimits 2392 Through2392Caps Through2394Caps) (splitLimits 2396 Through2396Caps Through2398Caps)) (splitLimits 2402 (splitLimits 2400 Through2400Caps Through2402Caps) (splitLimits 2404 Through2404Caps (splitLimits 2406 Through2406Caps Through2408Caps)))) (splitLimits 2418 (splitLimits 2412 (splitLimits 2410 Through2410Caps Through2412Caps) (splitLimits 2414 Through2414Caps (splitLimits 2416 Through2416Caps Through2418Caps))) (splitLimits 2422 (splitLimits 2420 Through2420Caps Through2422Caps) (splitLimits 2424 Through2424Caps (splitLimits 2426 Through2426Caps Through2428Caps)))))

theorem segment : ObservedSegment limits 2390 2428
    FivePackedReplay.Through2392.initial FivePackedReplay.Through2428.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2392Segment Through2394Segment) (ObservedSegment.join Through2396Segment Through2398Segment)) (ObservedSegment.join (ObservedSegment.join Through2400Segment Through2402Segment) (ObservedSegment.join Through2404Segment (ObservedSegment.join Through2406Segment Through2408Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2410Segment Through2412Segment) (ObservedSegment.join Through2414Segment (ObservedSegment.join Through2416Segment Through2418Segment))) (ObservedSegment.join (ObservedSegment.join Through2420Segment Through2422Segment) (ObservedSegment.join Through2424Segment (ObservedSegment.join Through2426Segment Through2428Segment)))))

end FiveObservedChunk2428
