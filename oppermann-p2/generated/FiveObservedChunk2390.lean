import OppermannP2.HalfTerminalFiveObservedAssembly
import Through2344
import Through2346
import Through2348
import Through2350
import Through2352
import Through2354
import Through2356
import Through2358
import Through2360
import Through2362
import Through2364
import Through2366
import Through2368
import Through2370
import Through2372
import Through2374
import Through2376
import Through2378
import Through2380
import Through2382
import Through2384
import Through2386
import Through2388
import Through2390
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk2390

private noncomputable def Through2344Caps : ℕ → Limits
  | 2342 => FivePackedReplay.Through2344.caps2342
  | 2343 => FivePackedReplay.Through2344.caps2343
  | _ => ⟨0, 0⟩

private theorem Through2344Agreement (i : ℕ) (lower : 2342 ≤ i) (upper : i < 2344) :
    FivePackedReplay.Through2344.observe i = (Through2344Caps i).check := by
  have whereAt : i = 2342 ∨ i = 2343 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2344Segment : ObservedSegment Through2344Caps 2342 2344 FivePackedReplay.Through2344.initial FivePackedReplay.Through2344.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2344.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2344.replay Through2344Agreement

private noncomputable def Through2346Caps : ℕ → Limits
  | 2344 => FivePackedReplay.Through2346.caps2344
  | 2345 => FivePackedReplay.Through2346.caps2345
  | _ => ⟨0, 0⟩

private theorem Through2346Agreement (i : ℕ) (lower : 2344 ≤ i) (upper : i < 2346) :
    FivePackedReplay.Through2346.observe i = (Through2346Caps i).check := by
  have whereAt : i = 2344 ∨ i = 2345 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2346Segment : ObservedSegment Through2346Caps 2344 2346 FivePackedReplay.Through2346.initial FivePackedReplay.Through2346.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2346.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2346.replay Through2346Agreement

private noncomputable def Through2348Caps : ℕ → Limits
  | 2346 => FivePackedReplay.Through2348.caps2346
  | 2347 => FivePackedReplay.Through2348.caps2347
  | _ => ⟨0, 0⟩

private theorem Through2348Agreement (i : ℕ) (lower : 2346 ≤ i) (upper : i < 2348) :
    FivePackedReplay.Through2348.observe i = (Through2348Caps i).check := by
  have whereAt : i = 2346 ∨ i = 2347 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2348Segment : ObservedSegment Through2348Caps 2346 2348 FivePackedReplay.Through2348.initial FivePackedReplay.Through2348.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2348.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2348.replay Through2348Agreement

private noncomputable def Through2350Caps : ℕ → Limits
  | 2348 => FivePackedReplay.Through2350.caps2348
  | 2349 => FivePackedReplay.Through2350.caps2349
  | _ => ⟨0, 0⟩

private theorem Through2350Agreement (i : ℕ) (lower : 2348 ≤ i) (upper : i < 2350) :
    FivePackedReplay.Through2350.observe i = (Through2350Caps i).check := by
  have whereAt : i = 2348 ∨ i = 2349 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2350Segment : ObservedSegment Through2350Caps 2348 2350 FivePackedReplay.Through2350.initial FivePackedReplay.Through2350.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2350.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2350.replay Through2350Agreement

private noncomputable def Through2352Caps : ℕ → Limits
  | 2350 => FivePackedReplay.Through2352.caps2350
  | 2351 => FivePackedReplay.Through2352.caps2351
  | _ => ⟨0, 0⟩

private theorem Through2352Agreement (i : ℕ) (lower : 2350 ≤ i) (upper : i < 2352) :
    FivePackedReplay.Through2352.observe i = (Through2352Caps i).check := by
  have whereAt : i = 2350 ∨ i = 2351 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2352Segment : ObservedSegment Through2352Caps 2350 2352 FivePackedReplay.Through2352.initial FivePackedReplay.Through2352.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2352.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2352.replay Through2352Agreement

private noncomputable def Through2354Caps : ℕ → Limits
  | 2352 => FivePackedReplay.Through2354.caps2352
  | 2353 => FivePackedReplay.Through2354.caps2353
  | _ => ⟨0, 0⟩

private theorem Through2354Agreement (i : ℕ) (lower : 2352 ≤ i) (upper : i < 2354) :
    FivePackedReplay.Through2354.observe i = (Through2354Caps i).check := by
  have whereAt : i = 2352 ∨ i = 2353 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2354Segment : ObservedSegment Through2354Caps 2352 2354 FivePackedReplay.Through2354.initial FivePackedReplay.Through2354.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2354.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2354.replay Through2354Agreement

private noncomputable def Through2356Caps : ℕ → Limits
  | 2354 => FivePackedReplay.Through2356.caps2354
  | 2355 => FivePackedReplay.Through2356.caps2355
  | _ => ⟨0, 0⟩

private theorem Through2356Agreement (i : ℕ) (lower : 2354 ≤ i) (upper : i < 2356) :
    FivePackedReplay.Through2356.observe i = (Through2356Caps i).check := by
  have whereAt : i = 2354 ∨ i = 2355 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2356Segment : ObservedSegment Through2356Caps 2354 2356 FivePackedReplay.Through2356.initial FivePackedReplay.Through2356.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2356.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2356.replay Through2356Agreement

private noncomputable def Through2358Caps : ℕ → Limits
  | 2356 => FivePackedReplay.Through2358.caps2356
  | 2357 => FivePackedReplay.Through2358.caps2357
  | _ => ⟨0, 0⟩

private theorem Through2358Agreement (i : ℕ) (lower : 2356 ≤ i) (upper : i < 2358) :
    FivePackedReplay.Through2358.observe i = (Through2358Caps i).check := by
  have whereAt : i = 2356 ∨ i = 2357 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2358Segment : ObservedSegment Through2358Caps 2356 2358 FivePackedReplay.Through2358.initial FivePackedReplay.Through2358.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2358.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2358.replay Through2358Agreement

private noncomputable def Through2360Caps : ℕ → Limits
  | 2358 => FivePackedReplay.Through2360.caps2358
  | 2359 => FivePackedReplay.Through2360.caps2359
  | _ => ⟨0, 0⟩

private theorem Through2360Agreement (i : ℕ) (lower : 2358 ≤ i) (upper : i < 2360) :
    FivePackedReplay.Through2360.observe i = (Through2360Caps i).check := by
  have whereAt : i = 2358 ∨ i = 2359 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2360Segment : ObservedSegment Through2360Caps 2358 2360 FivePackedReplay.Through2360.initial FivePackedReplay.Through2360.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2360.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2360.replay Through2360Agreement

private noncomputable def Through2362Caps : ℕ → Limits
  | 2360 => FivePackedReplay.Through2362.caps2360
  | 2361 => FivePackedReplay.Through2362.caps2361
  | _ => ⟨0, 0⟩

private theorem Through2362Agreement (i : ℕ) (lower : 2360 ≤ i) (upper : i < 2362) :
    FivePackedReplay.Through2362.observe i = (Through2362Caps i).check := by
  have whereAt : i = 2360 ∨ i = 2361 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2362Segment : ObservedSegment Through2362Caps 2360 2362 FivePackedReplay.Through2362.initial FivePackedReplay.Through2362.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2362.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2362.replay Through2362Agreement

private noncomputable def Through2364Caps : ℕ → Limits
  | 2362 => FivePackedReplay.Through2364.caps2362
  | 2363 => FivePackedReplay.Through2364.caps2363
  | _ => ⟨0, 0⟩

private theorem Through2364Agreement (i : ℕ) (lower : 2362 ≤ i) (upper : i < 2364) :
    FivePackedReplay.Through2364.observe i = (Through2364Caps i).check := by
  have whereAt : i = 2362 ∨ i = 2363 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2364Segment : ObservedSegment Through2364Caps 2362 2364 FivePackedReplay.Through2364.initial FivePackedReplay.Through2364.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2364.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2364.replay Through2364Agreement

private noncomputable def Through2366Caps : ℕ → Limits
  | 2364 => FivePackedReplay.Through2366.caps2364
  | 2365 => FivePackedReplay.Through2366.caps2365
  | _ => ⟨0, 0⟩

private theorem Through2366Agreement (i : ℕ) (lower : 2364 ≤ i) (upper : i < 2366) :
    FivePackedReplay.Through2366.observe i = (Through2366Caps i).check := by
  have whereAt : i = 2364 ∨ i = 2365 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2366Segment : ObservedSegment Through2366Caps 2364 2366 FivePackedReplay.Through2366.initial FivePackedReplay.Through2366.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2366.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2366.replay Through2366Agreement

private noncomputable def Through2368Caps : ℕ → Limits
  | 2366 => FivePackedReplay.Through2368.caps2366
  | 2367 => FivePackedReplay.Through2368.caps2367
  | _ => ⟨0, 0⟩

private theorem Through2368Agreement (i : ℕ) (lower : 2366 ≤ i) (upper : i < 2368) :
    FivePackedReplay.Through2368.observe i = (Through2368Caps i).check := by
  have whereAt : i = 2366 ∨ i = 2367 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2368Segment : ObservedSegment Through2368Caps 2366 2368 FivePackedReplay.Through2368.initial FivePackedReplay.Through2368.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2368.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2368.replay Through2368Agreement

private noncomputable def Through2370Caps : ℕ → Limits
  | 2368 => FivePackedReplay.Through2370.caps2368
  | 2369 => FivePackedReplay.Through2370.caps2369
  | _ => ⟨0, 0⟩

private theorem Through2370Agreement (i : ℕ) (lower : 2368 ≤ i) (upper : i < 2370) :
    FivePackedReplay.Through2370.observe i = (Through2370Caps i).check := by
  have whereAt : i = 2368 ∨ i = 2369 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2370Segment : ObservedSegment Through2370Caps 2368 2370 FivePackedReplay.Through2370.initial FivePackedReplay.Through2370.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2370.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2370.replay Through2370Agreement

private noncomputable def Through2372Caps : ℕ → Limits
  | 2370 => FivePackedReplay.Through2372.caps2370
  | 2371 => FivePackedReplay.Through2372.caps2371
  | _ => ⟨0, 0⟩

private theorem Through2372Agreement (i : ℕ) (lower : 2370 ≤ i) (upper : i < 2372) :
    FivePackedReplay.Through2372.observe i = (Through2372Caps i).check := by
  have whereAt : i = 2370 ∨ i = 2371 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2372Segment : ObservedSegment Through2372Caps 2370 2372 FivePackedReplay.Through2372.initial FivePackedReplay.Through2372.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2372.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2372.replay Through2372Agreement

private noncomputable def Through2374Caps : ℕ → Limits
  | 2372 => FivePackedReplay.Through2374.caps2372
  | 2373 => FivePackedReplay.Through2374.caps2373
  | _ => ⟨0, 0⟩

private theorem Through2374Agreement (i : ℕ) (lower : 2372 ≤ i) (upper : i < 2374) :
    FivePackedReplay.Through2374.observe i = (Through2374Caps i).check := by
  have whereAt : i = 2372 ∨ i = 2373 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2374Segment : ObservedSegment Through2374Caps 2372 2374 FivePackedReplay.Through2374.initial FivePackedReplay.Through2374.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2374.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2374.replay Through2374Agreement

private noncomputable def Through2376Caps : ℕ → Limits
  | 2374 => FivePackedReplay.Through2376.caps2374
  | 2375 => FivePackedReplay.Through2376.caps2375
  | _ => ⟨0, 0⟩

private theorem Through2376Agreement (i : ℕ) (lower : 2374 ≤ i) (upper : i < 2376) :
    FivePackedReplay.Through2376.observe i = (Through2376Caps i).check := by
  have whereAt : i = 2374 ∨ i = 2375 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2376Segment : ObservedSegment Through2376Caps 2374 2376 FivePackedReplay.Through2376.initial FivePackedReplay.Through2376.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2376.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2376.replay Through2376Agreement

private noncomputable def Through2378Caps : ℕ → Limits
  | 2376 => FivePackedReplay.Through2378.caps2376
  | 2377 => FivePackedReplay.Through2378.caps2377
  | _ => ⟨0, 0⟩

private theorem Through2378Agreement (i : ℕ) (lower : 2376 ≤ i) (upper : i < 2378) :
    FivePackedReplay.Through2378.observe i = (Through2378Caps i).check := by
  have whereAt : i = 2376 ∨ i = 2377 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2378Segment : ObservedSegment Through2378Caps 2376 2378 FivePackedReplay.Through2378.initial FivePackedReplay.Through2378.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2378.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2378.replay Through2378Agreement

private noncomputable def Through2380Caps : ℕ → Limits
  | 2378 => FivePackedReplay.Through2380.caps2378
  | 2379 => FivePackedReplay.Through2380.caps2379
  | _ => ⟨0, 0⟩

private theorem Through2380Agreement (i : ℕ) (lower : 2378 ≤ i) (upper : i < 2380) :
    FivePackedReplay.Through2380.observe i = (Through2380Caps i).check := by
  have whereAt : i = 2378 ∨ i = 2379 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2380Segment : ObservedSegment Through2380Caps 2378 2380 FivePackedReplay.Through2380.initial FivePackedReplay.Through2380.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2380.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2380.replay Through2380Agreement

private noncomputable def Through2382Caps : ℕ → Limits
  | 2380 => FivePackedReplay.Through2382.caps2380
  | 2381 => FivePackedReplay.Through2382.caps2381
  | _ => ⟨0, 0⟩

private theorem Through2382Agreement (i : ℕ) (lower : 2380 ≤ i) (upper : i < 2382) :
    FivePackedReplay.Through2382.observe i = (Through2382Caps i).check := by
  have whereAt : i = 2380 ∨ i = 2381 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2382Segment : ObservedSegment Through2382Caps 2380 2382 FivePackedReplay.Through2382.initial FivePackedReplay.Through2382.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2382.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2382.replay Through2382Agreement

private noncomputable def Through2384Caps : ℕ → Limits
  | 2382 => FivePackedReplay.Through2384.caps2382
  | 2383 => FivePackedReplay.Through2384.caps2383
  | _ => ⟨0, 0⟩

private theorem Through2384Agreement (i : ℕ) (lower : 2382 ≤ i) (upper : i < 2384) :
    FivePackedReplay.Through2384.observe i = (Through2384Caps i).check := by
  have whereAt : i = 2382 ∨ i = 2383 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2384Segment : ObservedSegment Through2384Caps 2382 2384 FivePackedReplay.Through2384.initial FivePackedReplay.Through2384.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2384.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2384.replay Through2384Agreement

private noncomputable def Through2386Caps : ℕ → Limits
  | 2384 => FivePackedReplay.Through2386.caps2384
  | 2385 => FivePackedReplay.Through2386.caps2385
  | _ => ⟨0, 0⟩

private theorem Through2386Agreement (i : ℕ) (lower : 2384 ≤ i) (upper : i < 2386) :
    FivePackedReplay.Through2386.observe i = (Through2386Caps i).check := by
  have whereAt : i = 2384 ∨ i = 2385 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2386Segment : ObservedSegment Through2386Caps 2384 2386 FivePackedReplay.Through2386.initial FivePackedReplay.Through2386.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2386.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2386.replay Through2386Agreement

private noncomputable def Through2388Caps : ℕ → Limits
  | 2386 => FivePackedReplay.Through2388.caps2386
  | 2387 => FivePackedReplay.Through2388.caps2387
  | _ => ⟨0, 0⟩

private theorem Through2388Agreement (i : ℕ) (lower : 2386 ≤ i) (upper : i < 2388) :
    FivePackedReplay.Through2388.observe i = (Through2388Caps i).check := by
  have whereAt : i = 2386 ∨ i = 2387 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2388Segment : ObservedSegment Through2388Caps 2386 2388 FivePackedReplay.Through2388.initial FivePackedReplay.Through2388.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2388.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2388.replay Through2388Agreement

private noncomputable def Through2390Caps : ℕ → Limits
  | 2388 => FivePackedReplay.Through2390.caps2388
  | 2389 => FivePackedReplay.Through2390.caps2389
  | _ => ⟨0, 0⟩

private theorem Through2390Agreement (i : ℕ) (lower : 2388 ≤ i) (upper : i < 2390) :
    FivePackedReplay.Through2390.observe i = (Through2390Caps i).check := by
  have whereAt : i = 2388 ∨ i = 2389 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2390Segment : ObservedSegment Through2390Caps 2388 2390 FivePackedReplay.Through2390.initial FivePackedReplay.Through2390.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2390.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2390.replay Through2390Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 2366 (splitLimits 2354 (splitLimits 2348 (splitLimits 2344 Through2344Caps (splitLimits 2346 Through2346Caps Through2348Caps)) (splitLimits 2350 Through2350Caps (splitLimits 2352 Through2352Caps Through2354Caps))) (splitLimits 2360 (splitLimits 2356 Through2356Caps (splitLimits 2358 Through2358Caps Through2360Caps)) (splitLimits 2362 Through2362Caps (splitLimits 2364 Through2364Caps Through2366Caps)))) (splitLimits 2378 (splitLimits 2372 (splitLimits 2368 Through2368Caps (splitLimits 2370 Through2370Caps Through2372Caps)) (splitLimits 2374 Through2374Caps (splitLimits 2376 Through2376Caps Through2378Caps))) (splitLimits 2384 (splitLimits 2380 Through2380Caps (splitLimits 2382 Through2382Caps Through2384Caps)) (splitLimits 2386 Through2386Caps (splitLimits 2388 Through2388Caps Through2390Caps)))))

theorem segment : ObservedSegment limits 2342 2390
    FivePackedReplay.Through2344.initial FivePackedReplay.Through2390.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2344Segment (ObservedSegment.join Through2346Segment Through2348Segment)) (ObservedSegment.join Through2350Segment (ObservedSegment.join Through2352Segment Through2354Segment))) (ObservedSegment.join (ObservedSegment.join Through2356Segment (ObservedSegment.join Through2358Segment Through2360Segment)) (ObservedSegment.join Through2362Segment (ObservedSegment.join Through2364Segment Through2366Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2368Segment (ObservedSegment.join Through2370Segment Through2372Segment)) (ObservedSegment.join Through2374Segment (ObservedSegment.join Through2376Segment Through2378Segment))) (ObservedSegment.join (ObservedSegment.join Through2380Segment (ObservedSegment.join Through2382Segment Through2384Segment)) (ObservedSegment.join Through2386Segment (ObservedSegment.join Through2388Segment Through2390Segment)))))

end FiveObservedChunk2390
