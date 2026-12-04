import OppermannP2.HalfTerminalFiveObservedAssembly
import Through340
import Through342
import Through344
import Through346
import Through348
import Through350
import Through352
import Through354
import Through356
import Through358
import Through360
import Through362
import Through364
import Through366
import Through368
import Through370
import Through372
import Through374
import Through376
import Through378
import Through380
import Through382
import Through384
import Through386
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk386

private noncomputable def Through340Caps : ℕ → Limits
  | 338 => FivePackedReplay.Through340.caps338
  | 339 => FivePackedReplay.Through340.caps339
  | _ => ⟨0, 0⟩

private theorem Through340Agreement (i : ℕ) (lower : 338 ≤ i) (upper : i < 340) :
    FivePackedReplay.Through340.observe i = (Through340Caps i).check := by
  have whereAt : i = 338 ∨ i = 339 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through340Segment : ObservedSegment Through340Caps 338 340 FivePackedReplay.Through340.initial FivePackedReplay.Through340.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through340.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through340.replay Through340Agreement

private noncomputable def Through342Caps : ℕ → Limits
  | 340 => FivePackedReplay.Through342.caps340
  | 341 => FivePackedReplay.Through342.caps341
  | _ => ⟨0, 0⟩

private theorem Through342Agreement (i : ℕ) (lower : 340 ≤ i) (upper : i < 342) :
    FivePackedReplay.Through342.observe i = (Through342Caps i).check := by
  have whereAt : i = 340 ∨ i = 341 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through342Segment : ObservedSegment Through342Caps 340 342 FivePackedReplay.Through342.initial FivePackedReplay.Through342.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through342.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through342.replay Through342Agreement

private noncomputable def Through344Caps : ℕ → Limits
  | 342 => FivePackedReplay.Through344.caps342
  | 343 => FivePackedReplay.Through344.caps343
  | _ => ⟨0, 0⟩

private theorem Through344Agreement (i : ℕ) (lower : 342 ≤ i) (upper : i < 344) :
    FivePackedReplay.Through344.observe i = (Through344Caps i).check := by
  have whereAt : i = 342 ∨ i = 343 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through344Segment : ObservedSegment Through344Caps 342 344 FivePackedReplay.Through344.initial FivePackedReplay.Through344.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through344.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through344.replay Through344Agreement

private noncomputable def Through346Caps : ℕ → Limits
  | 344 => FivePackedReplay.Through346.caps344
  | 345 => FivePackedReplay.Through346.caps345
  | _ => ⟨0, 0⟩

private theorem Through346Agreement (i : ℕ) (lower : 344 ≤ i) (upper : i < 346) :
    FivePackedReplay.Through346.observe i = (Through346Caps i).check := by
  have whereAt : i = 344 ∨ i = 345 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through346Segment : ObservedSegment Through346Caps 344 346 FivePackedReplay.Through346.initial FivePackedReplay.Through346.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through346.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through346.replay Through346Agreement

private noncomputable def Through348Caps : ℕ → Limits
  | 346 => FivePackedReplay.Through348.caps346
  | 347 => FivePackedReplay.Through348.caps347
  | _ => ⟨0, 0⟩

private theorem Through348Agreement (i : ℕ) (lower : 346 ≤ i) (upper : i < 348) :
    FivePackedReplay.Through348.observe i = (Through348Caps i).check := by
  have whereAt : i = 346 ∨ i = 347 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through348Segment : ObservedSegment Through348Caps 346 348 FivePackedReplay.Through348.initial FivePackedReplay.Through348.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through348.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through348.replay Through348Agreement

private noncomputable def Through350Caps : ℕ → Limits
  | 348 => FivePackedReplay.Through350.caps348
  | 349 => FivePackedReplay.Through350.caps349
  | _ => ⟨0, 0⟩

private theorem Through350Agreement (i : ℕ) (lower : 348 ≤ i) (upper : i < 350) :
    FivePackedReplay.Through350.observe i = (Through350Caps i).check := by
  have whereAt : i = 348 ∨ i = 349 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through350Segment : ObservedSegment Through350Caps 348 350 FivePackedReplay.Through350.initial FivePackedReplay.Through350.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through350.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through350.replay Through350Agreement

private noncomputable def Through352Caps : ℕ → Limits
  | 350 => FivePackedReplay.Through352.caps350
  | 351 => FivePackedReplay.Through352.caps351
  | _ => ⟨0, 0⟩

private theorem Through352Agreement (i : ℕ) (lower : 350 ≤ i) (upper : i < 352) :
    FivePackedReplay.Through352.observe i = (Through352Caps i).check := by
  have whereAt : i = 350 ∨ i = 351 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through352Segment : ObservedSegment Through352Caps 350 352 FivePackedReplay.Through352.initial FivePackedReplay.Through352.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through352.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through352.replay Through352Agreement

private noncomputable def Through354Caps : ℕ → Limits
  | 352 => FivePackedReplay.Through354.caps352
  | 353 => FivePackedReplay.Through354.caps353
  | _ => ⟨0, 0⟩

private theorem Through354Agreement (i : ℕ) (lower : 352 ≤ i) (upper : i < 354) :
    FivePackedReplay.Through354.observe i = (Through354Caps i).check := by
  have whereAt : i = 352 ∨ i = 353 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through354Segment : ObservedSegment Through354Caps 352 354 FivePackedReplay.Through354.initial FivePackedReplay.Through354.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through354.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through354.replay Through354Agreement

private noncomputable def Through356Caps : ℕ → Limits
  | 354 => FivePackedReplay.Through356.caps354
  | 355 => FivePackedReplay.Through356.caps355
  | _ => ⟨0, 0⟩

private theorem Through356Agreement (i : ℕ) (lower : 354 ≤ i) (upper : i < 356) :
    FivePackedReplay.Through356.observe i = (Through356Caps i).check := by
  have whereAt : i = 354 ∨ i = 355 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through356Segment : ObservedSegment Through356Caps 354 356 FivePackedReplay.Through356.initial FivePackedReplay.Through356.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through356.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through356.replay Through356Agreement

private noncomputable def Through358Caps : ℕ → Limits
  | 356 => FivePackedReplay.Through358.caps356
  | 357 => FivePackedReplay.Through358.caps357
  | _ => ⟨0, 0⟩

private theorem Through358Agreement (i : ℕ) (lower : 356 ≤ i) (upper : i < 358) :
    FivePackedReplay.Through358.observe i = (Through358Caps i).check := by
  have whereAt : i = 356 ∨ i = 357 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through358Segment : ObservedSegment Through358Caps 356 358 FivePackedReplay.Through358.initial FivePackedReplay.Through358.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through358.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through358.replay Through358Agreement

private noncomputable def Through360Caps : ℕ → Limits
  | 358 => FivePackedReplay.Through360.caps358
  | 359 => FivePackedReplay.Through360.caps359
  | _ => ⟨0, 0⟩

private theorem Through360Agreement (i : ℕ) (lower : 358 ≤ i) (upper : i < 360) :
    FivePackedReplay.Through360.observe i = (Through360Caps i).check := by
  have whereAt : i = 358 ∨ i = 359 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through360Segment : ObservedSegment Through360Caps 358 360 FivePackedReplay.Through360.initial FivePackedReplay.Through360.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through360.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through360.replay Through360Agreement

private noncomputable def Through362Caps : ℕ → Limits
  | 360 => FivePackedReplay.Through362.caps360
  | 361 => FivePackedReplay.Through362.caps361
  | _ => ⟨0, 0⟩

private theorem Through362Agreement (i : ℕ) (lower : 360 ≤ i) (upper : i < 362) :
    FivePackedReplay.Through362.observe i = (Through362Caps i).check := by
  have whereAt : i = 360 ∨ i = 361 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through362Segment : ObservedSegment Through362Caps 360 362 FivePackedReplay.Through362.initial FivePackedReplay.Through362.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through362.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through362.replay Through362Agreement

private noncomputable def Through364Caps : ℕ → Limits
  | 362 => FivePackedReplay.Through364.caps362
  | 363 => FivePackedReplay.Through364.caps363
  | _ => ⟨0, 0⟩

private theorem Through364Agreement (i : ℕ) (lower : 362 ≤ i) (upper : i < 364) :
    FivePackedReplay.Through364.observe i = (Through364Caps i).check := by
  have whereAt : i = 362 ∨ i = 363 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through364Segment : ObservedSegment Through364Caps 362 364 FivePackedReplay.Through364.initial FivePackedReplay.Through364.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through364.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through364.replay Through364Agreement

private noncomputable def Through366Caps : ℕ → Limits
  | 364 => FivePackedReplay.Through366.caps364
  | 365 => FivePackedReplay.Through366.caps365
  | _ => ⟨0, 0⟩

private theorem Through366Agreement (i : ℕ) (lower : 364 ≤ i) (upper : i < 366) :
    FivePackedReplay.Through366.observe i = (Through366Caps i).check := by
  have whereAt : i = 364 ∨ i = 365 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through366Segment : ObservedSegment Through366Caps 364 366 FivePackedReplay.Through366.initial FivePackedReplay.Through366.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through366.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through366.replay Through366Agreement

private noncomputable def Through368Caps : ℕ → Limits
  | 366 => FivePackedReplay.Through368.caps366
  | 367 => FivePackedReplay.Through368.caps367
  | _ => ⟨0, 0⟩

private theorem Through368Agreement (i : ℕ) (lower : 366 ≤ i) (upper : i < 368) :
    FivePackedReplay.Through368.observe i = (Through368Caps i).check := by
  have whereAt : i = 366 ∨ i = 367 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through368Segment : ObservedSegment Through368Caps 366 368 FivePackedReplay.Through368.initial FivePackedReplay.Through368.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through368.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through368.replay Through368Agreement

private noncomputable def Through370Caps : ℕ → Limits
  | 368 => FivePackedReplay.Through370.caps368
  | 369 => FivePackedReplay.Through370.caps369
  | _ => ⟨0, 0⟩

private theorem Through370Agreement (i : ℕ) (lower : 368 ≤ i) (upper : i < 370) :
    FivePackedReplay.Through370.observe i = (Through370Caps i).check := by
  have whereAt : i = 368 ∨ i = 369 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through370Segment : ObservedSegment Through370Caps 368 370 FivePackedReplay.Through370.initial FivePackedReplay.Through370.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through370.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through370.replay Through370Agreement

private noncomputable def Through372Caps : ℕ → Limits
  | 370 => FivePackedReplay.Through372.caps370
  | 371 => FivePackedReplay.Through372.caps371
  | _ => ⟨0, 0⟩

private theorem Through372Agreement (i : ℕ) (lower : 370 ≤ i) (upper : i < 372) :
    FivePackedReplay.Through372.observe i = (Through372Caps i).check := by
  have whereAt : i = 370 ∨ i = 371 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through372Segment : ObservedSegment Through372Caps 370 372 FivePackedReplay.Through372.initial FivePackedReplay.Through372.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through372.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through372.replay Through372Agreement

private noncomputable def Through374Caps : ℕ → Limits
  | 372 => FivePackedReplay.Through374.caps372
  | 373 => FivePackedReplay.Through374.caps373
  | _ => ⟨0, 0⟩

private theorem Through374Agreement (i : ℕ) (lower : 372 ≤ i) (upper : i < 374) :
    FivePackedReplay.Through374.observe i = (Through374Caps i).check := by
  have whereAt : i = 372 ∨ i = 373 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through374Segment : ObservedSegment Through374Caps 372 374 FivePackedReplay.Through374.initial FivePackedReplay.Through374.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through374.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through374.replay Through374Agreement

private noncomputable def Through376Caps : ℕ → Limits
  | 374 => FivePackedReplay.Through376.caps374
  | 375 => FivePackedReplay.Through376.caps375
  | _ => ⟨0, 0⟩

private theorem Through376Agreement (i : ℕ) (lower : 374 ≤ i) (upper : i < 376) :
    FivePackedReplay.Through376.observe i = (Through376Caps i).check := by
  have whereAt : i = 374 ∨ i = 375 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through376Segment : ObservedSegment Through376Caps 374 376 FivePackedReplay.Through376.initial FivePackedReplay.Through376.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through376.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through376.replay Through376Agreement

private noncomputable def Through378Caps : ℕ → Limits
  | 376 => FivePackedReplay.Through378.caps376
  | 377 => FivePackedReplay.Through378.caps377
  | _ => ⟨0, 0⟩

private theorem Through378Agreement (i : ℕ) (lower : 376 ≤ i) (upper : i < 378) :
    FivePackedReplay.Through378.observe i = (Through378Caps i).check := by
  have whereAt : i = 376 ∨ i = 377 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through378Segment : ObservedSegment Through378Caps 376 378 FivePackedReplay.Through378.initial FivePackedReplay.Through378.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through378.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through378.replay Through378Agreement

private noncomputable def Through380Caps : ℕ → Limits
  | 378 => FivePackedReplay.Through380.caps378
  | 379 => FivePackedReplay.Through380.caps379
  | _ => ⟨0, 0⟩

private theorem Through380Agreement (i : ℕ) (lower : 378 ≤ i) (upper : i < 380) :
    FivePackedReplay.Through380.observe i = (Through380Caps i).check := by
  have whereAt : i = 378 ∨ i = 379 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through380Segment : ObservedSegment Through380Caps 378 380 FivePackedReplay.Through380.initial FivePackedReplay.Through380.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through380.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through380.replay Through380Agreement

private noncomputable def Through382Caps : ℕ → Limits
  | 380 => FivePackedReplay.Through382.caps380
  | 381 => FivePackedReplay.Through382.caps381
  | _ => ⟨0, 0⟩

private theorem Through382Agreement (i : ℕ) (lower : 380 ≤ i) (upper : i < 382) :
    FivePackedReplay.Through382.observe i = (Through382Caps i).check := by
  have whereAt : i = 380 ∨ i = 381 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through382Segment : ObservedSegment Through382Caps 380 382 FivePackedReplay.Through382.initial FivePackedReplay.Through382.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through382.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through382.replay Through382Agreement

private noncomputable def Through384Caps : ℕ → Limits
  | 382 => FivePackedReplay.Through384.caps382
  | 383 => FivePackedReplay.Through384.caps383
  | _ => ⟨0, 0⟩

private theorem Through384Agreement (i : ℕ) (lower : 382 ≤ i) (upper : i < 384) :
    FivePackedReplay.Through384.observe i = (Through384Caps i).check := by
  have whereAt : i = 382 ∨ i = 383 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through384Segment : ObservedSegment Through384Caps 382 384 FivePackedReplay.Through384.initial FivePackedReplay.Through384.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through384.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through384.replay Through384Agreement

private noncomputable def Through386Caps : ℕ → Limits
  | 384 => FivePackedReplay.Through386.caps384
  | 385 => FivePackedReplay.Through386.caps385
  | _ => ⟨0, 0⟩

private theorem Through386Agreement (i : ℕ) (lower : 384 ≤ i) (upper : i < 386) :
    FivePackedReplay.Through386.observe i = (Through386Caps i).check := by
  have whereAt : i = 384 ∨ i = 385 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through386Segment : ObservedSegment Through386Caps 384 386 FivePackedReplay.Through386.initial FivePackedReplay.Through386.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through386.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through386.replay Through386Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 362 (splitLimits 350 (splitLimits 344 (splitLimits 340 Through340Caps (splitLimits 342 Through342Caps Through344Caps)) (splitLimits 346 Through346Caps (splitLimits 348 Through348Caps Through350Caps))) (splitLimits 356 (splitLimits 352 Through352Caps (splitLimits 354 Through354Caps Through356Caps)) (splitLimits 358 Through358Caps (splitLimits 360 Through360Caps Through362Caps)))) (splitLimits 374 (splitLimits 368 (splitLimits 364 Through364Caps (splitLimits 366 Through366Caps Through368Caps)) (splitLimits 370 Through370Caps (splitLimits 372 Through372Caps Through374Caps))) (splitLimits 380 (splitLimits 376 Through376Caps (splitLimits 378 Through378Caps Through380Caps)) (splitLimits 382 Through382Caps (splitLimits 384 Through384Caps Through386Caps)))))

theorem segment : ObservedSegment limits 338 386
    FivePackedReplay.Through340.initial FivePackedReplay.Through386.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through340Segment (ObservedSegment.join Through342Segment Through344Segment)) (ObservedSegment.join Through346Segment (ObservedSegment.join Through348Segment Through350Segment))) (ObservedSegment.join (ObservedSegment.join Through352Segment (ObservedSegment.join Through354Segment Through356Segment)) (ObservedSegment.join Through358Segment (ObservedSegment.join Through360Segment Through362Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through364Segment (ObservedSegment.join Through366Segment Through368Segment)) (ObservedSegment.join Through370Segment (ObservedSegment.join Through372Segment Through374Segment))) (ObservedSegment.join (ObservedSegment.join Through376Segment (ObservedSegment.join Through378Segment Through380Segment)) (ObservedSegment.join Through382Segment (ObservedSegment.join Through384Segment Through386Segment)))))

end FiveObservedChunk386
