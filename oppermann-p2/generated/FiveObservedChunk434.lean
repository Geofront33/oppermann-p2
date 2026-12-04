import OppermannP2.HalfTerminalFiveObservedAssembly
import Through388
import Through390
import Through392
import Through394
import Through396
import Through398
import Through400
import Through402
import Through404
import Through406
import Through408
import Through410
import Through412
import Through414
import Through416
import Through418
import Through420
import Through422
import Through424
import Through426
import Through428
import Through430
import Through432
import Through434
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk434

private noncomputable def Through388Caps : ℕ → Limits
  | 386 => FivePackedReplay.Through388.caps386
  | 387 => FivePackedReplay.Through388.caps387
  | _ => ⟨0, 0⟩

private theorem Through388Agreement (i : ℕ) (lower : 386 ≤ i) (upper : i < 388) :
    FivePackedReplay.Through388.observe i = (Through388Caps i).check := by
  have whereAt : i = 386 ∨ i = 387 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through388Segment : ObservedSegment Through388Caps 386 388 FivePackedReplay.Through388.initial FivePackedReplay.Through388.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through388.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through388.replay Through388Agreement

private noncomputable def Through390Caps : ℕ → Limits
  | 388 => FivePackedReplay.Through390.caps388
  | 389 => FivePackedReplay.Through390.caps389
  | _ => ⟨0, 0⟩

private theorem Through390Agreement (i : ℕ) (lower : 388 ≤ i) (upper : i < 390) :
    FivePackedReplay.Through390.observe i = (Through390Caps i).check := by
  have whereAt : i = 388 ∨ i = 389 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through390Segment : ObservedSegment Through390Caps 388 390 FivePackedReplay.Through390.initial FivePackedReplay.Through390.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through390.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through390.replay Through390Agreement

private noncomputable def Through392Caps : ℕ → Limits
  | 390 => FivePackedReplay.Through392.caps390
  | 391 => FivePackedReplay.Through392.caps391
  | _ => ⟨0, 0⟩

private theorem Through392Agreement (i : ℕ) (lower : 390 ≤ i) (upper : i < 392) :
    FivePackedReplay.Through392.observe i = (Through392Caps i).check := by
  have whereAt : i = 390 ∨ i = 391 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through392Segment : ObservedSegment Through392Caps 390 392 FivePackedReplay.Through392.initial FivePackedReplay.Through392.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through392.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through392.replay Through392Agreement

private noncomputable def Through394Caps : ℕ → Limits
  | 392 => FivePackedReplay.Through394.caps392
  | 393 => FivePackedReplay.Through394.caps393
  | _ => ⟨0, 0⟩

private theorem Through394Agreement (i : ℕ) (lower : 392 ≤ i) (upper : i < 394) :
    FivePackedReplay.Through394.observe i = (Through394Caps i).check := by
  have whereAt : i = 392 ∨ i = 393 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through394Segment : ObservedSegment Through394Caps 392 394 FivePackedReplay.Through394.initial FivePackedReplay.Through394.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through394.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through394.replay Through394Agreement

private noncomputable def Through396Caps : ℕ → Limits
  | 394 => FivePackedReplay.Through396.caps394
  | 395 => FivePackedReplay.Through396.caps395
  | _ => ⟨0, 0⟩

private theorem Through396Agreement (i : ℕ) (lower : 394 ≤ i) (upper : i < 396) :
    FivePackedReplay.Through396.observe i = (Through396Caps i).check := by
  have whereAt : i = 394 ∨ i = 395 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through396Segment : ObservedSegment Through396Caps 394 396 FivePackedReplay.Through396.initial FivePackedReplay.Through396.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through396.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through396.replay Through396Agreement

private noncomputable def Through398Caps : ℕ → Limits
  | 396 => FivePackedReplay.Through398.caps396
  | 397 => FivePackedReplay.Through398.caps397
  | _ => ⟨0, 0⟩

private theorem Through398Agreement (i : ℕ) (lower : 396 ≤ i) (upper : i < 398) :
    FivePackedReplay.Through398.observe i = (Through398Caps i).check := by
  have whereAt : i = 396 ∨ i = 397 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through398Segment : ObservedSegment Through398Caps 396 398 FivePackedReplay.Through398.initial FivePackedReplay.Through398.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through398.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through398.replay Through398Agreement

private noncomputable def Through400Caps : ℕ → Limits
  | 398 => FivePackedReplay.Through400.caps398
  | 399 => FivePackedReplay.Through400.caps399
  | _ => ⟨0, 0⟩

private theorem Through400Agreement (i : ℕ) (lower : 398 ≤ i) (upper : i < 400) :
    FivePackedReplay.Through400.observe i = (Through400Caps i).check := by
  have whereAt : i = 398 ∨ i = 399 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through400Segment : ObservedSegment Through400Caps 398 400 FivePackedReplay.Through400.initial FivePackedReplay.Through400.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through400.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through400.replay Through400Agreement

private noncomputable def Through402Caps : ℕ → Limits
  | 400 => FivePackedReplay.Through402.caps400
  | 401 => FivePackedReplay.Through402.caps401
  | _ => ⟨0, 0⟩

private theorem Through402Agreement (i : ℕ) (lower : 400 ≤ i) (upper : i < 402) :
    FivePackedReplay.Through402.observe i = (Through402Caps i).check := by
  have whereAt : i = 400 ∨ i = 401 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through402Segment : ObservedSegment Through402Caps 400 402 FivePackedReplay.Through402.initial FivePackedReplay.Through402.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through402.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through402.replay Through402Agreement

private noncomputable def Through404Caps : ℕ → Limits
  | 402 => FivePackedReplay.Through404.caps402
  | 403 => FivePackedReplay.Through404.caps403
  | _ => ⟨0, 0⟩

private theorem Through404Agreement (i : ℕ) (lower : 402 ≤ i) (upper : i < 404) :
    FivePackedReplay.Through404.observe i = (Through404Caps i).check := by
  have whereAt : i = 402 ∨ i = 403 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through404Segment : ObservedSegment Through404Caps 402 404 FivePackedReplay.Through404.initial FivePackedReplay.Through404.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through404.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through404.replay Through404Agreement

private noncomputable def Through406Caps : ℕ → Limits
  | 404 => FivePackedReplay.Through406.caps404
  | 405 => FivePackedReplay.Through406.caps405
  | _ => ⟨0, 0⟩

private theorem Through406Agreement (i : ℕ) (lower : 404 ≤ i) (upper : i < 406) :
    FivePackedReplay.Through406.observe i = (Through406Caps i).check := by
  have whereAt : i = 404 ∨ i = 405 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through406Segment : ObservedSegment Through406Caps 404 406 FivePackedReplay.Through406.initial FivePackedReplay.Through406.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through406.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through406.replay Through406Agreement

private noncomputable def Through408Caps : ℕ → Limits
  | 406 => FivePackedReplay.Through408.caps406
  | 407 => FivePackedReplay.Through408.caps407
  | _ => ⟨0, 0⟩

private theorem Through408Agreement (i : ℕ) (lower : 406 ≤ i) (upper : i < 408) :
    FivePackedReplay.Through408.observe i = (Through408Caps i).check := by
  have whereAt : i = 406 ∨ i = 407 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through408Segment : ObservedSegment Through408Caps 406 408 FivePackedReplay.Through408.initial FivePackedReplay.Through408.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through408.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through408.replay Through408Agreement

private noncomputable def Through410Caps : ℕ → Limits
  | 408 => FivePackedReplay.Through410.caps408
  | 409 => FivePackedReplay.Through410.caps409
  | _ => ⟨0, 0⟩

private theorem Through410Agreement (i : ℕ) (lower : 408 ≤ i) (upper : i < 410) :
    FivePackedReplay.Through410.observe i = (Through410Caps i).check := by
  have whereAt : i = 408 ∨ i = 409 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through410Segment : ObservedSegment Through410Caps 408 410 FivePackedReplay.Through410.initial FivePackedReplay.Through410.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through410.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through410.replay Through410Agreement

private noncomputable def Through412Caps : ℕ → Limits
  | 410 => FivePackedReplay.Through412.caps410
  | 411 => FivePackedReplay.Through412.caps411
  | _ => ⟨0, 0⟩

private theorem Through412Agreement (i : ℕ) (lower : 410 ≤ i) (upper : i < 412) :
    FivePackedReplay.Through412.observe i = (Through412Caps i).check := by
  have whereAt : i = 410 ∨ i = 411 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through412Segment : ObservedSegment Through412Caps 410 412 FivePackedReplay.Through412.initial FivePackedReplay.Through412.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through412.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through412.replay Through412Agreement

private noncomputable def Through414Caps : ℕ → Limits
  | 412 => FivePackedReplay.Through414.caps412
  | 413 => FivePackedReplay.Through414.caps413
  | _ => ⟨0, 0⟩

private theorem Through414Agreement (i : ℕ) (lower : 412 ≤ i) (upper : i < 414) :
    FivePackedReplay.Through414.observe i = (Through414Caps i).check := by
  have whereAt : i = 412 ∨ i = 413 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through414Segment : ObservedSegment Through414Caps 412 414 FivePackedReplay.Through414.initial FivePackedReplay.Through414.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through414.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through414.replay Through414Agreement

private noncomputable def Through416Caps : ℕ → Limits
  | 414 => FivePackedReplay.Through416.caps414
  | 415 => FivePackedReplay.Through416.caps415
  | _ => ⟨0, 0⟩

private theorem Through416Agreement (i : ℕ) (lower : 414 ≤ i) (upper : i < 416) :
    FivePackedReplay.Through416.observe i = (Through416Caps i).check := by
  have whereAt : i = 414 ∨ i = 415 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through416Segment : ObservedSegment Through416Caps 414 416 FivePackedReplay.Through416.initial FivePackedReplay.Through416.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through416.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through416.replay Through416Agreement

private noncomputable def Through418Caps : ℕ → Limits
  | 416 => FivePackedReplay.Through418.caps416
  | 417 => FivePackedReplay.Through418.caps417
  | _ => ⟨0, 0⟩

private theorem Through418Agreement (i : ℕ) (lower : 416 ≤ i) (upper : i < 418) :
    FivePackedReplay.Through418.observe i = (Through418Caps i).check := by
  have whereAt : i = 416 ∨ i = 417 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through418Segment : ObservedSegment Through418Caps 416 418 FivePackedReplay.Through418.initial FivePackedReplay.Through418.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through418.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through418.replay Through418Agreement

private noncomputable def Through420Caps : ℕ → Limits
  | 418 => FivePackedReplay.Through420.caps418
  | 419 => FivePackedReplay.Through420.caps419
  | _ => ⟨0, 0⟩

private theorem Through420Agreement (i : ℕ) (lower : 418 ≤ i) (upper : i < 420) :
    FivePackedReplay.Through420.observe i = (Through420Caps i).check := by
  have whereAt : i = 418 ∨ i = 419 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through420Segment : ObservedSegment Through420Caps 418 420 FivePackedReplay.Through420.initial FivePackedReplay.Through420.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through420.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through420.replay Through420Agreement

private noncomputable def Through422Caps : ℕ → Limits
  | 420 => FivePackedReplay.Through422.caps420
  | 421 => FivePackedReplay.Through422.caps421
  | _ => ⟨0, 0⟩

private theorem Through422Agreement (i : ℕ) (lower : 420 ≤ i) (upper : i < 422) :
    FivePackedReplay.Through422.observe i = (Through422Caps i).check := by
  have whereAt : i = 420 ∨ i = 421 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through422Segment : ObservedSegment Through422Caps 420 422 FivePackedReplay.Through422.initial FivePackedReplay.Through422.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through422.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through422.replay Through422Agreement

private noncomputable def Through424Caps : ℕ → Limits
  | 422 => FivePackedReplay.Through424.caps422
  | 423 => FivePackedReplay.Through424.caps423
  | _ => ⟨0, 0⟩

private theorem Through424Agreement (i : ℕ) (lower : 422 ≤ i) (upper : i < 424) :
    FivePackedReplay.Through424.observe i = (Through424Caps i).check := by
  have whereAt : i = 422 ∨ i = 423 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through424Segment : ObservedSegment Through424Caps 422 424 FivePackedReplay.Through424.initial FivePackedReplay.Through424.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through424.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through424.replay Through424Agreement

private noncomputable def Through426Caps : ℕ → Limits
  | 424 => FivePackedReplay.Through426.caps424
  | 425 => FivePackedReplay.Through426.caps425
  | _ => ⟨0, 0⟩

private theorem Through426Agreement (i : ℕ) (lower : 424 ≤ i) (upper : i < 426) :
    FivePackedReplay.Through426.observe i = (Through426Caps i).check := by
  have whereAt : i = 424 ∨ i = 425 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through426Segment : ObservedSegment Through426Caps 424 426 FivePackedReplay.Through426.initial FivePackedReplay.Through426.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through426.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through426.replay Through426Agreement

private noncomputable def Through428Caps : ℕ → Limits
  | 426 => FivePackedReplay.Through428.caps426
  | 427 => FivePackedReplay.Through428.caps427
  | _ => ⟨0, 0⟩

private theorem Through428Agreement (i : ℕ) (lower : 426 ≤ i) (upper : i < 428) :
    FivePackedReplay.Through428.observe i = (Through428Caps i).check := by
  have whereAt : i = 426 ∨ i = 427 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through428Segment : ObservedSegment Through428Caps 426 428 FivePackedReplay.Through428.initial FivePackedReplay.Through428.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through428.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through428.replay Through428Agreement

private noncomputable def Through430Caps : ℕ → Limits
  | 428 => FivePackedReplay.Through430.caps428
  | 429 => FivePackedReplay.Through430.caps429
  | _ => ⟨0, 0⟩

private theorem Through430Agreement (i : ℕ) (lower : 428 ≤ i) (upper : i < 430) :
    FivePackedReplay.Through430.observe i = (Through430Caps i).check := by
  have whereAt : i = 428 ∨ i = 429 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through430Segment : ObservedSegment Through430Caps 428 430 FivePackedReplay.Through430.initial FivePackedReplay.Through430.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through430.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through430.replay Through430Agreement

private noncomputable def Through432Caps : ℕ → Limits
  | 430 => FivePackedReplay.Through432.caps430
  | 431 => FivePackedReplay.Through432.caps431
  | _ => ⟨0, 0⟩

private theorem Through432Agreement (i : ℕ) (lower : 430 ≤ i) (upper : i < 432) :
    FivePackedReplay.Through432.observe i = (Through432Caps i).check := by
  have whereAt : i = 430 ∨ i = 431 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through432Segment : ObservedSegment Through432Caps 430 432 FivePackedReplay.Through432.initial FivePackedReplay.Through432.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through432.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through432.replay Through432Agreement

private noncomputable def Through434Caps : ℕ → Limits
  | 432 => FivePackedReplay.Through434.caps432
  | 433 => FivePackedReplay.Through434.caps433
  | _ => ⟨0, 0⟩

private theorem Through434Agreement (i : ℕ) (lower : 432 ≤ i) (upper : i < 434) :
    FivePackedReplay.Through434.observe i = (Through434Caps i).check := by
  have whereAt : i = 432 ∨ i = 433 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through434Segment : ObservedSegment Through434Caps 432 434 FivePackedReplay.Through434.initial FivePackedReplay.Through434.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through434.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through434.replay Through434Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 410 (splitLimits 398 (splitLimits 392 (splitLimits 388 Through388Caps (splitLimits 390 Through390Caps Through392Caps)) (splitLimits 394 Through394Caps (splitLimits 396 Through396Caps Through398Caps))) (splitLimits 404 (splitLimits 400 Through400Caps (splitLimits 402 Through402Caps Through404Caps)) (splitLimits 406 Through406Caps (splitLimits 408 Through408Caps Through410Caps)))) (splitLimits 422 (splitLimits 416 (splitLimits 412 Through412Caps (splitLimits 414 Through414Caps Through416Caps)) (splitLimits 418 Through418Caps (splitLimits 420 Through420Caps Through422Caps))) (splitLimits 428 (splitLimits 424 Through424Caps (splitLimits 426 Through426Caps Through428Caps)) (splitLimits 430 Through430Caps (splitLimits 432 Through432Caps Through434Caps)))))

theorem segment : ObservedSegment limits 386 434
    FivePackedReplay.Through388.initial FivePackedReplay.Through434.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through388Segment (ObservedSegment.join Through390Segment Through392Segment)) (ObservedSegment.join Through394Segment (ObservedSegment.join Through396Segment Through398Segment))) (ObservedSegment.join (ObservedSegment.join Through400Segment (ObservedSegment.join Through402Segment Through404Segment)) (ObservedSegment.join Through406Segment (ObservedSegment.join Through408Segment Through410Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through412Segment (ObservedSegment.join Through414Segment Through416Segment)) (ObservedSegment.join Through418Segment (ObservedSegment.join Through420Segment Through422Segment))) (ObservedSegment.join (ObservedSegment.join Through424Segment (ObservedSegment.join Through426Segment Through428Segment)) (ObservedSegment.join Through430Segment (ObservedSegment.join Through432Segment Through434Segment)))))

end FiveObservedChunk434
