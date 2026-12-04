import OppermannP2.HalfTerminalFiveObservedAssembly
import Through436
import Through438
import Through440
import Through442
import Through444
import Through446
import Through448
import Through450
import Through452
import Through454
import Through456
import Through458
import Through460
import Through462
import Through464
import Through466
import Through468
import Through470
import Through472
import Through474
import Through476
import Through478
import Through480
import Through482
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk482

private noncomputable def Through436Caps : ℕ → Limits
  | 434 => FivePackedReplay.Through436.caps434
  | 435 => FivePackedReplay.Through436.caps435
  | _ => ⟨0, 0⟩

private theorem Through436Agreement (i : ℕ) (lower : 434 ≤ i) (upper : i < 436) :
    FivePackedReplay.Through436.observe i = (Through436Caps i).check := by
  have whereAt : i = 434 ∨ i = 435 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through436Segment : ObservedSegment Through436Caps 434 436 FivePackedReplay.Through436.initial FivePackedReplay.Through436.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through436.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through436.replay Through436Agreement

private noncomputable def Through438Caps : ℕ → Limits
  | 436 => FivePackedReplay.Through438.caps436
  | 437 => FivePackedReplay.Through438.caps437
  | _ => ⟨0, 0⟩

private theorem Through438Agreement (i : ℕ) (lower : 436 ≤ i) (upper : i < 438) :
    FivePackedReplay.Through438.observe i = (Through438Caps i).check := by
  have whereAt : i = 436 ∨ i = 437 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through438Segment : ObservedSegment Through438Caps 436 438 FivePackedReplay.Through438.initial FivePackedReplay.Through438.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through438.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through438.replay Through438Agreement

private noncomputable def Through440Caps : ℕ → Limits
  | 438 => FivePackedReplay.Through440.caps438
  | 439 => FivePackedReplay.Through440.caps439
  | _ => ⟨0, 0⟩

private theorem Through440Agreement (i : ℕ) (lower : 438 ≤ i) (upper : i < 440) :
    FivePackedReplay.Through440.observe i = (Through440Caps i).check := by
  have whereAt : i = 438 ∨ i = 439 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through440Segment : ObservedSegment Through440Caps 438 440 FivePackedReplay.Through440.initial FivePackedReplay.Through440.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through440.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through440.replay Through440Agreement

private noncomputable def Through442Caps : ℕ → Limits
  | 440 => FivePackedReplay.Through442.caps440
  | 441 => FivePackedReplay.Through442.caps441
  | _ => ⟨0, 0⟩

private theorem Through442Agreement (i : ℕ) (lower : 440 ≤ i) (upper : i < 442) :
    FivePackedReplay.Through442.observe i = (Through442Caps i).check := by
  have whereAt : i = 440 ∨ i = 441 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through442Segment : ObservedSegment Through442Caps 440 442 FivePackedReplay.Through442.initial FivePackedReplay.Through442.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through442.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through442.replay Through442Agreement

private noncomputable def Through444Caps : ℕ → Limits
  | 442 => FivePackedReplay.Through444.caps442
  | 443 => FivePackedReplay.Through444.caps443
  | _ => ⟨0, 0⟩

private theorem Through444Agreement (i : ℕ) (lower : 442 ≤ i) (upper : i < 444) :
    FivePackedReplay.Through444.observe i = (Through444Caps i).check := by
  have whereAt : i = 442 ∨ i = 443 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through444Segment : ObservedSegment Through444Caps 442 444 FivePackedReplay.Through444.initial FivePackedReplay.Through444.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through444.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through444.replay Through444Agreement

private noncomputable def Through446Caps : ℕ → Limits
  | 444 => FivePackedReplay.Through446.caps444
  | 445 => FivePackedReplay.Through446.caps445
  | _ => ⟨0, 0⟩

private theorem Through446Agreement (i : ℕ) (lower : 444 ≤ i) (upper : i < 446) :
    FivePackedReplay.Through446.observe i = (Through446Caps i).check := by
  have whereAt : i = 444 ∨ i = 445 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through446Segment : ObservedSegment Through446Caps 444 446 FivePackedReplay.Through446.initial FivePackedReplay.Through446.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through446.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through446.replay Through446Agreement

private noncomputable def Through448Caps : ℕ → Limits
  | 446 => FivePackedReplay.Through448.caps446
  | 447 => FivePackedReplay.Through448.caps447
  | _ => ⟨0, 0⟩

private theorem Through448Agreement (i : ℕ) (lower : 446 ≤ i) (upper : i < 448) :
    FivePackedReplay.Through448.observe i = (Through448Caps i).check := by
  have whereAt : i = 446 ∨ i = 447 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through448Segment : ObservedSegment Through448Caps 446 448 FivePackedReplay.Through448.initial FivePackedReplay.Through448.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through448.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through448.replay Through448Agreement

private noncomputable def Through450Caps : ℕ → Limits
  | 448 => FivePackedReplay.Through450.caps448
  | 449 => FivePackedReplay.Through450.caps449
  | _ => ⟨0, 0⟩

private theorem Through450Agreement (i : ℕ) (lower : 448 ≤ i) (upper : i < 450) :
    FivePackedReplay.Through450.observe i = (Through450Caps i).check := by
  have whereAt : i = 448 ∨ i = 449 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through450Segment : ObservedSegment Through450Caps 448 450 FivePackedReplay.Through450.initial FivePackedReplay.Through450.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through450.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through450.replay Through450Agreement

private noncomputable def Through452Caps : ℕ → Limits
  | 450 => FivePackedReplay.Through452.caps450
  | 451 => FivePackedReplay.Through452.caps451
  | _ => ⟨0, 0⟩

private theorem Through452Agreement (i : ℕ) (lower : 450 ≤ i) (upper : i < 452) :
    FivePackedReplay.Through452.observe i = (Through452Caps i).check := by
  have whereAt : i = 450 ∨ i = 451 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through452Segment : ObservedSegment Through452Caps 450 452 FivePackedReplay.Through452.initial FivePackedReplay.Through452.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through452.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through452.replay Through452Agreement

private noncomputable def Through454Caps : ℕ → Limits
  | 452 => FivePackedReplay.Through454.caps452
  | 453 => FivePackedReplay.Through454.caps453
  | _ => ⟨0, 0⟩

private theorem Through454Agreement (i : ℕ) (lower : 452 ≤ i) (upper : i < 454) :
    FivePackedReplay.Through454.observe i = (Through454Caps i).check := by
  have whereAt : i = 452 ∨ i = 453 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through454Segment : ObservedSegment Through454Caps 452 454 FivePackedReplay.Through454.initial FivePackedReplay.Through454.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through454.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through454.replay Through454Agreement

private noncomputable def Through456Caps : ℕ → Limits
  | 454 => FivePackedReplay.Through456.caps454
  | 455 => FivePackedReplay.Through456.caps455
  | _ => ⟨0, 0⟩

private theorem Through456Agreement (i : ℕ) (lower : 454 ≤ i) (upper : i < 456) :
    FivePackedReplay.Through456.observe i = (Through456Caps i).check := by
  have whereAt : i = 454 ∨ i = 455 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through456Segment : ObservedSegment Through456Caps 454 456 FivePackedReplay.Through456.initial FivePackedReplay.Through456.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through456.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through456.replay Through456Agreement

private noncomputable def Through458Caps : ℕ → Limits
  | 456 => FivePackedReplay.Through458.caps456
  | 457 => FivePackedReplay.Through458.caps457
  | _ => ⟨0, 0⟩

private theorem Through458Agreement (i : ℕ) (lower : 456 ≤ i) (upper : i < 458) :
    FivePackedReplay.Through458.observe i = (Through458Caps i).check := by
  have whereAt : i = 456 ∨ i = 457 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through458Segment : ObservedSegment Through458Caps 456 458 FivePackedReplay.Through458.initial FivePackedReplay.Through458.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through458.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through458.replay Through458Agreement

private noncomputable def Through460Caps : ℕ → Limits
  | 458 => FivePackedReplay.Through460.caps458
  | 459 => FivePackedReplay.Through460.caps459
  | _ => ⟨0, 0⟩

private theorem Through460Agreement (i : ℕ) (lower : 458 ≤ i) (upper : i < 460) :
    FivePackedReplay.Through460.observe i = (Through460Caps i).check := by
  have whereAt : i = 458 ∨ i = 459 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through460Segment : ObservedSegment Through460Caps 458 460 FivePackedReplay.Through460.initial FivePackedReplay.Through460.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through460.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through460.replay Through460Agreement

private noncomputable def Through462Caps : ℕ → Limits
  | 460 => FivePackedReplay.Through462.caps460
  | 461 => FivePackedReplay.Through462.caps461
  | _ => ⟨0, 0⟩

private theorem Through462Agreement (i : ℕ) (lower : 460 ≤ i) (upper : i < 462) :
    FivePackedReplay.Through462.observe i = (Through462Caps i).check := by
  have whereAt : i = 460 ∨ i = 461 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through462Segment : ObservedSegment Through462Caps 460 462 FivePackedReplay.Through462.initial FivePackedReplay.Through462.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through462.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through462.replay Through462Agreement

private noncomputable def Through464Caps : ℕ → Limits
  | 462 => FivePackedReplay.Through464.caps462
  | 463 => FivePackedReplay.Through464.caps463
  | _ => ⟨0, 0⟩

private theorem Through464Agreement (i : ℕ) (lower : 462 ≤ i) (upper : i < 464) :
    FivePackedReplay.Through464.observe i = (Through464Caps i).check := by
  have whereAt : i = 462 ∨ i = 463 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through464Segment : ObservedSegment Through464Caps 462 464 FivePackedReplay.Through464.initial FivePackedReplay.Through464.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through464.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through464.replay Through464Agreement

private noncomputable def Through466Caps : ℕ → Limits
  | 464 => FivePackedReplay.Through466.caps464
  | 465 => FivePackedReplay.Through466.caps465
  | _ => ⟨0, 0⟩

private theorem Through466Agreement (i : ℕ) (lower : 464 ≤ i) (upper : i < 466) :
    FivePackedReplay.Through466.observe i = (Through466Caps i).check := by
  have whereAt : i = 464 ∨ i = 465 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through466Segment : ObservedSegment Through466Caps 464 466 FivePackedReplay.Through466.initial FivePackedReplay.Through466.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through466.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through466.replay Through466Agreement

private noncomputable def Through468Caps : ℕ → Limits
  | 466 => FivePackedReplay.Through468.caps466
  | 467 => FivePackedReplay.Through468.caps467
  | _ => ⟨0, 0⟩

private theorem Through468Agreement (i : ℕ) (lower : 466 ≤ i) (upper : i < 468) :
    FivePackedReplay.Through468.observe i = (Through468Caps i).check := by
  have whereAt : i = 466 ∨ i = 467 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through468Segment : ObservedSegment Through468Caps 466 468 FivePackedReplay.Through468.initial FivePackedReplay.Through468.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through468.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through468.replay Through468Agreement

private noncomputable def Through470Caps : ℕ → Limits
  | 468 => FivePackedReplay.Through470.caps468
  | 469 => FivePackedReplay.Through470.caps469
  | _ => ⟨0, 0⟩

private theorem Through470Agreement (i : ℕ) (lower : 468 ≤ i) (upper : i < 470) :
    FivePackedReplay.Through470.observe i = (Through470Caps i).check := by
  have whereAt : i = 468 ∨ i = 469 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through470Segment : ObservedSegment Through470Caps 468 470 FivePackedReplay.Through470.initial FivePackedReplay.Through470.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through470.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through470.replay Through470Agreement

private noncomputable def Through472Caps : ℕ → Limits
  | 470 => FivePackedReplay.Through472.caps470
  | 471 => FivePackedReplay.Through472.caps471
  | _ => ⟨0, 0⟩

private theorem Through472Agreement (i : ℕ) (lower : 470 ≤ i) (upper : i < 472) :
    FivePackedReplay.Through472.observe i = (Through472Caps i).check := by
  have whereAt : i = 470 ∨ i = 471 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through472Segment : ObservedSegment Through472Caps 470 472 FivePackedReplay.Through472.initial FivePackedReplay.Through472.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through472.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through472.replay Through472Agreement

private noncomputable def Through474Caps : ℕ → Limits
  | 472 => FivePackedReplay.Through474.caps472
  | 473 => FivePackedReplay.Through474.caps473
  | _ => ⟨0, 0⟩

private theorem Through474Agreement (i : ℕ) (lower : 472 ≤ i) (upper : i < 474) :
    FivePackedReplay.Through474.observe i = (Through474Caps i).check := by
  have whereAt : i = 472 ∨ i = 473 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through474Segment : ObservedSegment Through474Caps 472 474 FivePackedReplay.Through474.initial FivePackedReplay.Through474.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through474.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through474.replay Through474Agreement

private noncomputable def Through476Caps : ℕ → Limits
  | 474 => FivePackedReplay.Through476.caps474
  | 475 => FivePackedReplay.Through476.caps475
  | _ => ⟨0, 0⟩

private theorem Through476Agreement (i : ℕ) (lower : 474 ≤ i) (upper : i < 476) :
    FivePackedReplay.Through476.observe i = (Through476Caps i).check := by
  have whereAt : i = 474 ∨ i = 475 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through476Segment : ObservedSegment Through476Caps 474 476 FivePackedReplay.Through476.initial FivePackedReplay.Through476.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through476.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through476.replay Through476Agreement

private noncomputable def Through478Caps : ℕ → Limits
  | 476 => FivePackedReplay.Through478.caps476
  | 477 => FivePackedReplay.Through478.caps477
  | _ => ⟨0, 0⟩

private theorem Through478Agreement (i : ℕ) (lower : 476 ≤ i) (upper : i < 478) :
    FivePackedReplay.Through478.observe i = (Through478Caps i).check := by
  have whereAt : i = 476 ∨ i = 477 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through478Segment : ObservedSegment Through478Caps 476 478 FivePackedReplay.Through478.initial FivePackedReplay.Through478.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through478.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through478.replay Through478Agreement

private noncomputable def Through480Caps : ℕ → Limits
  | 478 => FivePackedReplay.Through480.caps478
  | 479 => FivePackedReplay.Through480.caps479
  | _ => ⟨0, 0⟩

private theorem Through480Agreement (i : ℕ) (lower : 478 ≤ i) (upper : i < 480) :
    FivePackedReplay.Through480.observe i = (Through480Caps i).check := by
  have whereAt : i = 478 ∨ i = 479 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through480Segment : ObservedSegment Through480Caps 478 480 FivePackedReplay.Through480.initial FivePackedReplay.Through480.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through480.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through480.replay Through480Agreement

private noncomputable def Through482Caps : ℕ → Limits
  | 480 => FivePackedReplay.Through482.caps480
  | 481 => FivePackedReplay.Through482.caps481
  | _ => ⟨0, 0⟩

private theorem Through482Agreement (i : ℕ) (lower : 480 ≤ i) (upper : i < 482) :
    FivePackedReplay.Through482.observe i = (Through482Caps i).check := by
  have whereAt : i = 480 ∨ i = 481 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through482Segment : ObservedSegment Through482Caps 480 482 FivePackedReplay.Through482.initial FivePackedReplay.Through482.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through482.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through482.replay Through482Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 458 (splitLimits 446 (splitLimits 440 (splitLimits 436 Through436Caps (splitLimits 438 Through438Caps Through440Caps)) (splitLimits 442 Through442Caps (splitLimits 444 Through444Caps Through446Caps))) (splitLimits 452 (splitLimits 448 Through448Caps (splitLimits 450 Through450Caps Through452Caps)) (splitLimits 454 Through454Caps (splitLimits 456 Through456Caps Through458Caps)))) (splitLimits 470 (splitLimits 464 (splitLimits 460 Through460Caps (splitLimits 462 Through462Caps Through464Caps)) (splitLimits 466 Through466Caps (splitLimits 468 Through468Caps Through470Caps))) (splitLimits 476 (splitLimits 472 Through472Caps (splitLimits 474 Through474Caps Through476Caps)) (splitLimits 478 Through478Caps (splitLimits 480 Through480Caps Through482Caps)))))

theorem segment : ObservedSegment limits 434 482
    FivePackedReplay.Through436.initial FivePackedReplay.Through482.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through436Segment (ObservedSegment.join Through438Segment Through440Segment)) (ObservedSegment.join Through442Segment (ObservedSegment.join Through444Segment Through446Segment))) (ObservedSegment.join (ObservedSegment.join Through448Segment (ObservedSegment.join Through450Segment Through452Segment)) (ObservedSegment.join Through454Segment (ObservedSegment.join Through456Segment Through458Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through460Segment (ObservedSegment.join Through462Segment Through464Segment)) (ObservedSegment.join Through466Segment (ObservedSegment.join Through468Segment Through470Segment))) (ObservedSegment.join (ObservedSegment.join Through472Segment (ObservedSegment.join Through474Segment Through476Segment)) (ObservedSegment.join Through478Segment (ObservedSegment.join Through480Segment Through482Segment)))))

end FiveObservedChunk482
