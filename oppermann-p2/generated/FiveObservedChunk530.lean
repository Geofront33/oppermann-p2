import OppermannP2.HalfTerminalFiveObservedAssembly
import Through484
import Through486
import Through488
import Through490
import Through492
import Through494
import Through496
import Through498
import Through500
import Through502
import Through504
import Through506
import Through508
import Through510
import Through512
import Through514
import Through516
import Through518
import Through520
import Through522
import Through524
import Through526
import Through528
import Through530
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk530

private noncomputable def Through484Caps : ℕ → Limits
  | 482 => FivePackedReplay.Through484.caps482
  | 483 => FivePackedReplay.Through484.caps483
  | _ => ⟨0, 0⟩

private theorem Through484Agreement (i : ℕ) (lower : 482 ≤ i) (upper : i < 484) :
    FivePackedReplay.Through484.observe i = (Through484Caps i).check := by
  have whereAt : i = 482 ∨ i = 483 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through484Segment : ObservedSegment Through484Caps 482 484 FivePackedReplay.Through484.initial FivePackedReplay.Through484.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through484.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through484.replay Through484Agreement

private noncomputable def Through486Caps : ℕ → Limits
  | 484 => FivePackedReplay.Through486.caps484
  | 485 => FivePackedReplay.Through486.caps485
  | _ => ⟨0, 0⟩

private theorem Through486Agreement (i : ℕ) (lower : 484 ≤ i) (upper : i < 486) :
    FivePackedReplay.Through486.observe i = (Through486Caps i).check := by
  have whereAt : i = 484 ∨ i = 485 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through486Segment : ObservedSegment Through486Caps 484 486 FivePackedReplay.Through486.initial FivePackedReplay.Through486.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through486.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through486.replay Through486Agreement

private noncomputable def Through488Caps : ℕ → Limits
  | 486 => FivePackedReplay.Through488.caps486
  | 487 => FivePackedReplay.Through488.caps487
  | _ => ⟨0, 0⟩

private theorem Through488Agreement (i : ℕ) (lower : 486 ≤ i) (upper : i < 488) :
    FivePackedReplay.Through488.observe i = (Through488Caps i).check := by
  have whereAt : i = 486 ∨ i = 487 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through488Segment : ObservedSegment Through488Caps 486 488 FivePackedReplay.Through488.initial FivePackedReplay.Through488.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through488.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through488.replay Through488Agreement

private noncomputable def Through490Caps : ℕ → Limits
  | 488 => FivePackedReplay.Through490.caps488
  | 489 => FivePackedReplay.Through490.caps489
  | _ => ⟨0, 0⟩

private theorem Through490Agreement (i : ℕ) (lower : 488 ≤ i) (upper : i < 490) :
    FivePackedReplay.Through490.observe i = (Through490Caps i).check := by
  have whereAt : i = 488 ∨ i = 489 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through490Segment : ObservedSegment Through490Caps 488 490 FivePackedReplay.Through490.initial FivePackedReplay.Through490.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through490.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through490.replay Through490Agreement

private noncomputable def Through492Caps : ℕ → Limits
  | 490 => FivePackedReplay.Through492.caps490
  | 491 => FivePackedReplay.Through492.caps491
  | _ => ⟨0, 0⟩

private theorem Through492Agreement (i : ℕ) (lower : 490 ≤ i) (upper : i < 492) :
    FivePackedReplay.Through492.observe i = (Through492Caps i).check := by
  have whereAt : i = 490 ∨ i = 491 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through492Segment : ObservedSegment Through492Caps 490 492 FivePackedReplay.Through492.initial FivePackedReplay.Through492.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through492.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through492.replay Through492Agreement

private noncomputable def Through494Caps : ℕ → Limits
  | 492 => FivePackedReplay.Through494.caps492
  | 493 => FivePackedReplay.Through494.caps493
  | _ => ⟨0, 0⟩

private theorem Through494Agreement (i : ℕ) (lower : 492 ≤ i) (upper : i < 494) :
    FivePackedReplay.Through494.observe i = (Through494Caps i).check := by
  have whereAt : i = 492 ∨ i = 493 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through494Segment : ObservedSegment Through494Caps 492 494 FivePackedReplay.Through494.initial FivePackedReplay.Through494.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through494.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through494.replay Through494Agreement

private noncomputable def Through496Caps : ℕ → Limits
  | 494 => FivePackedReplay.Through496.caps494
  | 495 => FivePackedReplay.Through496.caps495
  | _ => ⟨0, 0⟩

private theorem Through496Agreement (i : ℕ) (lower : 494 ≤ i) (upper : i < 496) :
    FivePackedReplay.Through496.observe i = (Through496Caps i).check := by
  have whereAt : i = 494 ∨ i = 495 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through496Segment : ObservedSegment Through496Caps 494 496 FivePackedReplay.Through496.initial FivePackedReplay.Through496.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through496.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through496.replay Through496Agreement

private noncomputable def Through498Caps : ℕ → Limits
  | 496 => FivePackedReplay.Through498.caps496
  | 497 => FivePackedReplay.Through498.caps497
  | _ => ⟨0, 0⟩

private theorem Through498Agreement (i : ℕ) (lower : 496 ≤ i) (upper : i < 498) :
    FivePackedReplay.Through498.observe i = (Through498Caps i).check := by
  have whereAt : i = 496 ∨ i = 497 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through498Segment : ObservedSegment Through498Caps 496 498 FivePackedReplay.Through498.initial FivePackedReplay.Through498.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through498.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through498.replay Through498Agreement

private noncomputable def Through500Caps : ℕ → Limits
  | 498 => FivePackedReplay.Through500.caps498
  | 499 => FivePackedReplay.Through500.caps499
  | _ => ⟨0, 0⟩

private theorem Through500Agreement (i : ℕ) (lower : 498 ≤ i) (upper : i < 500) :
    FivePackedReplay.Through500.observe i = (Through500Caps i).check := by
  have whereAt : i = 498 ∨ i = 499 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through500Segment : ObservedSegment Through500Caps 498 500 FivePackedReplay.Through500.initial FivePackedReplay.Through500.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through500.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through500.replay Through500Agreement

private noncomputable def Through502Caps : ℕ → Limits
  | 500 => FivePackedReplay.Through502.caps500
  | 501 => FivePackedReplay.Through502.caps501
  | _ => ⟨0, 0⟩

private theorem Through502Agreement (i : ℕ) (lower : 500 ≤ i) (upper : i < 502) :
    FivePackedReplay.Through502.observe i = (Through502Caps i).check := by
  have whereAt : i = 500 ∨ i = 501 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through502Segment : ObservedSegment Through502Caps 500 502 FivePackedReplay.Through502.initial FivePackedReplay.Through502.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through502.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through502.replay Through502Agreement

private noncomputable def Through504Caps : ℕ → Limits
  | 502 => FivePackedReplay.Through504.caps502
  | 503 => FivePackedReplay.Through504.caps503
  | _ => ⟨0, 0⟩

private theorem Through504Agreement (i : ℕ) (lower : 502 ≤ i) (upper : i < 504) :
    FivePackedReplay.Through504.observe i = (Through504Caps i).check := by
  have whereAt : i = 502 ∨ i = 503 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through504Segment : ObservedSegment Through504Caps 502 504 FivePackedReplay.Through504.initial FivePackedReplay.Through504.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through504.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through504.replay Through504Agreement

private noncomputable def Through506Caps : ℕ → Limits
  | 504 => FivePackedReplay.Through506.caps504
  | 505 => FivePackedReplay.Through506.caps505
  | _ => ⟨0, 0⟩

private theorem Through506Agreement (i : ℕ) (lower : 504 ≤ i) (upper : i < 506) :
    FivePackedReplay.Through506.observe i = (Through506Caps i).check := by
  have whereAt : i = 504 ∨ i = 505 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through506Segment : ObservedSegment Through506Caps 504 506 FivePackedReplay.Through506.initial FivePackedReplay.Through506.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through506.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through506.replay Through506Agreement

private noncomputable def Through508Caps : ℕ → Limits
  | 506 => FivePackedReplay.Through508.caps506
  | 507 => FivePackedReplay.Through508.caps507
  | _ => ⟨0, 0⟩

private theorem Through508Agreement (i : ℕ) (lower : 506 ≤ i) (upper : i < 508) :
    FivePackedReplay.Through508.observe i = (Through508Caps i).check := by
  have whereAt : i = 506 ∨ i = 507 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through508Segment : ObservedSegment Through508Caps 506 508 FivePackedReplay.Through508.initial FivePackedReplay.Through508.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through508.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through508.replay Through508Agreement

private noncomputable def Through510Caps : ℕ → Limits
  | 508 => FivePackedReplay.Through510.caps508
  | 509 => FivePackedReplay.Through510.caps509
  | _ => ⟨0, 0⟩

private theorem Through510Agreement (i : ℕ) (lower : 508 ≤ i) (upper : i < 510) :
    FivePackedReplay.Through510.observe i = (Through510Caps i).check := by
  have whereAt : i = 508 ∨ i = 509 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through510Segment : ObservedSegment Through510Caps 508 510 FivePackedReplay.Through510.initial FivePackedReplay.Through510.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through510.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through510.replay Through510Agreement

private noncomputable def Through512Caps : ℕ → Limits
  | 510 => FivePackedReplay.Through512.caps510
  | 511 => FivePackedReplay.Through512.caps511
  | _ => ⟨0, 0⟩

private theorem Through512Agreement (i : ℕ) (lower : 510 ≤ i) (upper : i < 512) :
    FivePackedReplay.Through512.observe i = (Through512Caps i).check := by
  have whereAt : i = 510 ∨ i = 511 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through512Segment : ObservedSegment Through512Caps 510 512 FivePackedReplay.Through512.initial FivePackedReplay.Through512.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through512.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through512.replay Through512Agreement

private noncomputable def Through514Caps : ℕ → Limits
  | 512 => FivePackedReplay.Through514.caps512
  | 513 => FivePackedReplay.Through514.caps513
  | _ => ⟨0, 0⟩

private theorem Through514Agreement (i : ℕ) (lower : 512 ≤ i) (upper : i < 514) :
    FivePackedReplay.Through514.observe i = (Through514Caps i).check := by
  have whereAt : i = 512 ∨ i = 513 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through514Segment : ObservedSegment Through514Caps 512 514 FivePackedReplay.Through514.initial FivePackedReplay.Through514.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through514.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through514.replay Through514Agreement

private noncomputable def Through516Caps : ℕ → Limits
  | 514 => FivePackedReplay.Through516.caps514
  | 515 => FivePackedReplay.Through516.caps515
  | _ => ⟨0, 0⟩

private theorem Through516Agreement (i : ℕ) (lower : 514 ≤ i) (upper : i < 516) :
    FivePackedReplay.Through516.observe i = (Through516Caps i).check := by
  have whereAt : i = 514 ∨ i = 515 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through516Segment : ObservedSegment Through516Caps 514 516 FivePackedReplay.Through516.initial FivePackedReplay.Through516.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through516.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through516.replay Through516Agreement

private noncomputable def Through518Caps : ℕ → Limits
  | 516 => FivePackedReplay.Through518.caps516
  | 517 => FivePackedReplay.Through518.caps517
  | _ => ⟨0, 0⟩

private theorem Through518Agreement (i : ℕ) (lower : 516 ≤ i) (upper : i < 518) :
    FivePackedReplay.Through518.observe i = (Through518Caps i).check := by
  have whereAt : i = 516 ∨ i = 517 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through518Segment : ObservedSegment Through518Caps 516 518 FivePackedReplay.Through518.initial FivePackedReplay.Through518.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through518.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through518.replay Through518Agreement

private noncomputable def Through520Caps : ℕ → Limits
  | 518 => FivePackedReplay.Through520.caps518
  | 519 => FivePackedReplay.Through520.caps519
  | _ => ⟨0, 0⟩

private theorem Through520Agreement (i : ℕ) (lower : 518 ≤ i) (upper : i < 520) :
    FivePackedReplay.Through520.observe i = (Through520Caps i).check := by
  have whereAt : i = 518 ∨ i = 519 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through520Segment : ObservedSegment Through520Caps 518 520 FivePackedReplay.Through520.initial FivePackedReplay.Through520.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through520.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through520.replay Through520Agreement

private noncomputable def Through522Caps : ℕ → Limits
  | 520 => FivePackedReplay.Through522.caps520
  | 521 => FivePackedReplay.Through522.caps521
  | _ => ⟨0, 0⟩

private theorem Through522Agreement (i : ℕ) (lower : 520 ≤ i) (upper : i < 522) :
    FivePackedReplay.Through522.observe i = (Through522Caps i).check := by
  have whereAt : i = 520 ∨ i = 521 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through522Segment : ObservedSegment Through522Caps 520 522 FivePackedReplay.Through522.initial FivePackedReplay.Through522.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through522.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through522.replay Through522Agreement

private noncomputable def Through524Caps : ℕ → Limits
  | 522 => FivePackedReplay.Through524.caps522
  | 523 => FivePackedReplay.Through524.caps523
  | _ => ⟨0, 0⟩

private theorem Through524Agreement (i : ℕ) (lower : 522 ≤ i) (upper : i < 524) :
    FivePackedReplay.Through524.observe i = (Through524Caps i).check := by
  have whereAt : i = 522 ∨ i = 523 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through524Segment : ObservedSegment Through524Caps 522 524 FivePackedReplay.Through524.initial FivePackedReplay.Through524.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through524.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through524.replay Through524Agreement

private noncomputable def Through526Caps : ℕ → Limits
  | 524 => FivePackedReplay.Through526.caps524
  | 525 => FivePackedReplay.Through526.caps525
  | _ => ⟨0, 0⟩

private theorem Through526Agreement (i : ℕ) (lower : 524 ≤ i) (upper : i < 526) :
    FivePackedReplay.Through526.observe i = (Through526Caps i).check := by
  have whereAt : i = 524 ∨ i = 525 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through526Segment : ObservedSegment Through526Caps 524 526 FivePackedReplay.Through526.initial FivePackedReplay.Through526.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through526.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through526.replay Through526Agreement

private noncomputable def Through528Caps : ℕ → Limits
  | 526 => FivePackedReplay.Through528.caps526
  | 527 => FivePackedReplay.Through528.caps527
  | _ => ⟨0, 0⟩

private theorem Through528Agreement (i : ℕ) (lower : 526 ≤ i) (upper : i < 528) :
    FivePackedReplay.Through528.observe i = (Through528Caps i).check := by
  have whereAt : i = 526 ∨ i = 527 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through528Segment : ObservedSegment Through528Caps 526 528 FivePackedReplay.Through528.initial FivePackedReplay.Through528.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through528.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through528.replay Through528Agreement

private noncomputable def Through530Caps : ℕ → Limits
  | 528 => FivePackedReplay.Through530.caps528
  | 529 => FivePackedReplay.Through530.caps529
  | _ => ⟨0, 0⟩

private theorem Through530Agreement (i : ℕ) (lower : 528 ≤ i) (upper : i < 530) :
    FivePackedReplay.Through530.observe i = (Through530Caps i).check := by
  have whereAt : i = 528 ∨ i = 529 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through530Segment : ObservedSegment Through530Caps 528 530 FivePackedReplay.Through530.initial FivePackedReplay.Through530.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through530.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through530.replay Through530Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 506 (splitLimits 494 (splitLimits 488 (splitLimits 484 Through484Caps (splitLimits 486 Through486Caps Through488Caps)) (splitLimits 490 Through490Caps (splitLimits 492 Through492Caps Through494Caps))) (splitLimits 500 (splitLimits 496 Through496Caps (splitLimits 498 Through498Caps Through500Caps)) (splitLimits 502 Through502Caps (splitLimits 504 Through504Caps Through506Caps)))) (splitLimits 518 (splitLimits 512 (splitLimits 508 Through508Caps (splitLimits 510 Through510Caps Through512Caps)) (splitLimits 514 Through514Caps (splitLimits 516 Through516Caps Through518Caps))) (splitLimits 524 (splitLimits 520 Through520Caps (splitLimits 522 Through522Caps Through524Caps)) (splitLimits 526 Through526Caps (splitLimits 528 Through528Caps Through530Caps)))))

theorem segment : ObservedSegment limits 482 530
    FivePackedReplay.Through484.initial FivePackedReplay.Through530.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through484Segment (ObservedSegment.join Through486Segment Through488Segment)) (ObservedSegment.join Through490Segment (ObservedSegment.join Through492Segment Through494Segment))) (ObservedSegment.join (ObservedSegment.join Through496Segment (ObservedSegment.join Through498Segment Through500Segment)) (ObservedSegment.join Through502Segment (ObservedSegment.join Through504Segment Through506Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through508Segment (ObservedSegment.join Through510Segment Through512Segment)) (ObservedSegment.join Through514Segment (ObservedSegment.join Through516Segment Through518Segment))) (ObservedSegment.join (ObservedSegment.join Through520Segment (ObservedSegment.join Through522Segment Through524Segment)) (ObservedSegment.join Through526Segment (ObservedSegment.join Through528Segment Through530Segment)))))

end FiveObservedChunk530
