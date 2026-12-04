import OppermannP2.HalfTerminalFiveObservedAssembly
import Through532
import Through534
import Through536
import Through538
import Through540
import Through542
import Through544
import Through546
import Through548
import Through550
import Through552
import Through554
import Through556
import Through558
import Through560
import Through562
import Through564
import Through566
import Through568
import Through570
import Through572
import Through574
import Through576
import Through578
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk578

private noncomputable def Through532Caps : ℕ → Limits
  | 530 => FivePackedReplay.Through532.caps530
  | 531 => FivePackedReplay.Through532.caps531
  | _ => ⟨0, 0⟩

private theorem Through532Agreement (i : ℕ) (lower : 530 ≤ i) (upper : i < 532) :
    FivePackedReplay.Through532.observe i = (Through532Caps i).check := by
  have whereAt : i = 530 ∨ i = 531 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through532Segment : ObservedSegment Through532Caps 530 532 FivePackedReplay.Through532.initial FivePackedReplay.Through532.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through532.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through532.replay Through532Agreement

private noncomputable def Through534Caps : ℕ → Limits
  | 532 => FivePackedReplay.Through534.caps532
  | 533 => FivePackedReplay.Through534.caps533
  | _ => ⟨0, 0⟩

private theorem Through534Agreement (i : ℕ) (lower : 532 ≤ i) (upper : i < 534) :
    FivePackedReplay.Through534.observe i = (Through534Caps i).check := by
  have whereAt : i = 532 ∨ i = 533 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through534Segment : ObservedSegment Through534Caps 532 534 FivePackedReplay.Through534.initial FivePackedReplay.Through534.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through534.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through534.replay Through534Agreement

private noncomputable def Through536Caps : ℕ → Limits
  | 534 => FivePackedReplay.Through536.caps534
  | 535 => FivePackedReplay.Through536.caps535
  | _ => ⟨0, 0⟩

private theorem Through536Agreement (i : ℕ) (lower : 534 ≤ i) (upper : i < 536) :
    FivePackedReplay.Through536.observe i = (Through536Caps i).check := by
  have whereAt : i = 534 ∨ i = 535 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through536Segment : ObservedSegment Through536Caps 534 536 FivePackedReplay.Through536.initial FivePackedReplay.Through536.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through536.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through536.replay Through536Agreement

private noncomputable def Through538Caps : ℕ → Limits
  | 536 => FivePackedReplay.Through538.caps536
  | 537 => FivePackedReplay.Through538.caps537
  | _ => ⟨0, 0⟩

private theorem Through538Agreement (i : ℕ) (lower : 536 ≤ i) (upper : i < 538) :
    FivePackedReplay.Through538.observe i = (Through538Caps i).check := by
  have whereAt : i = 536 ∨ i = 537 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through538Segment : ObservedSegment Through538Caps 536 538 FivePackedReplay.Through538.initial FivePackedReplay.Through538.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through538.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through538.replay Through538Agreement

private noncomputable def Through540Caps : ℕ → Limits
  | 538 => FivePackedReplay.Through540.caps538
  | 539 => FivePackedReplay.Through540.caps539
  | _ => ⟨0, 0⟩

private theorem Through540Agreement (i : ℕ) (lower : 538 ≤ i) (upper : i < 540) :
    FivePackedReplay.Through540.observe i = (Through540Caps i).check := by
  have whereAt : i = 538 ∨ i = 539 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through540Segment : ObservedSegment Through540Caps 538 540 FivePackedReplay.Through540.initial FivePackedReplay.Through540.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through540.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through540.replay Through540Agreement

private noncomputable def Through542Caps : ℕ → Limits
  | 540 => FivePackedReplay.Through542.caps540
  | 541 => FivePackedReplay.Through542.caps541
  | _ => ⟨0, 0⟩

private theorem Through542Agreement (i : ℕ) (lower : 540 ≤ i) (upper : i < 542) :
    FivePackedReplay.Through542.observe i = (Through542Caps i).check := by
  have whereAt : i = 540 ∨ i = 541 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through542Segment : ObservedSegment Through542Caps 540 542 FivePackedReplay.Through542.initial FivePackedReplay.Through542.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through542.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through542.replay Through542Agreement

private noncomputable def Through544Caps : ℕ → Limits
  | 542 => FivePackedReplay.Through544.caps542
  | 543 => FivePackedReplay.Through544.caps543
  | _ => ⟨0, 0⟩

private theorem Through544Agreement (i : ℕ) (lower : 542 ≤ i) (upper : i < 544) :
    FivePackedReplay.Through544.observe i = (Through544Caps i).check := by
  have whereAt : i = 542 ∨ i = 543 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through544Segment : ObservedSegment Through544Caps 542 544 FivePackedReplay.Through544.initial FivePackedReplay.Through544.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through544.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through544.replay Through544Agreement

private noncomputable def Through546Caps : ℕ → Limits
  | 544 => FivePackedReplay.Through546.caps544
  | 545 => FivePackedReplay.Through546.caps545
  | _ => ⟨0, 0⟩

private theorem Through546Agreement (i : ℕ) (lower : 544 ≤ i) (upper : i < 546) :
    FivePackedReplay.Through546.observe i = (Through546Caps i).check := by
  have whereAt : i = 544 ∨ i = 545 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through546Segment : ObservedSegment Through546Caps 544 546 FivePackedReplay.Through546.initial FivePackedReplay.Through546.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through546.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through546.replay Through546Agreement

private noncomputable def Through548Caps : ℕ → Limits
  | 546 => FivePackedReplay.Through548.caps546
  | 547 => FivePackedReplay.Through548.caps547
  | _ => ⟨0, 0⟩

private theorem Through548Agreement (i : ℕ) (lower : 546 ≤ i) (upper : i < 548) :
    FivePackedReplay.Through548.observe i = (Through548Caps i).check := by
  have whereAt : i = 546 ∨ i = 547 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through548Segment : ObservedSegment Through548Caps 546 548 FivePackedReplay.Through548.initial FivePackedReplay.Through548.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through548.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through548.replay Through548Agreement

private noncomputable def Through550Caps : ℕ → Limits
  | 548 => FivePackedReplay.Through550.caps548
  | 549 => FivePackedReplay.Through550.caps549
  | _ => ⟨0, 0⟩

private theorem Through550Agreement (i : ℕ) (lower : 548 ≤ i) (upper : i < 550) :
    FivePackedReplay.Through550.observe i = (Through550Caps i).check := by
  have whereAt : i = 548 ∨ i = 549 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through550Segment : ObservedSegment Through550Caps 548 550 FivePackedReplay.Through550.initial FivePackedReplay.Through550.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through550.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through550.replay Through550Agreement

private noncomputable def Through552Caps : ℕ → Limits
  | 550 => FivePackedReplay.Through552.caps550
  | 551 => FivePackedReplay.Through552.caps551
  | _ => ⟨0, 0⟩

private theorem Through552Agreement (i : ℕ) (lower : 550 ≤ i) (upper : i < 552) :
    FivePackedReplay.Through552.observe i = (Through552Caps i).check := by
  have whereAt : i = 550 ∨ i = 551 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through552Segment : ObservedSegment Through552Caps 550 552 FivePackedReplay.Through552.initial FivePackedReplay.Through552.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through552.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through552.replay Through552Agreement

private noncomputable def Through554Caps : ℕ → Limits
  | 552 => FivePackedReplay.Through554.caps552
  | 553 => FivePackedReplay.Through554.caps553
  | _ => ⟨0, 0⟩

private theorem Through554Agreement (i : ℕ) (lower : 552 ≤ i) (upper : i < 554) :
    FivePackedReplay.Through554.observe i = (Through554Caps i).check := by
  have whereAt : i = 552 ∨ i = 553 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through554Segment : ObservedSegment Through554Caps 552 554 FivePackedReplay.Through554.initial FivePackedReplay.Through554.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through554.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through554.replay Through554Agreement

private noncomputable def Through556Caps : ℕ → Limits
  | 554 => FivePackedReplay.Through556.caps554
  | 555 => FivePackedReplay.Through556.caps555
  | _ => ⟨0, 0⟩

private theorem Through556Agreement (i : ℕ) (lower : 554 ≤ i) (upper : i < 556) :
    FivePackedReplay.Through556.observe i = (Through556Caps i).check := by
  have whereAt : i = 554 ∨ i = 555 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through556Segment : ObservedSegment Through556Caps 554 556 FivePackedReplay.Through556.initial FivePackedReplay.Through556.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through556.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through556.replay Through556Agreement

private noncomputable def Through558Caps : ℕ → Limits
  | 556 => FivePackedReplay.Through558.caps556
  | 557 => FivePackedReplay.Through558.caps557
  | _ => ⟨0, 0⟩

private theorem Through558Agreement (i : ℕ) (lower : 556 ≤ i) (upper : i < 558) :
    FivePackedReplay.Through558.observe i = (Through558Caps i).check := by
  have whereAt : i = 556 ∨ i = 557 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through558Segment : ObservedSegment Through558Caps 556 558 FivePackedReplay.Through558.initial FivePackedReplay.Through558.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through558.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through558.replay Through558Agreement

private noncomputable def Through560Caps : ℕ → Limits
  | 558 => FivePackedReplay.Through560.caps558
  | 559 => FivePackedReplay.Through560.caps559
  | _ => ⟨0, 0⟩

private theorem Through560Agreement (i : ℕ) (lower : 558 ≤ i) (upper : i < 560) :
    FivePackedReplay.Through560.observe i = (Through560Caps i).check := by
  have whereAt : i = 558 ∨ i = 559 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through560Segment : ObservedSegment Through560Caps 558 560 FivePackedReplay.Through560.initial FivePackedReplay.Through560.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through560.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through560.replay Through560Agreement

private noncomputable def Through562Caps : ℕ → Limits
  | 560 => FivePackedReplay.Through562.caps560
  | 561 => FivePackedReplay.Through562.caps561
  | _ => ⟨0, 0⟩

private theorem Through562Agreement (i : ℕ) (lower : 560 ≤ i) (upper : i < 562) :
    FivePackedReplay.Through562.observe i = (Through562Caps i).check := by
  have whereAt : i = 560 ∨ i = 561 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through562Segment : ObservedSegment Through562Caps 560 562 FivePackedReplay.Through562.initial FivePackedReplay.Through562.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through562.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through562.replay Through562Agreement

private noncomputable def Through564Caps : ℕ → Limits
  | 562 => FivePackedReplay.Through564.caps562
  | 563 => FivePackedReplay.Through564.caps563
  | _ => ⟨0, 0⟩

private theorem Through564Agreement (i : ℕ) (lower : 562 ≤ i) (upper : i < 564) :
    FivePackedReplay.Through564.observe i = (Through564Caps i).check := by
  have whereAt : i = 562 ∨ i = 563 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through564Segment : ObservedSegment Through564Caps 562 564 FivePackedReplay.Through564.initial FivePackedReplay.Through564.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through564.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through564.replay Through564Agreement

private noncomputable def Through566Caps : ℕ → Limits
  | 564 => FivePackedReplay.Through566.caps564
  | 565 => FivePackedReplay.Through566.caps565
  | _ => ⟨0, 0⟩

private theorem Through566Agreement (i : ℕ) (lower : 564 ≤ i) (upper : i < 566) :
    FivePackedReplay.Through566.observe i = (Through566Caps i).check := by
  have whereAt : i = 564 ∨ i = 565 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through566Segment : ObservedSegment Through566Caps 564 566 FivePackedReplay.Through566.initial FivePackedReplay.Through566.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through566.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through566.replay Through566Agreement

private noncomputable def Through568Caps : ℕ → Limits
  | 566 => FivePackedReplay.Through568.caps566
  | 567 => FivePackedReplay.Through568.caps567
  | _ => ⟨0, 0⟩

private theorem Through568Agreement (i : ℕ) (lower : 566 ≤ i) (upper : i < 568) :
    FivePackedReplay.Through568.observe i = (Through568Caps i).check := by
  have whereAt : i = 566 ∨ i = 567 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through568Segment : ObservedSegment Through568Caps 566 568 FivePackedReplay.Through568.initial FivePackedReplay.Through568.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through568.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through568.replay Through568Agreement

private noncomputable def Through570Caps : ℕ → Limits
  | 568 => FivePackedReplay.Through570.caps568
  | 569 => FivePackedReplay.Through570.caps569
  | _ => ⟨0, 0⟩

private theorem Through570Agreement (i : ℕ) (lower : 568 ≤ i) (upper : i < 570) :
    FivePackedReplay.Through570.observe i = (Through570Caps i).check := by
  have whereAt : i = 568 ∨ i = 569 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through570Segment : ObservedSegment Through570Caps 568 570 FivePackedReplay.Through570.initial FivePackedReplay.Through570.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through570.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through570.replay Through570Agreement

private noncomputable def Through572Caps : ℕ → Limits
  | 570 => FivePackedReplay.Through572.caps570
  | 571 => FivePackedReplay.Through572.caps571
  | _ => ⟨0, 0⟩

private theorem Through572Agreement (i : ℕ) (lower : 570 ≤ i) (upper : i < 572) :
    FivePackedReplay.Through572.observe i = (Through572Caps i).check := by
  have whereAt : i = 570 ∨ i = 571 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through572Segment : ObservedSegment Through572Caps 570 572 FivePackedReplay.Through572.initial FivePackedReplay.Through572.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through572.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through572.replay Through572Agreement

private noncomputable def Through574Caps : ℕ → Limits
  | 572 => FivePackedReplay.Through574.caps572
  | 573 => FivePackedReplay.Through574.caps573
  | _ => ⟨0, 0⟩

private theorem Through574Agreement (i : ℕ) (lower : 572 ≤ i) (upper : i < 574) :
    FivePackedReplay.Through574.observe i = (Through574Caps i).check := by
  have whereAt : i = 572 ∨ i = 573 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through574Segment : ObservedSegment Through574Caps 572 574 FivePackedReplay.Through574.initial FivePackedReplay.Through574.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through574.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through574.replay Through574Agreement

private noncomputable def Through576Caps : ℕ → Limits
  | 574 => FivePackedReplay.Through576.caps574
  | 575 => FivePackedReplay.Through576.caps575
  | _ => ⟨0, 0⟩

private theorem Through576Agreement (i : ℕ) (lower : 574 ≤ i) (upper : i < 576) :
    FivePackedReplay.Through576.observe i = (Through576Caps i).check := by
  have whereAt : i = 574 ∨ i = 575 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through576Segment : ObservedSegment Through576Caps 574 576 FivePackedReplay.Through576.initial FivePackedReplay.Through576.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through576.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through576.replay Through576Agreement

private noncomputable def Through578Caps : ℕ → Limits
  | 576 => FivePackedReplay.Through578.caps576
  | 577 => FivePackedReplay.Through578.caps577
  | _ => ⟨0, 0⟩

private theorem Through578Agreement (i : ℕ) (lower : 576 ≤ i) (upper : i < 578) :
    FivePackedReplay.Through578.observe i = (Through578Caps i).check := by
  have whereAt : i = 576 ∨ i = 577 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through578Segment : ObservedSegment Through578Caps 576 578 FivePackedReplay.Through578.initial FivePackedReplay.Through578.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through578.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through578.replay Through578Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 554 (splitLimits 542 (splitLimits 536 (splitLimits 532 Through532Caps (splitLimits 534 Through534Caps Through536Caps)) (splitLimits 538 Through538Caps (splitLimits 540 Through540Caps Through542Caps))) (splitLimits 548 (splitLimits 544 Through544Caps (splitLimits 546 Through546Caps Through548Caps)) (splitLimits 550 Through550Caps (splitLimits 552 Through552Caps Through554Caps)))) (splitLimits 566 (splitLimits 560 (splitLimits 556 Through556Caps (splitLimits 558 Through558Caps Through560Caps)) (splitLimits 562 Through562Caps (splitLimits 564 Through564Caps Through566Caps))) (splitLimits 572 (splitLimits 568 Through568Caps (splitLimits 570 Through570Caps Through572Caps)) (splitLimits 574 Through574Caps (splitLimits 576 Through576Caps Through578Caps)))))

theorem segment : ObservedSegment limits 530 578
    FivePackedReplay.Through532.initial FivePackedReplay.Through578.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through532Segment (ObservedSegment.join Through534Segment Through536Segment)) (ObservedSegment.join Through538Segment (ObservedSegment.join Through540Segment Through542Segment))) (ObservedSegment.join (ObservedSegment.join Through544Segment (ObservedSegment.join Through546Segment Through548Segment)) (ObservedSegment.join Through550Segment (ObservedSegment.join Through552Segment Through554Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through556Segment (ObservedSegment.join Through558Segment Through560Segment)) (ObservedSegment.join Through562Segment (ObservedSegment.join Through564Segment Through566Segment))) (ObservedSegment.join (ObservedSegment.join Through568Segment (ObservedSegment.join Through570Segment Through572Segment)) (ObservedSegment.join Through574Segment (ObservedSegment.join Through576Segment Through578Segment)))))

end FiveObservedChunk578
