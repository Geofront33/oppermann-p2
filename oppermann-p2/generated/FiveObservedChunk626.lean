import OppermannP2.HalfTerminalFiveObservedAssembly
import Through580
import Through582
import Through584
import Through586
import Through588
import Through590
import Through592
import Through594
import Through596
import Through598
import Through600
import Through602
import Through604
import Through606
import Through608
import Through610
import Through612
import Through614
import Through616
import Through618
import Through620
import Through622
import Through624
import Through626
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk626

private noncomputable def Through580Caps : ℕ → Limits
  | 578 => FivePackedReplay.Through580.caps578
  | 579 => FivePackedReplay.Through580.caps579
  | _ => ⟨0, 0⟩

private theorem Through580Agreement (i : ℕ) (lower : 578 ≤ i) (upper : i < 580) :
    FivePackedReplay.Through580.observe i = (Through580Caps i).check := by
  have whereAt : i = 578 ∨ i = 579 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through580Segment : ObservedSegment Through580Caps 578 580 FivePackedReplay.Through580.initial FivePackedReplay.Through580.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through580.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through580.replay Through580Agreement

private noncomputable def Through582Caps : ℕ → Limits
  | 580 => FivePackedReplay.Through582.caps580
  | 581 => FivePackedReplay.Through582.caps581
  | _ => ⟨0, 0⟩

private theorem Through582Agreement (i : ℕ) (lower : 580 ≤ i) (upper : i < 582) :
    FivePackedReplay.Through582.observe i = (Through582Caps i).check := by
  have whereAt : i = 580 ∨ i = 581 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through582Segment : ObservedSegment Through582Caps 580 582 FivePackedReplay.Through582.initial FivePackedReplay.Through582.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through582.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through582.replay Through582Agreement

private noncomputable def Through584Caps : ℕ → Limits
  | 582 => FivePackedReplay.Through584.caps582
  | 583 => FivePackedReplay.Through584.caps583
  | _ => ⟨0, 0⟩

private theorem Through584Agreement (i : ℕ) (lower : 582 ≤ i) (upper : i < 584) :
    FivePackedReplay.Through584.observe i = (Through584Caps i).check := by
  have whereAt : i = 582 ∨ i = 583 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through584Segment : ObservedSegment Through584Caps 582 584 FivePackedReplay.Through584.initial FivePackedReplay.Through584.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through584.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through584.replay Through584Agreement

private noncomputable def Through586Caps : ℕ → Limits
  | 584 => FivePackedReplay.Through586.caps584
  | 585 => FivePackedReplay.Through586.caps585
  | _ => ⟨0, 0⟩

private theorem Through586Agreement (i : ℕ) (lower : 584 ≤ i) (upper : i < 586) :
    FivePackedReplay.Through586.observe i = (Through586Caps i).check := by
  have whereAt : i = 584 ∨ i = 585 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through586Segment : ObservedSegment Through586Caps 584 586 FivePackedReplay.Through586.initial FivePackedReplay.Through586.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through586.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through586.replay Through586Agreement

private noncomputable def Through588Caps : ℕ → Limits
  | 586 => FivePackedReplay.Through588.caps586
  | 587 => FivePackedReplay.Through588.caps587
  | _ => ⟨0, 0⟩

private theorem Through588Agreement (i : ℕ) (lower : 586 ≤ i) (upper : i < 588) :
    FivePackedReplay.Through588.observe i = (Through588Caps i).check := by
  have whereAt : i = 586 ∨ i = 587 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through588Segment : ObservedSegment Through588Caps 586 588 FivePackedReplay.Through588.initial FivePackedReplay.Through588.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through588.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through588.replay Through588Agreement

private noncomputable def Through590Caps : ℕ → Limits
  | 588 => FivePackedReplay.Through590.caps588
  | 589 => FivePackedReplay.Through590.caps589
  | _ => ⟨0, 0⟩

private theorem Through590Agreement (i : ℕ) (lower : 588 ≤ i) (upper : i < 590) :
    FivePackedReplay.Through590.observe i = (Through590Caps i).check := by
  have whereAt : i = 588 ∨ i = 589 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through590Segment : ObservedSegment Through590Caps 588 590 FivePackedReplay.Through590.initial FivePackedReplay.Through590.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through590.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through590.replay Through590Agreement

private noncomputable def Through592Caps : ℕ → Limits
  | 590 => FivePackedReplay.Through592.caps590
  | 591 => FivePackedReplay.Through592.caps591
  | _ => ⟨0, 0⟩

private theorem Through592Agreement (i : ℕ) (lower : 590 ≤ i) (upper : i < 592) :
    FivePackedReplay.Through592.observe i = (Through592Caps i).check := by
  have whereAt : i = 590 ∨ i = 591 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through592Segment : ObservedSegment Through592Caps 590 592 FivePackedReplay.Through592.initial FivePackedReplay.Through592.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through592.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through592.replay Through592Agreement

private noncomputable def Through594Caps : ℕ → Limits
  | 592 => FivePackedReplay.Through594.caps592
  | 593 => FivePackedReplay.Through594.caps593
  | _ => ⟨0, 0⟩

private theorem Through594Agreement (i : ℕ) (lower : 592 ≤ i) (upper : i < 594) :
    FivePackedReplay.Through594.observe i = (Through594Caps i).check := by
  have whereAt : i = 592 ∨ i = 593 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through594Segment : ObservedSegment Through594Caps 592 594 FivePackedReplay.Through594.initial FivePackedReplay.Through594.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through594.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through594.replay Through594Agreement

private noncomputable def Through596Caps : ℕ → Limits
  | 594 => FivePackedReplay.Through596.caps594
  | 595 => FivePackedReplay.Through596.caps595
  | _ => ⟨0, 0⟩

private theorem Through596Agreement (i : ℕ) (lower : 594 ≤ i) (upper : i < 596) :
    FivePackedReplay.Through596.observe i = (Through596Caps i).check := by
  have whereAt : i = 594 ∨ i = 595 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through596Segment : ObservedSegment Through596Caps 594 596 FivePackedReplay.Through596.initial FivePackedReplay.Through596.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through596.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through596.replay Through596Agreement

private noncomputable def Through598Caps : ℕ → Limits
  | 596 => FivePackedReplay.Through598.caps596
  | 597 => FivePackedReplay.Through598.caps597
  | _ => ⟨0, 0⟩

private theorem Through598Agreement (i : ℕ) (lower : 596 ≤ i) (upper : i < 598) :
    FivePackedReplay.Through598.observe i = (Through598Caps i).check := by
  have whereAt : i = 596 ∨ i = 597 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through598Segment : ObservedSegment Through598Caps 596 598 FivePackedReplay.Through598.initial FivePackedReplay.Through598.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through598.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through598.replay Through598Agreement

private noncomputable def Through600Caps : ℕ → Limits
  | 598 => FivePackedReplay.Through600.caps598
  | 599 => FivePackedReplay.Through600.caps599
  | _ => ⟨0, 0⟩

private theorem Through600Agreement (i : ℕ) (lower : 598 ≤ i) (upper : i < 600) :
    FivePackedReplay.Through600.observe i = (Through600Caps i).check := by
  have whereAt : i = 598 ∨ i = 599 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through600Segment : ObservedSegment Through600Caps 598 600 FivePackedReplay.Through600.initial FivePackedReplay.Through600.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through600.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through600.replay Through600Agreement

private noncomputable def Through602Caps : ℕ → Limits
  | 600 => FivePackedReplay.Through602.caps600
  | 601 => FivePackedReplay.Through602.caps601
  | _ => ⟨0, 0⟩

private theorem Through602Agreement (i : ℕ) (lower : 600 ≤ i) (upper : i < 602) :
    FivePackedReplay.Through602.observe i = (Through602Caps i).check := by
  have whereAt : i = 600 ∨ i = 601 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through602Segment : ObservedSegment Through602Caps 600 602 FivePackedReplay.Through602.initial FivePackedReplay.Through602.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through602.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through602.replay Through602Agreement

private noncomputable def Through604Caps : ℕ → Limits
  | 602 => FivePackedReplay.Through604.caps602
  | 603 => FivePackedReplay.Through604.caps603
  | _ => ⟨0, 0⟩

private theorem Through604Agreement (i : ℕ) (lower : 602 ≤ i) (upper : i < 604) :
    FivePackedReplay.Through604.observe i = (Through604Caps i).check := by
  have whereAt : i = 602 ∨ i = 603 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through604Segment : ObservedSegment Through604Caps 602 604 FivePackedReplay.Through604.initial FivePackedReplay.Through604.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through604.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through604.replay Through604Agreement

private noncomputable def Through606Caps : ℕ → Limits
  | 604 => FivePackedReplay.Through606.caps604
  | 605 => FivePackedReplay.Through606.caps605
  | _ => ⟨0, 0⟩

private theorem Through606Agreement (i : ℕ) (lower : 604 ≤ i) (upper : i < 606) :
    FivePackedReplay.Through606.observe i = (Through606Caps i).check := by
  have whereAt : i = 604 ∨ i = 605 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through606Segment : ObservedSegment Through606Caps 604 606 FivePackedReplay.Through606.initial FivePackedReplay.Through606.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through606.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through606.replay Through606Agreement

private noncomputable def Through608Caps : ℕ → Limits
  | 606 => FivePackedReplay.Through608.caps606
  | 607 => FivePackedReplay.Through608.caps607
  | _ => ⟨0, 0⟩

private theorem Through608Agreement (i : ℕ) (lower : 606 ≤ i) (upper : i < 608) :
    FivePackedReplay.Through608.observe i = (Through608Caps i).check := by
  have whereAt : i = 606 ∨ i = 607 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through608Segment : ObservedSegment Through608Caps 606 608 FivePackedReplay.Through608.initial FivePackedReplay.Through608.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through608.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through608.replay Through608Agreement

private noncomputable def Through610Caps : ℕ → Limits
  | 608 => FivePackedReplay.Through610.caps608
  | 609 => FivePackedReplay.Through610.caps609
  | _ => ⟨0, 0⟩

private theorem Through610Agreement (i : ℕ) (lower : 608 ≤ i) (upper : i < 610) :
    FivePackedReplay.Through610.observe i = (Through610Caps i).check := by
  have whereAt : i = 608 ∨ i = 609 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through610Segment : ObservedSegment Through610Caps 608 610 FivePackedReplay.Through610.initial FivePackedReplay.Through610.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through610.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through610.replay Through610Agreement

private noncomputable def Through612Caps : ℕ → Limits
  | 610 => FivePackedReplay.Through612.caps610
  | 611 => FivePackedReplay.Through612.caps611
  | _ => ⟨0, 0⟩

private theorem Through612Agreement (i : ℕ) (lower : 610 ≤ i) (upper : i < 612) :
    FivePackedReplay.Through612.observe i = (Through612Caps i).check := by
  have whereAt : i = 610 ∨ i = 611 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through612Segment : ObservedSegment Through612Caps 610 612 FivePackedReplay.Through612.initial FivePackedReplay.Through612.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through612.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through612.replay Through612Agreement

private noncomputable def Through614Caps : ℕ → Limits
  | 612 => FivePackedReplay.Through614.caps612
  | 613 => FivePackedReplay.Through614.caps613
  | _ => ⟨0, 0⟩

private theorem Through614Agreement (i : ℕ) (lower : 612 ≤ i) (upper : i < 614) :
    FivePackedReplay.Through614.observe i = (Through614Caps i).check := by
  have whereAt : i = 612 ∨ i = 613 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through614Segment : ObservedSegment Through614Caps 612 614 FivePackedReplay.Through614.initial FivePackedReplay.Through614.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through614.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through614.replay Through614Agreement

private noncomputable def Through616Caps : ℕ → Limits
  | 614 => FivePackedReplay.Through616.caps614
  | 615 => FivePackedReplay.Through616.caps615
  | _ => ⟨0, 0⟩

private theorem Through616Agreement (i : ℕ) (lower : 614 ≤ i) (upper : i < 616) :
    FivePackedReplay.Through616.observe i = (Through616Caps i).check := by
  have whereAt : i = 614 ∨ i = 615 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through616Segment : ObservedSegment Through616Caps 614 616 FivePackedReplay.Through616.initial FivePackedReplay.Through616.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through616.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through616.replay Through616Agreement

private noncomputable def Through618Caps : ℕ → Limits
  | 616 => FivePackedReplay.Through618.caps616
  | 617 => FivePackedReplay.Through618.caps617
  | _ => ⟨0, 0⟩

private theorem Through618Agreement (i : ℕ) (lower : 616 ≤ i) (upper : i < 618) :
    FivePackedReplay.Through618.observe i = (Through618Caps i).check := by
  have whereAt : i = 616 ∨ i = 617 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through618Segment : ObservedSegment Through618Caps 616 618 FivePackedReplay.Through618.initial FivePackedReplay.Through618.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through618.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through618.replay Through618Agreement

private noncomputable def Through620Caps : ℕ → Limits
  | 618 => FivePackedReplay.Through620.caps618
  | 619 => FivePackedReplay.Through620.caps619
  | _ => ⟨0, 0⟩

private theorem Through620Agreement (i : ℕ) (lower : 618 ≤ i) (upper : i < 620) :
    FivePackedReplay.Through620.observe i = (Through620Caps i).check := by
  have whereAt : i = 618 ∨ i = 619 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through620Segment : ObservedSegment Through620Caps 618 620 FivePackedReplay.Through620.initial FivePackedReplay.Through620.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through620.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through620.replay Through620Agreement

private noncomputable def Through622Caps : ℕ → Limits
  | 620 => FivePackedReplay.Through622.caps620
  | 621 => FivePackedReplay.Through622.caps621
  | _ => ⟨0, 0⟩

private theorem Through622Agreement (i : ℕ) (lower : 620 ≤ i) (upper : i < 622) :
    FivePackedReplay.Through622.observe i = (Through622Caps i).check := by
  have whereAt : i = 620 ∨ i = 621 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through622Segment : ObservedSegment Through622Caps 620 622 FivePackedReplay.Through622.initial FivePackedReplay.Through622.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through622.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through622.replay Through622Agreement

private noncomputable def Through624Caps : ℕ → Limits
  | 622 => FivePackedReplay.Through624.caps622
  | 623 => FivePackedReplay.Through624.caps623
  | _ => ⟨0, 0⟩

private theorem Through624Agreement (i : ℕ) (lower : 622 ≤ i) (upper : i < 624) :
    FivePackedReplay.Through624.observe i = (Through624Caps i).check := by
  have whereAt : i = 622 ∨ i = 623 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through624Segment : ObservedSegment Through624Caps 622 624 FivePackedReplay.Through624.initial FivePackedReplay.Through624.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through624.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through624.replay Through624Agreement

private noncomputable def Through626Caps : ℕ → Limits
  | 624 => FivePackedReplay.Through626.caps624
  | 625 => FivePackedReplay.Through626.caps625
  | _ => ⟨0, 0⟩

private theorem Through626Agreement (i : ℕ) (lower : 624 ≤ i) (upper : i < 626) :
    FivePackedReplay.Through626.observe i = (Through626Caps i).check := by
  have whereAt : i = 624 ∨ i = 625 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through626Segment : ObservedSegment Through626Caps 624 626 FivePackedReplay.Through626.initial FivePackedReplay.Through626.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through626.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through626.replay Through626Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 602 (splitLimits 590 (splitLimits 584 (splitLimits 580 Through580Caps (splitLimits 582 Through582Caps Through584Caps)) (splitLimits 586 Through586Caps (splitLimits 588 Through588Caps Through590Caps))) (splitLimits 596 (splitLimits 592 Through592Caps (splitLimits 594 Through594Caps Through596Caps)) (splitLimits 598 Through598Caps (splitLimits 600 Through600Caps Through602Caps)))) (splitLimits 614 (splitLimits 608 (splitLimits 604 Through604Caps (splitLimits 606 Through606Caps Through608Caps)) (splitLimits 610 Through610Caps (splitLimits 612 Through612Caps Through614Caps))) (splitLimits 620 (splitLimits 616 Through616Caps (splitLimits 618 Through618Caps Through620Caps)) (splitLimits 622 Through622Caps (splitLimits 624 Through624Caps Through626Caps)))))

theorem segment : ObservedSegment limits 578 626
    FivePackedReplay.Through580.initial FivePackedReplay.Through626.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through580Segment (ObservedSegment.join Through582Segment Through584Segment)) (ObservedSegment.join Through586Segment (ObservedSegment.join Through588Segment Through590Segment))) (ObservedSegment.join (ObservedSegment.join Through592Segment (ObservedSegment.join Through594Segment Through596Segment)) (ObservedSegment.join Through598Segment (ObservedSegment.join Through600Segment Through602Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through604Segment (ObservedSegment.join Through606Segment Through608Segment)) (ObservedSegment.join Through610Segment (ObservedSegment.join Through612Segment Through614Segment))) (ObservedSegment.join (ObservedSegment.join Through616Segment (ObservedSegment.join Through618Segment Through620Segment)) (ObservedSegment.join Through622Segment (ObservedSegment.join Through624Segment Through626Segment)))))

end FiveObservedChunk626
