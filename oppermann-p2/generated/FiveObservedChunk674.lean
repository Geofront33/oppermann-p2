import OppermannP2.HalfTerminalFiveObservedAssembly
import Through628
import Through630
import Through632
import Through634
import Through636
import Through638
import Through640
import Through642
import Through644
import Through646
import Through648
import Through650
import Through652
import Through654
import Through656
import Through658
import Through660
import Through662
import Through664
import Through666
import Through668
import Through670
import Through672
import Through674
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk674

private noncomputable def Through628Caps : ℕ → Limits
  | 626 => FivePackedReplay.Through628.caps626
  | 627 => FivePackedReplay.Through628.caps627
  | _ => ⟨0, 0⟩

private theorem Through628Agreement (i : ℕ) (lower : 626 ≤ i) (upper : i < 628) :
    FivePackedReplay.Through628.observe i = (Through628Caps i).check := by
  have whereAt : i = 626 ∨ i = 627 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through628Segment : ObservedSegment Through628Caps 626 628 FivePackedReplay.Through628.initial FivePackedReplay.Through628.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through628.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through628.replay Through628Agreement

private noncomputable def Through630Caps : ℕ → Limits
  | 628 => FivePackedReplay.Through630.caps628
  | 629 => FivePackedReplay.Through630.caps629
  | _ => ⟨0, 0⟩

private theorem Through630Agreement (i : ℕ) (lower : 628 ≤ i) (upper : i < 630) :
    FivePackedReplay.Through630.observe i = (Through630Caps i).check := by
  have whereAt : i = 628 ∨ i = 629 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through630Segment : ObservedSegment Through630Caps 628 630 FivePackedReplay.Through630.initial FivePackedReplay.Through630.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through630.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through630.replay Through630Agreement

private noncomputable def Through632Caps : ℕ → Limits
  | 630 => FivePackedReplay.Through632.caps630
  | 631 => FivePackedReplay.Through632.caps631
  | _ => ⟨0, 0⟩

private theorem Through632Agreement (i : ℕ) (lower : 630 ≤ i) (upper : i < 632) :
    FivePackedReplay.Through632.observe i = (Through632Caps i).check := by
  have whereAt : i = 630 ∨ i = 631 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through632Segment : ObservedSegment Through632Caps 630 632 FivePackedReplay.Through632.initial FivePackedReplay.Through632.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through632.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through632.replay Through632Agreement

private noncomputable def Through634Caps : ℕ → Limits
  | 632 => FivePackedReplay.Through634.caps632
  | 633 => FivePackedReplay.Through634.caps633
  | _ => ⟨0, 0⟩

private theorem Through634Agreement (i : ℕ) (lower : 632 ≤ i) (upper : i < 634) :
    FivePackedReplay.Through634.observe i = (Through634Caps i).check := by
  have whereAt : i = 632 ∨ i = 633 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through634Segment : ObservedSegment Through634Caps 632 634 FivePackedReplay.Through634.initial FivePackedReplay.Through634.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through634.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through634.replay Through634Agreement

private noncomputable def Through636Caps : ℕ → Limits
  | 634 => FivePackedReplay.Through636.caps634
  | 635 => FivePackedReplay.Through636.caps635
  | _ => ⟨0, 0⟩

private theorem Through636Agreement (i : ℕ) (lower : 634 ≤ i) (upper : i < 636) :
    FivePackedReplay.Through636.observe i = (Through636Caps i).check := by
  have whereAt : i = 634 ∨ i = 635 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through636Segment : ObservedSegment Through636Caps 634 636 FivePackedReplay.Through636.initial FivePackedReplay.Through636.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through636.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through636.replay Through636Agreement

private noncomputable def Through638Caps : ℕ → Limits
  | 636 => FivePackedReplay.Through638.caps636
  | 637 => FivePackedReplay.Through638.caps637
  | _ => ⟨0, 0⟩

private theorem Through638Agreement (i : ℕ) (lower : 636 ≤ i) (upper : i < 638) :
    FivePackedReplay.Through638.observe i = (Through638Caps i).check := by
  have whereAt : i = 636 ∨ i = 637 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through638Segment : ObservedSegment Through638Caps 636 638 FivePackedReplay.Through638.initial FivePackedReplay.Through638.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through638.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through638.replay Through638Agreement

private noncomputable def Through640Caps : ℕ → Limits
  | 638 => FivePackedReplay.Through640.caps638
  | 639 => FivePackedReplay.Through640.caps639
  | _ => ⟨0, 0⟩

private theorem Through640Agreement (i : ℕ) (lower : 638 ≤ i) (upper : i < 640) :
    FivePackedReplay.Through640.observe i = (Through640Caps i).check := by
  have whereAt : i = 638 ∨ i = 639 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through640Segment : ObservedSegment Through640Caps 638 640 FivePackedReplay.Through640.initial FivePackedReplay.Through640.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through640.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through640.replay Through640Agreement

private noncomputable def Through642Caps : ℕ → Limits
  | 640 => FivePackedReplay.Through642.caps640
  | 641 => FivePackedReplay.Through642.caps641
  | _ => ⟨0, 0⟩

private theorem Through642Agreement (i : ℕ) (lower : 640 ≤ i) (upper : i < 642) :
    FivePackedReplay.Through642.observe i = (Through642Caps i).check := by
  have whereAt : i = 640 ∨ i = 641 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through642Segment : ObservedSegment Through642Caps 640 642 FivePackedReplay.Through642.initial FivePackedReplay.Through642.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through642.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through642.replay Through642Agreement

private noncomputable def Through644Caps : ℕ → Limits
  | 642 => FivePackedReplay.Through644.caps642
  | 643 => FivePackedReplay.Through644.caps643
  | _ => ⟨0, 0⟩

private theorem Through644Agreement (i : ℕ) (lower : 642 ≤ i) (upper : i < 644) :
    FivePackedReplay.Through644.observe i = (Through644Caps i).check := by
  have whereAt : i = 642 ∨ i = 643 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through644Segment : ObservedSegment Through644Caps 642 644 FivePackedReplay.Through644.initial FivePackedReplay.Through644.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through644.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through644.replay Through644Agreement

private noncomputable def Through646Caps : ℕ → Limits
  | 644 => FivePackedReplay.Through646.caps644
  | 645 => FivePackedReplay.Through646.caps645
  | _ => ⟨0, 0⟩

private theorem Through646Agreement (i : ℕ) (lower : 644 ≤ i) (upper : i < 646) :
    FivePackedReplay.Through646.observe i = (Through646Caps i).check := by
  have whereAt : i = 644 ∨ i = 645 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through646Segment : ObservedSegment Through646Caps 644 646 FivePackedReplay.Through646.initial FivePackedReplay.Through646.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through646.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through646.replay Through646Agreement

private noncomputable def Through648Caps : ℕ → Limits
  | 646 => FivePackedReplay.Through648.caps646
  | 647 => FivePackedReplay.Through648.caps647
  | _ => ⟨0, 0⟩

private theorem Through648Agreement (i : ℕ) (lower : 646 ≤ i) (upper : i < 648) :
    FivePackedReplay.Through648.observe i = (Through648Caps i).check := by
  have whereAt : i = 646 ∨ i = 647 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through648Segment : ObservedSegment Through648Caps 646 648 FivePackedReplay.Through648.initial FivePackedReplay.Through648.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through648.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through648.replay Through648Agreement

private noncomputable def Through650Caps : ℕ → Limits
  | 648 => FivePackedReplay.Through650.caps648
  | 649 => FivePackedReplay.Through650.caps649
  | _ => ⟨0, 0⟩

private theorem Through650Agreement (i : ℕ) (lower : 648 ≤ i) (upper : i < 650) :
    FivePackedReplay.Through650.observe i = (Through650Caps i).check := by
  have whereAt : i = 648 ∨ i = 649 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through650Segment : ObservedSegment Through650Caps 648 650 FivePackedReplay.Through650.initial FivePackedReplay.Through650.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through650.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through650.replay Through650Agreement

private noncomputable def Through652Caps : ℕ → Limits
  | 650 => FivePackedReplay.Through652.caps650
  | 651 => FivePackedReplay.Through652.caps651
  | _ => ⟨0, 0⟩

private theorem Through652Agreement (i : ℕ) (lower : 650 ≤ i) (upper : i < 652) :
    FivePackedReplay.Through652.observe i = (Through652Caps i).check := by
  have whereAt : i = 650 ∨ i = 651 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through652Segment : ObservedSegment Through652Caps 650 652 FivePackedReplay.Through652.initial FivePackedReplay.Through652.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through652.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through652.replay Through652Agreement

private noncomputable def Through654Caps : ℕ → Limits
  | 652 => FivePackedReplay.Through654.caps652
  | 653 => FivePackedReplay.Through654.caps653
  | _ => ⟨0, 0⟩

private theorem Through654Agreement (i : ℕ) (lower : 652 ≤ i) (upper : i < 654) :
    FivePackedReplay.Through654.observe i = (Through654Caps i).check := by
  have whereAt : i = 652 ∨ i = 653 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through654Segment : ObservedSegment Through654Caps 652 654 FivePackedReplay.Through654.initial FivePackedReplay.Through654.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through654.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through654.replay Through654Agreement

private noncomputable def Through656Caps : ℕ → Limits
  | 654 => FivePackedReplay.Through656.caps654
  | 655 => FivePackedReplay.Through656.caps655
  | _ => ⟨0, 0⟩

private theorem Through656Agreement (i : ℕ) (lower : 654 ≤ i) (upper : i < 656) :
    FivePackedReplay.Through656.observe i = (Through656Caps i).check := by
  have whereAt : i = 654 ∨ i = 655 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through656Segment : ObservedSegment Through656Caps 654 656 FivePackedReplay.Through656.initial FivePackedReplay.Through656.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through656.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through656.replay Through656Agreement

private noncomputable def Through658Caps : ℕ → Limits
  | 656 => FivePackedReplay.Through658.caps656
  | 657 => FivePackedReplay.Through658.caps657
  | _ => ⟨0, 0⟩

private theorem Through658Agreement (i : ℕ) (lower : 656 ≤ i) (upper : i < 658) :
    FivePackedReplay.Through658.observe i = (Through658Caps i).check := by
  have whereAt : i = 656 ∨ i = 657 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through658Segment : ObservedSegment Through658Caps 656 658 FivePackedReplay.Through658.initial FivePackedReplay.Through658.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through658.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through658.replay Through658Agreement

private noncomputable def Through660Caps : ℕ → Limits
  | 658 => FivePackedReplay.Through660.caps658
  | 659 => FivePackedReplay.Through660.caps659
  | _ => ⟨0, 0⟩

private theorem Through660Agreement (i : ℕ) (lower : 658 ≤ i) (upper : i < 660) :
    FivePackedReplay.Through660.observe i = (Through660Caps i).check := by
  have whereAt : i = 658 ∨ i = 659 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through660Segment : ObservedSegment Through660Caps 658 660 FivePackedReplay.Through660.initial FivePackedReplay.Through660.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through660.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through660.replay Through660Agreement

private noncomputable def Through662Caps : ℕ → Limits
  | 660 => FivePackedReplay.Through662.caps660
  | 661 => FivePackedReplay.Through662.caps661
  | _ => ⟨0, 0⟩

private theorem Through662Agreement (i : ℕ) (lower : 660 ≤ i) (upper : i < 662) :
    FivePackedReplay.Through662.observe i = (Through662Caps i).check := by
  have whereAt : i = 660 ∨ i = 661 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through662Segment : ObservedSegment Through662Caps 660 662 FivePackedReplay.Through662.initial FivePackedReplay.Through662.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through662.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through662.replay Through662Agreement

private noncomputable def Through664Caps : ℕ → Limits
  | 662 => FivePackedReplay.Through664.caps662
  | 663 => FivePackedReplay.Through664.caps663
  | _ => ⟨0, 0⟩

private theorem Through664Agreement (i : ℕ) (lower : 662 ≤ i) (upper : i < 664) :
    FivePackedReplay.Through664.observe i = (Through664Caps i).check := by
  have whereAt : i = 662 ∨ i = 663 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through664Segment : ObservedSegment Through664Caps 662 664 FivePackedReplay.Through664.initial FivePackedReplay.Through664.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through664.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through664.replay Through664Agreement

private noncomputable def Through666Caps : ℕ → Limits
  | 664 => FivePackedReplay.Through666.caps664
  | 665 => FivePackedReplay.Through666.caps665
  | _ => ⟨0, 0⟩

private theorem Through666Agreement (i : ℕ) (lower : 664 ≤ i) (upper : i < 666) :
    FivePackedReplay.Through666.observe i = (Through666Caps i).check := by
  have whereAt : i = 664 ∨ i = 665 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through666Segment : ObservedSegment Through666Caps 664 666 FivePackedReplay.Through666.initial FivePackedReplay.Through666.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through666.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through666.replay Through666Agreement

private noncomputable def Through668Caps : ℕ → Limits
  | 666 => FivePackedReplay.Through668.caps666
  | 667 => FivePackedReplay.Through668.caps667
  | _ => ⟨0, 0⟩

private theorem Through668Agreement (i : ℕ) (lower : 666 ≤ i) (upper : i < 668) :
    FivePackedReplay.Through668.observe i = (Through668Caps i).check := by
  have whereAt : i = 666 ∨ i = 667 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through668Segment : ObservedSegment Through668Caps 666 668 FivePackedReplay.Through668.initial FivePackedReplay.Through668.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through668.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through668.replay Through668Agreement

private noncomputable def Through670Caps : ℕ → Limits
  | 668 => FivePackedReplay.Through670.caps668
  | 669 => FivePackedReplay.Through670.caps669
  | _ => ⟨0, 0⟩

private theorem Through670Agreement (i : ℕ) (lower : 668 ≤ i) (upper : i < 670) :
    FivePackedReplay.Through670.observe i = (Through670Caps i).check := by
  have whereAt : i = 668 ∨ i = 669 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through670Segment : ObservedSegment Through670Caps 668 670 FivePackedReplay.Through670.initial FivePackedReplay.Through670.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through670.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through670.replay Through670Agreement

private noncomputable def Through672Caps : ℕ → Limits
  | 670 => FivePackedReplay.Through672.caps670
  | 671 => FivePackedReplay.Through672.caps671
  | _ => ⟨0, 0⟩

private theorem Through672Agreement (i : ℕ) (lower : 670 ≤ i) (upper : i < 672) :
    FivePackedReplay.Through672.observe i = (Through672Caps i).check := by
  have whereAt : i = 670 ∨ i = 671 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through672Segment : ObservedSegment Through672Caps 670 672 FivePackedReplay.Through672.initial FivePackedReplay.Through672.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through672.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through672.replay Through672Agreement

private noncomputable def Through674Caps : ℕ → Limits
  | 672 => FivePackedReplay.Through674.caps672
  | 673 => FivePackedReplay.Through674.caps673
  | _ => ⟨0, 0⟩

private theorem Through674Agreement (i : ℕ) (lower : 672 ≤ i) (upper : i < 674) :
    FivePackedReplay.Through674.observe i = (Through674Caps i).check := by
  have whereAt : i = 672 ∨ i = 673 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through674Segment : ObservedSegment Through674Caps 672 674 FivePackedReplay.Through674.initial FivePackedReplay.Through674.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through674.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through674.replay Through674Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 650 (splitLimits 638 (splitLimits 632 (splitLimits 628 Through628Caps (splitLimits 630 Through630Caps Through632Caps)) (splitLimits 634 Through634Caps (splitLimits 636 Through636Caps Through638Caps))) (splitLimits 644 (splitLimits 640 Through640Caps (splitLimits 642 Through642Caps Through644Caps)) (splitLimits 646 Through646Caps (splitLimits 648 Through648Caps Through650Caps)))) (splitLimits 662 (splitLimits 656 (splitLimits 652 Through652Caps (splitLimits 654 Through654Caps Through656Caps)) (splitLimits 658 Through658Caps (splitLimits 660 Through660Caps Through662Caps))) (splitLimits 668 (splitLimits 664 Through664Caps (splitLimits 666 Through666Caps Through668Caps)) (splitLimits 670 Through670Caps (splitLimits 672 Through672Caps Through674Caps)))))

theorem segment : ObservedSegment limits 626 674
    FivePackedReplay.Through628.initial FivePackedReplay.Through674.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through628Segment (ObservedSegment.join Through630Segment Through632Segment)) (ObservedSegment.join Through634Segment (ObservedSegment.join Through636Segment Through638Segment))) (ObservedSegment.join (ObservedSegment.join Through640Segment (ObservedSegment.join Through642Segment Through644Segment)) (ObservedSegment.join Through646Segment (ObservedSegment.join Through648Segment Through650Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through652Segment (ObservedSegment.join Through654Segment Through656Segment)) (ObservedSegment.join Through658Segment (ObservedSegment.join Through660Segment Through662Segment))) (ObservedSegment.join (ObservedSegment.join Through664Segment (ObservedSegment.join Through666Segment Through668Segment)) (ObservedSegment.join Through670Segment (ObservedSegment.join Through672Segment Through674Segment)))))

end FiveObservedChunk674
