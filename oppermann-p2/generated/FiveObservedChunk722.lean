import OppermannP2.HalfTerminalFiveObservedAssembly
import Through676
import Through678
import Through680
import Through682
import Through684
import Through686
import Through688
import Through690
import Through692
import Through694
import Through696
import Through698
import Through700
import Through702
import Through704
import Through706
import Through708
import Through710
import Through712
import Through714
import Through716
import Through718
import Through720
import Through722
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk722

private noncomputable def Through676Caps : ℕ → Limits
  | 674 => FivePackedReplay.Through676.caps674
  | 675 => FivePackedReplay.Through676.caps675
  | _ => ⟨0, 0⟩

private theorem Through676Agreement (i : ℕ) (lower : 674 ≤ i) (upper : i < 676) :
    FivePackedReplay.Through676.observe i = (Through676Caps i).check := by
  have whereAt : i = 674 ∨ i = 675 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through676Segment : ObservedSegment Through676Caps 674 676 FivePackedReplay.Through676.initial FivePackedReplay.Through676.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through676.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through676.replay Through676Agreement

private noncomputable def Through678Caps : ℕ → Limits
  | 676 => FivePackedReplay.Through678.caps676
  | 677 => FivePackedReplay.Through678.caps677
  | _ => ⟨0, 0⟩

private theorem Through678Agreement (i : ℕ) (lower : 676 ≤ i) (upper : i < 678) :
    FivePackedReplay.Through678.observe i = (Through678Caps i).check := by
  have whereAt : i = 676 ∨ i = 677 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through678Segment : ObservedSegment Through678Caps 676 678 FivePackedReplay.Through678.initial FivePackedReplay.Through678.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through678.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through678.replay Through678Agreement

private noncomputable def Through680Caps : ℕ → Limits
  | 678 => FivePackedReplay.Through680.caps678
  | 679 => FivePackedReplay.Through680.caps679
  | _ => ⟨0, 0⟩

private theorem Through680Agreement (i : ℕ) (lower : 678 ≤ i) (upper : i < 680) :
    FivePackedReplay.Through680.observe i = (Through680Caps i).check := by
  have whereAt : i = 678 ∨ i = 679 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through680Segment : ObservedSegment Through680Caps 678 680 FivePackedReplay.Through680.initial FivePackedReplay.Through680.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through680.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through680.replay Through680Agreement

private noncomputable def Through682Caps : ℕ → Limits
  | 680 => FivePackedReplay.Through682.caps680
  | 681 => FivePackedReplay.Through682.caps681
  | _ => ⟨0, 0⟩

private theorem Through682Agreement (i : ℕ) (lower : 680 ≤ i) (upper : i < 682) :
    FivePackedReplay.Through682.observe i = (Through682Caps i).check := by
  have whereAt : i = 680 ∨ i = 681 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through682Segment : ObservedSegment Through682Caps 680 682 FivePackedReplay.Through682.initial FivePackedReplay.Through682.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through682.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through682.replay Through682Agreement

private noncomputable def Through684Caps : ℕ → Limits
  | 682 => FivePackedReplay.Through684.caps682
  | 683 => FivePackedReplay.Through684.caps683
  | _ => ⟨0, 0⟩

private theorem Through684Agreement (i : ℕ) (lower : 682 ≤ i) (upper : i < 684) :
    FivePackedReplay.Through684.observe i = (Through684Caps i).check := by
  have whereAt : i = 682 ∨ i = 683 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through684Segment : ObservedSegment Through684Caps 682 684 FivePackedReplay.Through684.initial FivePackedReplay.Through684.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through684.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through684.replay Through684Agreement

private noncomputable def Through686Caps : ℕ → Limits
  | 684 => FivePackedReplay.Through686.caps684
  | 685 => FivePackedReplay.Through686.caps685
  | _ => ⟨0, 0⟩

private theorem Through686Agreement (i : ℕ) (lower : 684 ≤ i) (upper : i < 686) :
    FivePackedReplay.Through686.observe i = (Through686Caps i).check := by
  have whereAt : i = 684 ∨ i = 685 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through686Segment : ObservedSegment Through686Caps 684 686 FivePackedReplay.Through686.initial FivePackedReplay.Through686.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through686.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through686.replay Through686Agreement

private noncomputable def Through688Caps : ℕ → Limits
  | 686 => FivePackedReplay.Through688.caps686
  | 687 => FivePackedReplay.Through688.caps687
  | _ => ⟨0, 0⟩

private theorem Through688Agreement (i : ℕ) (lower : 686 ≤ i) (upper : i < 688) :
    FivePackedReplay.Through688.observe i = (Through688Caps i).check := by
  have whereAt : i = 686 ∨ i = 687 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through688Segment : ObservedSegment Through688Caps 686 688 FivePackedReplay.Through688.initial FivePackedReplay.Through688.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through688.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through688.replay Through688Agreement

private noncomputable def Through690Caps : ℕ → Limits
  | 688 => FivePackedReplay.Through690.caps688
  | 689 => FivePackedReplay.Through690.caps689
  | _ => ⟨0, 0⟩

private theorem Through690Agreement (i : ℕ) (lower : 688 ≤ i) (upper : i < 690) :
    FivePackedReplay.Through690.observe i = (Through690Caps i).check := by
  have whereAt : i = 688 ∨ i = 689 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through690Segment : ObservedSegment Through690Caps 688 690 FivePackedReplay.Through690.initial FivePackedReplay.Through690.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through690.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through690.replay Through690Agreement

private noncomputable def Through692Caps : ℕ → Limits
  | 690 => FivePackedReplay.Through692.caps690
  | 691 => FivePackedReplay.Through692.caps691
  | _ => ⟨0, 0⟩

private theorem Through692Agreement (i : ℕ) (lower : 690 ≤ i) (upper : i < 692) :
    FivePackedReplay.Through692.observe i = (Through692Caps i).check := by
  have whereAt : i = 690 ∨ i = 691 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through692Segment : ObservedSegment Through692Caps 690 692 FivePackedReplay.Through692.initial FivePackedReplay.Through692.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through692.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through692.replay Through692Agreement

private noncomputable def Through694Caps : ℕ → Limits
  | 692 => FivePackedReplay.Through694.caps692
  | 693 => FivePackedReplay.Through694.caps693
  | _ => ⟨0, 0⟩

private theorem Through694Agreement (i : ℕ) (lower : 692 ≤ i) (upper : i < 694) :
    FivePackedReplay.Through694.observe i = (Through694Caps i).check := by
  have whereAt : i = 692 ∨ i = 693 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through694Segment : ObservedSegment Through694Caps 692 694 FivePackedReplay.Through694.initial FivePackedReplay.Through694.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through694.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through694.replay Through694Agreement

private noncomputable def Through696Caps : ℕ → Limits
  | 694 => FivePackedReplay.Through696.caps694
  | 695 => FivePackedReplay.Through696.caps695
  | _ => ⟨0, 0⟩

private theorem Through696Agreement (i : ℕ) (lower : 694 ≤ i) (upper : i < 696) :
    FivePackedReplay.Through696.observe i = (Through696Caps i).check := by
  have whereAt : i = 694 ∨ i = 695 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through696Segment : ObservedSegment Through696Caps 694 696 FivePackedReplay.Through696.initial FivePackedReplay.Through696.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through696.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through696.replay Through696Agreement

private noncomputable def Through698Caps : ℕ → Limits
  | 696 => FivePackedReplay.Through698.caps696
  | 697 => FivePackedReplay.Through698.caps697
  | _ => ⟨0, 0⟩

private theorem Through698Agreement (i : ℕ) (lower : 696 ≤ i) (upper : i < 698) :
    FivePackedReplay.Through698.observe i = (Through698Caps i).check := by
  have whereAt : i = 696 ∨ i = 697 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through698Segment : ObservedSegment Through698Caps 696 698 FivePackedReplay.Through698.initial FivePackedReplay.Through698.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through698.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through698.replay Through698Agreement

private noncomputable def Through700Caps : ℕ → Limits
  | 698 => FivePackedReplay.Through700.caps698
  | 699 => FivePackedReplay.Through700.caps699
  | _ => ⟨0, 0⟩

private theorem Through700Agreement (i : ℕ) (lower : 698 ≤ i) (upper : i < 700) :
    FivePackedReplay.Through700.observe i = (Through700Caps i).check := by
  have whereAt : i = 698 ∨ i = 699 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through700Segment : ObservedSegment Through700Caps 698 700 FivePackedReplay.Through700.initial FivePackedReplay.Through700.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through700.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through700.replay Through700Agreement

private noncomputable def Through702Caps : ℕ → Limits
  | 700 => FivePackedReplay.Through702.caps700
  | 701 => FivePackedReplay.Through702.caps701
  | _ => ⟨0, 0⟩

private theorem Through702Agreement (i : ℕ) (lower : 700 ≤ i) (upper : i < 702) :
    FivePackedReplay.Through702.observe i = (Through702Caps i).check := by
  have whereAt : i = 700 ∨ i = 701 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through702Segment : ObservedSegment Through702Caps 700 702 FivePackedReplay.Through702.initial FivePackedReplay.Through702.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through702.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through702.replay Through702Agreement

private noncomputable def Through704Caps : ℕ → Limits
  | 702 => FivePackedReplay.Through704.caps702
  | 703 => FivePackedReplay.Through704.caps703
  | _ => ⟨0, 0⟩

private theorem Through704Agreement (i : ℕ) (lower : 702 ≤ i) (upper : i < 704) :
    FivePackedReplay.Through704.observe i = (Through704Caps i).check := by
  have whereAt : i = 702 ∨ i = 703 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through704Segment : ObservedSegment Through704Caps 702 704 FivePackedReplay.Through704.initial FivePackedReplay.Through704.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through704.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through704.replay Through704Agreement

private noncomputable def Through706Caps : ℕ → Limits
  | 704 => FivePackedReplay.Through706.caps704
  | 705 => FivePackedReplay.Through706.caps705
  | _ => ⟨0, 0⟩

private theorem Through706Agreement (i : ℕ) (lower : 704 ≤ i) (upper : i < 706) :
    FivePackedReplay.Through706.observe i = (Through706Caps i).check := by
  have whereAt : i = 704 ∨ i = 705 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through706Segment : ObservedSegment Through706Caps 704 706 FivePackedReplay.Through706.initial FivePackedReplay.Through706.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through706.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through706.replay Through706Agreement

private noncomputable def Through708Caps : ℕ → Limits
  | 706 => FivePackedReplay.Through708.caps706
  | 707 => FivePackedReplay.Through708.caps707
  | _ => ⟨0, 0⟩

private theorem Through708Agreement (i : ℕ) (lower : 706 ≤ i) (upper : i < 708) :
    FivePackedReplay.Through708.observe i = (Through708Caps i).check := by
  have whereAt : i = 706 ∨ i = 707 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through708Segment : ObservedSegment Through708Caps 706 708 FivePackedReplay.Through708.initial FivePackedReplay.Through708.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through708.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through708.replay Through708Agreement

private noncomputable def Through710Caps : ℕ → Limits
  | 708 => FivePackedReplay.Through710.caps708
  | 709 => FivePackedReplay.Through710.caps709
  | _ => ⟨0, 0⟩

private theorem Through710Agreement (i : ℕ) (lower : 708 ≤ i) (upper : i < 710) :
    FivePackedReplay.Through710.observe i = (Through710Caps i).check := by
  have whereAt : i = 708 ∨ i = 709 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through710Segment : ObservedSegment Through710Caps 708 710 FivePackedReplay.Through710.initial FivePackedReplay.Through710.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through710.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through710.replay Through710Agreement

private noncomputable def Through712Caps : ℕ → Limits
  | 710 => FivePackedReplay.Through712.caps710
  | 711 => FivePackedReplay.Through712.caps711
  | _ => ⟨0, 0⟩

private theorem Through712Agreement (i : ℕ) (lower : 710 ≤ i) (upper : i < 712) :
    FivePackedReplay.Through712.observe i = (Through712Caps i).check := by
  have whereAt : i = 710 ∨ i = 711 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through712Segment : ObservedSegment Through712Caps 710 712 FivePackedReplay.Through712.initial FivePackedReplay.Through712.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through712.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through712.replay Through712Agreement

private noncomputable def Through714Caps : ℕ → Limits
  | 712 => FivePackedReplay.Through714.caps712
  | 713 => FivePackedReplay.Through714.caps713
  | _ => ⟨0, 0⟩

private theorem Through714Agreement (i : ℕ) (lower : 712 ≤ i) (upper : i < 714) :
    FivePackedReplay.Through714.observe i = (Through714Caps i).check := by
  have whereAt : i = 712 ∨ i = 713 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through714Segment : ObservedSegment Through714Caps 712 714 FivePackedReplay.Through714.initial FivePackedReplay.Through714.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through714.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through714.replay Through714Agreement

private noncomputable def Through716Caps : ℕ → Limits
  | 714 => FivePackedReplay.Through716.caps714
  | 715 => FivePackedReplay.Through716.caps715
  | _ => ⟨0, 0⟩

private theorem Through716Agreement (i : ℕ) (lower : 714 ≤ i) (upper : i < 716) :
    FivePackedReplay.Through716.observe i = (Through716Caps i).check := by
  have whereAt : i = 714 ∨ i = 715 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through716Segment : ObservedSegment Through716Caps 714 716 FivePackedReplay.Through716.initial FivePackedReplay.Through716.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through716.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through716.replay Through716Agreement

private noncomputable def Through718Caps : ℕ → Limits
  | 716 => FivePackedReplay.Through718.caps716
  | 717 => FivePackedReplay.Through718.caps717
  | _ => ⟨0, 0⟩

private theorem Through718Agreement (i : ℕ) (lower : 716 ≤ i) (upper : i < 718) :
    FivePackedReplay.Through718.observe i = (Through718Caps i).check := by
  have whereAt : i = 716 ∨ i = 717 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through718Segment : ObservedSegment Through718Caps 716 718 FivePackedReplay.Through718.initial FivePackedReplay.Through718.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through718.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through718.replay Through718Agreement

private noncomputable def Through720Caps : ℕ → Limits
  | 718 => FivePackedReplay.Through720.caps718
  | 719 => FivePackedReplay.Through720.caps719
  | _ => ⟨0, 0⟩

private theorem Through720Agreement (i : ℕ) (lower : 718 ≤ i) (upper : i < 720) :
    FivePackedReplay.Through720.observe i = (Through720Caps i).check := by
  have whereAt : i = 718 ∨ i = 719 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through720Segment : ObservedSegment Through720Caps 718 720 FivePackedReplay.Through720.initial FivePackedReplay.Through720.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through720.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through720.replay Through720Agreement

private noncomputable def Through722Caps : ℕ → Limits
  | 720 => FivePackedReplay.Through722.caps720
  | 721 => FivePackedReplay.Through722.caps721
  | _ => ⟨0, 0⟩

private theorem Through722Agreement (i : ℕ) (lower : 720 ≤ i) (upper : i < 722) :
    FivePackedReplay.Through722.observe i = (Through722Caps i).check := by
  have whereAt : i = 720 ∨ i = 721 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through722Segment : ObservedSegment Through722Caps 720 722 FivePackedReplay.Through722.initial FivePackedReplay.Through722.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through722.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through722.replay Through722Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 698 (splitLimits 686 (splitLimits 680 (splitLimits 676 Through676Caps (splitLimits 678 Through678Caps Through680Caps)) (splitLimits 682 Through682Caps (splitLimits 684 Through684Caps Through686Caps))) (splitLimits 692 (splitLimits 688 Through688Caps (splitLimits 690 Through690Caps Through692Caps)) (splitLimits 694 Through694Caps (splitLimits 696 Through696Caps Through698Caps)))) (splitLimits 710 (splitLimits 704 (splitLimits 700 Through700Caps (splitLimits 702 Through702Caps Through704Caps)) (splitLimits 706 Through706Caps (splitLimits 708 Through708Caps Through710Caps))) (splitLimits 716 (splitLimits 712 Through712Caps (splitLimits 714 Through714Caps Through716Caps)) (splitLimits 718 Through718Caps (splitLimits 720 Through720Caps Through722Caps)))))

theorem segment : ObservedSegment limits 674 722
    FivePackedReplay.Through676.initial FivePackedReplay.Through722.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through676Segment (ObservedSegment.join Through678Segment Through680Segment)) (ObservedSegment.join Through682Segment (ObservedSegment.join Through684Segment Through686Segment))) (ObservedSegment.join (ObservedSegment.join Through688Segment (ObservedSegment.join Through690Segment Through692Segment)) (ObservedSegment.join Through694Segment (ObservedSegment.join Through696Segment Through698Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through700Segment (ObservedSegment.join Through702Segment Through704Segment)) (ObservedSegment.join Through706Segment (ObservedSegment.join Through708Segment Through710Segment))) (ObservedSegment.join (ObservedSegment.join Through712Segment (ObservedSegment.join Through714Segment Through716Segment)) (ObservedSegment.join Through718Segment (ObservedSegment.join Through720Segment Through722Segment)))))

end FiveObservedChunk722
