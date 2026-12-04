import OppermannP2.HalfTerminalFiveObservedAssembly
import Through772
import Through774
import Through776
import Through778
import Through780
import Through782
import Through784
import Through786
import Through788
import Through790
import Through792
import Through794
import Through796
import Through798
import Through8
import Through800
import Through802
import Through804
import Through806
import Through808
import Through810
import Through812
import Through814
import Through816
import Through818

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk818

private noncomputable def Through772Caps : ℕ → Limits
  | 770 => FivePackedReplay.Through772.caps770
  | 771 => FivePackedReplay.Through772.caps771
  | _ => ⟨0, 0⟩

private theorem Through772Agreement (i : ℕ) (lower : 770 ≤ i) (upper : i < 772) :
    FivePackedReplay.Through772.observe i = (Through772Caps i).check := by
  have whereAt : i = 770 ∨ i = 771 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through772Segment : ObservedSegment Through772Caps 770 772 FivePackedReplay.Through772.initial FivePackedReplay.Through772.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through772.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through772.replay Through772Agreement

private noncomputable def Through774Caps : ℕ → Limits
  | 772 => FivePackedReplay.Through774.caps772
  | 773 => FivePackedReplay.Through774.caps773
  | _ => ⟨0, 0⟩

private theorem Through774Agreement (i : ℕ) (lower : 772 ≤ i) (upper : i < 774) :
    FivePackedReplay.Through774.observe i = (Through774Caps i).check := by
  have whereAt : i = 772 ∨ i = 773 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through774Segment : ObservedSegment Through774Caps 772 774 FivePackedReplay.Through774.initial FivePackedReplay.Through774.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through774.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through774.replay Through774Agreement

private noncomputable def Through776Caps : ℕ → Limits
  | 774 => FivePackedReplay.Through776.caps774
  | 775 => FivePackedReplay.Through776.caps775
  | _ => ⟨0, 0⟩

private theorem Through776Agreement (i : ℕ) (lower : 774 ≤ i) (upper : i < 776) :
    FivePackedReplay.Through776.observe i = (Through776Caps i).check := by
  have whereAt : i = 774 ∨ i = 775 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through776Segment : ObservedSegment Through776Caps 774 776 FivePackedReplay.Through776.initial FivePackedReplay.Through776.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through776.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through776.replay Through776Agreement

private noncomputable def Through778Caps : ℕ → Limits
  | 776 => FivePackedReplay.Through778.caps776
  | 777 => FivePackedReplay.Through778.caps777
  | _ => ⟨0, 0⟩

private theorem Through778Agreement (i : ℕ) (lower : 776 ≤ i) (upper : i < 778) :
    FivePackedReplay.Through778.observe i = (Through778Caps i).check := by
  have whereAt : i = 776 ∨ i = 777 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through778Segment : ObservedSegment Through778Caps 776 778 FivePackedReplay.Through778.initial FivePackedReplay.Through778.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through778.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through778.replay Through778Agreement

private noncomputable def Through780Caps : ℕ → Limits
  | 778 => FivePackedReplay.Through780.caps778
  | 779 => FivePackedReplay.Through780.caps779
  | _ => ⟨0, 0⟩

private theorem Through780Agreement (i : ℕ) (lower : 778 ≤ i) (upper : i < 780) :
    FivePackedReplay.Through780.observe i = (Through780Caps i).check := by
  have whereAt : i = 778 ∨ i = 779 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through780Segment : ObservedSegment Through780Caps 778 780 FivePackedReplay.Through780.initial FivePackedReplay.Through780.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through780.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through780.replay Through780Agreement

private noncomputable def Through782Caps : ℕ → Limits
  | 780 => FivePackedReplay.Through782.caps780
  | 781 => FivePackedReplay.Through782.caps781
  | _ => ⟨0, 0⟩

private theorem Through782Agreement (i : ℕ) (lower : 780 ≤ i) (upper : i < 782) :
    FivePackedReplay.Through782.observe i = (Through782Caps i).check := by
  have whereAt : i = 780 ∨ i = 781 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through782Segment : ObservedSegment Through782Caps 780 782 FivePackedReplay.Through782.initial FivePackedReplay.Through782.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through782.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through782.replay Through782Agreement

private noncomputable def Through784Caps : ℕ → Limits
  | 782 => FivePackedReplay.Through784.caps782
  | 783 => FivePackedReplay.Through784.caps783
  | _ => ⟨0, 0⟩

private theorem Through784Agreement (i : ℕ) (lower : 782 ≤ i) (upper : i < 784) :
    FivePackedReplay.Through784.observe i = (Through784Caps i).check := by
  have whereAt : i = 782 ∨ i = 783 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through784Segment : ObservedSegment Through784Caps 782 784 FivePackedReplay.Through784.initial FivePackedReplay.Through784.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through784.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through784.replay Through784Agreement

private noncomputable def Through786Caps : ℕ → Limits
  | 784 => FivePackedReplay.Through786.caps784
  | 785 => FivePackedReplay.Through786.caps785
  | _ => ⟨0, 0⟩

private theorem Through786Agreement (i : ℕ) (lower : 784 ≤ i) (upper : i < 786) :
    FivePackedReplay.Through786.observe i = (Through786Caps i).check := by
  have whereAt : i = 784 ∨ i = 785 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through786Segment : ObservedSegment Through786Caps 784 786 FivePackedReplay.Through786.initial FivePackedReplay.Through786.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through786.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through786.replay Through786Agreement

private noncomputable def Through788Caps : ℕ → Limits
  | 786 => FivePackedReplay.Through788.caps786
  | 787 => FivePackedReplay.Through788.caps787
  | _ => ⟨0, 0⟩

private theorem Through788Agreement (i : ℕ) (lower : 786 ≤ i) (upper : i < 788) :
    FivePackedReplay.Through788.observe i = (Through788Caps i).check := by
  have whereAt : i = 786 ∨ i = 787 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through788Segment : ObservedSegment Through788Caps 786 788 FivePackedReplay.Through788.initial FivePackedReplay.Through788.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through788.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through788.replay Through788Agreement

private noncomputable def Through790Caps : ℕ → Limits
  | 788 => FivePackedReplay.Through790.caps788
  | 789 => FivePackedReplay.Through790.caps789
  | _ => ⟨0, 0⟩

private theorem Through790Agreement (i : ℕ) (lower : 788 ≤ i) (upper : i < 790) :
    FivePackedReplay.Through790.observe i = (Through790Caps i).check := by
  have whereAt : i = 788 ∨ i = 789 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through790Segment : ObservedSegment Through790Caps 788 790 FivePackedReplay.Through790.initial FivePackedReplay.Through790.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through790.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through790.replay Through790Agreement

private noncomputable def Through792Caps : ℕ → Limits
  | 790 => FivePackedReplay.Through792.caps790
  | 791 => FivePackedReplay.Through792.caps791
  | _ => ⟨0, 0⟩

private theorem Through792Agreement (i : ℕ) (lower : 790 ≤ i) (upper : i < 792) :
    FivePackedReplay.Through792.observe i = (Through792Caps i).check := by
  have whereAt : i = 790 ∨ i = 791 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through792Segment : ObservedSegment Through792Caps 790 792 FivePackedReplay.Through792.initial FivePackedReplay.Through792.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through792.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through792.replay Through792Agreement

private noncomputable def Through794Caps : ℕ → Limits
  | 792 => FivePackedReplay.Through794.caps792
  | 793 => FivePackedReplay.Through794.caps793
  | _ => ⟨0, 0⟩

private theorem Through794Agreement (i : ℕ) (lower : 792 ≤ i) (upper : i < 794) :
    FivePackedReplay.Through794.observe i = (Through794Caps i).check := by
  have whereAt : i = 792 ∨ i = 793 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through794Segment : ObservedSegment Through794Caps 792 794 FivePackedReplay.Through794.initial FivePackedReplay.Through794.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through794.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through794.replay Through794Agreement

private noncomputable def Through796Caps : ℕ → Limits
  | 794 => FivePackedReplay.Through796.caps794
  | 795 => FivePackedReplay.Through796.caps795
  | _ => ⟨0, 0⟩

private theorem Through796Agreement (i : ℕ) (lower : 794 ≤ i) (upper : i < 796) :
    FivePackedReplay.Through796.observe i = (Through796Caps i).check := by
  have whereAt : i = 794 ∨ i = 795 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through796Segment : ObservedSegment Through796Caps 794 796 FivePackedReplay.Through796.initial FivePackedReplay.Through796.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through796.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through796.replay Through796Agreement

private noncomputable def Through798Caps : ℕ → Limits
  | 796 => FivePackedReplay.Through798.caps796
  | 797 => FivePackedReplay.Through798.caps797
  | _ => ⟨0, 0⟩

private theorem Through798Agreement (i : ℕ) (lower : 796 ≤ i) (upper : i < 798) :
    FivePackedReplay.Through798.observe i = (Through798Caps i).check := by
  have whereAt : i = 796 ∨ i = 797 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through798Segment : ObservedSegment Through798Caps 796 798 FivePackedReplay.Through798.initial FivePackedReplay.Through798.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through798.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through798.replay Through798Agreement

private noncomputable def Through800Caps : ℕ → Limits
  | 798 => FivePackedReplay.Through800.caps798
  | 799 => FivePackedReplay.Through800.caps799
  | _ => ⟨0, 0⟩

private theorem Through800Agreement (i : ℕ) (lower : 798 ≤ i) (upper : i < 800) :
    FivePackedReplay.Through800.observe i = (Through800Caps i).check := by
  have whereAt : i = 798 ∨ i = 799 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through800Segment : ObservedSegment Through800Caps 798 800 FivePackedReplay.Through800.initial FivePackedReplay.Through800.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through800.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through800.replay Through800Agreement

private noncomputable def Through802Caps : ℕ → Limits
  | 800 => FivePackedReplay.Through802.caps800
  | 801 => FivePackedReplay.Through802.caps801
  | _ => ⟨0, 0⟩

private theorem Through802Agreement (i : ℕ) (lower : 800 ≤ i) (upper : i < 802) :
    FivePackedReplay.Through802.observe i = (Through802Caps i).check := by
  have whereAt : i = 800 ∨ i = 801 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through802Segment : ObservedSegment Through802Caps 800 802 FivePackedReplay.Through802.initial FivePackedReplay.Through802.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through802.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through802.replay Through802Agreement

private noncomputable def Through804Caps : ℕ → Limits
  | 802 => FivePackedReplay.Through804.caps802
  | 803 => FivePackedReplay.Through804.caps803
  | _ => ⟨0, 0⟩

private theorem Through804Agreement (i : ℕ) (lower : 802 ≤ i) (upper : i < 804) :
    FivePackedReplay.Through804.observe i = (Through804Caps i).check := by
  have whereAt : i = 802 ∨ i = 803 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through804Segment : ObservedSegment Through804Caps 802 804 FivePackedReplay.Through804.initial FivePackedReplay.Through804.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through804.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through804.replay Through804Agreement

private noncomputable def Through806Caps : ℕ → Limits
  | 804 => FivePackedReplay.Through806.caps804
  | 805 => FivePackedReplay.Through806.caps805
  | _ => ⟨0, 0⟩

private theorem Through806Agreement (i : ℕ) (lower : 804 ≤ i) (upper : i < 806) :
    FivePackedReplay.Through806.observe i = (Through806Caps i).check := by
  have whereAt : i = 804 ∨ i = 805 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through806Segment : ObservedSegment Through806Caps 804 806 FivePackedReplay.Through806.initial FivePackedReplay.Through806.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through806.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through806.replay Through806Agreement

private noncomputable def Through808Caps : ℕ → Limits
  | 806 => FivePackedReplay.Through808.caps806
  | 807 => FivePackedReplay.Through808.caps807
  | _ => ⟨0, 0⟩

private theorem Through808Agreement (i : ℕ) (lower : 806 ≤ i) (upper : i < 808) :
    FivePackedReplay.Through808.observe i = (Through808Caps i).check := by
  have whereAt : i = 806 ∨ i = 807 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through808Segment : ObservedSegment Through808Caps 806 808 FivePackedReplay.Through808.initial FivePackedReplay.Through808.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through808.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through808.replay Through808Agreement

private noncomputable def Through810Caps : ℕ → Limits
  | 808 => FivePackedReplay.Through810.caps808
  | 809 => FivePackedReplay.Through810.caps809
  | _ => ⟨0, 0⟩

private theorem Through810Agreement (i : ℕ) (lower : 808 ≤ i) (upper : i < 810) :
    FivePackedReplay.Through810.observe i = (Through810Caps i).check := by
  have whereAt : i = 808 ∨ i = 809 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through810Segment : ObservedSegment Through810Caps 808 810 FivePackedReplay.Through810.initial FivePackedReplay.Through810.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through810.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through810.replay Through810Agreement

private noncomputable def Through812Caps : ℕ → Limits
  | 810 => FivePackedReplay.Through812.caps810
  | 811 => FivePackedReplay.Through812.caps811
  | _ => ⟨0, 0⟩

private theorem Through812Agreement (i : ℕ) (lower : 810 ≤ i) (upper : i < 812) :
    FivePackedReplay.Through812.observe i = (Through812Caps i).check := by
  have whereAt : i = 810 ∨ i = 811 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through812Segment : ObservedSegment Through812Caps 810 812 FivePackedReplay.Through812.initial FivePackedReplay.Through812.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through812.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through812.replay Through812Agreement

private noncomputable def Through814Caps : ℕ → Limits
  | 812 => FivePackedReplay.Through814.caps812
  | 813 => FivePackedReplay.Through814.caps813
  | _ => ⟨0, 0⟩

private theorem Through814Agreement (i : ℕ) (lower : 812 ≤ i) (upper : i < 814) :
    FivePackedReplay.Through814.observe i = (Through814Caps i).check := by
  have whereAt : i = 812 ∨ i = 813 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through814Segment : ObservedSegment Through814Caps 812 814 FivePackedReplay.Through814.initial FivePackedReplay.Through814.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through814.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through814.replay Through814Agreement

private noncomputable def Through816Caps : ℕ → Limits
  | 814 => FivePackedReplay.Through816.caps814
  | 815 => FivePackedReplay.Through816.caps815
  | _ => ⟨0, 0⟩

private theorem Through816Agreement (i : ℕ) (lower : 814 ≤ i) (upper : i < 816) :
    FivePackedReplay.Through816.observe i = (Through816Caps i).check := by
  have whereAt : i = 814 ∨ i = 815 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through816Segment : ObservedSegment Through816Caps 814 816 FivePackedReplay.Through816.initial FivePackedReplay.Through816.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through816.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through816.replay Through816Agreement

private noncomputable def Through818Caps : ℕ → Limits
  | 816 => FivePackedReplay.Through818.caps816
  | 817 => FivePackedReplay.Through818.caps817
  | _ => ⟨0, 0⟩

private theorem Through818Agreement (i : ℕ) (lower : 816 ≤ i) (upper : i < 818) :
    FivePackedReplay.Through818.observe i = (Through818Caps i).check := by
  have whereAt : i = 816 ∨ i = 817 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through818Segment : ObservedSegment Through818Caps 816 818 FivePackedReplay.Through818.initial FivePackedReplay.Through818.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through818.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through818.replay Through818Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 794 (splitLimits 782 (splitLimits 776 (splitLimits 772 Through772Caps (splitLimits 774 Through774Caps Through776Caps)) (splitLimits 778 Through778Caps (splitLimits 780 Through780Caps Through782Caps))) (splitLimits 788 (splitLimits 784 Through784Caps (splitLimits 786 Through786Caps Through788Caps)) (splitLimits 790 Through790Caps (splitLimits 792 Through792Caps Through794Caps)))) (splitLimits 806 (splitLimits 800 (splitLimits 796 Through796Caps (splitLimits 798 Through798Caps Through800Caps)) (splitLimits 802 Through802Caps (splitLimits 804 Through804Caps Through806Caps))) (splitLimits 812 (splitLimits 808 Through808Caps (splitLimits 810 Through810Caps Through812Caps)) (splitLimits 814 Through814Caps (splitLimits 816 Through816Caps Through818Caps)))))

theorem segment : ObservedSegment limits 770 818
    FivePackedReplay.Through772.initial FivePackedReplay.Through818.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through772Segment (ObservedSegment.join Through774Segment Through776Segment)) (ObservedSegment.join Through778Segment (ObservedSegment.join Through780Segment Through782Segment))) (ObservedSegment.join (ObservedSegment.join Through784Segment (ObservedSegment.join Through786Segment Through788Segment)) (ObservedSegment.join Through790Segment (ObservedSegment.join Through792Segment Through794Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through796Segment (ObservedSegment.join Through798Segment Through800Segment)) (ObservedSegment.join Through802Segment (ObservedSegment.join Through804Segment Through806Segment))) (ObservedSegment.join (ObservedSegment.join Through808Segment (ObservedSegment.join Through810Segment Through812Segment)) (ObservedSegment.join Through814Segment (ObservedSegment.join Through816Segment Through818Segment)))))

end FiveObservedChunk818
