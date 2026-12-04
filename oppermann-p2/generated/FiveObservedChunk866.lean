import OppermannP2.HalfTerminalFiveObservedAssembly
import Through8
import Through820
import Through822
import Through824
import Through826
import Through828
import Through830
import Through832
import Through834
import Through836
import Through838
import Through840
import Through842
import Through844
import Through846
import Through848
import Through850
import Through852
import Through854
import Through856
import Through858
import Through860
import Through862
import Through864
import Through866

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk866

private noncomputable def Through820Caps : ℕ → Limits
  | 818 => FivePackedReplay.Through820.caps818
  | 819 => FivePackedReplay.Through820.caps819
  | _ => ⟨0, 0⟩

private theorem Through820Agreement (i : ℕ) (lower : 818 ≤ i) (upper : i < 820) :
    FivePackedReplay.Through820.observe i = (Through820Caps i).check := by
  have whereAt : i = 818 ∨ i = 819 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through820Segment : ObservedSegment Through820Caps 818 820 FivePackedReplay.Through820.initial FivePackedReplay.Through820.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through820.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through820.replay Through820Agreement

private noncomputable def Through822Caps : ℕ → Limits
  | 820 => FivePackedReplay.Through822.caps820
  | 821 => FivePackedReplay.Through822.caps821
  | _ => ⟨0, 0⟩

private theorem Through822Agreement (i : ℕ) (lower : 820 ≤ i) (upper : i < 822) :
    FivePackedReplay.Through822.observe i = (Through822Caps i).check := by
  have whereAt : i = 820 ∨ i = 821 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through822Segment : ObservedSegment Through822Caps 820 822 FivePackedReplay.Through822.initial FivePackedReplay.Through822.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through822.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through822.replay Through822Agreement

private noncomputable def Through824Caps : ℕ → Limits
  | 822 => FivePackedReplay.Through824.caps822
  | 823 => FivePackedReplay.Through824.caps823
  | _ => ⟨0, 0⟩

private theorem Through824Agreement (i : ℕ) (lower : 822 ≤ i) (upper : i < 824) :
    FivePackedReplay.Through824.observe i = (Through824Caps i).check := by
  have whereAt : i = 822 ∨ i = 823 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through824Segment : ObservedSegment Through824Caps 822 824 FivePackedReplay.Through824.initial FivePackedReplay.Through824.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through824.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through824.replay Through824Agreement

private noncomputable def Through826Caps : ℕ → Limits
  | 824 => FivePackedReplay.Through826.caps824
  | 825 => FivePackedReplay.Through826.caps825
  | _ => ⟨0, 0⟩

private theorem Through826Agreement (i : ℕ) (lower : 824 ≤ i) (upper : i < 826) :
    FivePackedReplay.Through826.observe i = (Through826Caps i).check := by
  have whereAt : i = 824 ∨ i = 825 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through826Segment : ObservedSegment Through826Caps 824 826 FivePackedReplay.Through826.initial FivePackedReplay.Through826.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through826.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through826.replay Through826Agreement

private noncomputable def Through828Caps : ℕ → Limits
  | 826 => FivePackedReplay.Through828.caps826
  | 827 => FivePackedReplay.Through828.caps827
  | _ => ⟨0, 0⟩

private theorem Through828Agreement (i : ℕ) (lower : 826 ≤ i) (upper : i < 828) :
    FivePackedReplay.Through828.observe i = (Through828Caps i).check := by
  have whereAt : i = 826 ∨ i = 827 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through828Segment : ObservedSegment Through828Caps 826 828 FivePackedReplay.Through828.initial FivePackedReplay.Through828.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through828.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through828.replay Through828Agreement

private noncomputable def Through830Caps : ℕ → Limits
  | 828 => FivePackedReplay.Through830.caps828
  | 829 => FivePackedReplay.Through830.caps829
  | _ => ⟨0, 0⟩

private theorem Through830Agreement (i : ℕ) (lower : 828 ≤ i) (upper : i < 830) :
    FivePackedReplay.Through830.observe i = (Through830Caps i).check := by
  have whereAt : i = 828 ∨ i = 829 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through830Segment : ObservedSegment Through830Caps 828 830 FivePackedReplay.Through830.initial FivePackedReplay.Through830.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through830.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through830.replay Through830Agreement

private noncomputable def Through832Caps : ℕ → Limits
  | 830 => FivePackedReplay.Through832.caps830
  | 831 => FivePackedReplay.Through832.caps831
  | _ => ⟨0, 0⟩

private theorem Through832Agreement (i : ℕ) (lower : 830 ≤ i) (upper : i < 832) :
    FivePackedReplay.Through832.observe i = (Through832Caps i).check := by
  have whereAt : i = 830 ∨ i = 831 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through832Segment : ObservedSegment Through832Caps 830 832 FivePackedReplay.Through832.initial FivePackedReplay.Through832.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through832.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through832.replay Through832Agreement

private noncomputable def Through834Caps : ℕ → Limits
  | 832 => FivePackedReplay.Through834.caps832
  | 833 => FivePackedReplay.Through834.caps833
  | _ => ⟨0, 0⟩

private theorem Through834Agreement (i : ℕ) (lower : 832 ≤ i) (upper : i < 834) :
    FivePackedReplay.Through834.observe i = (Through834Caps i).check := by
  have whereAt : i = 832 ∨ i = 833 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through834Segment : ObservedSegment Through834Caps 832 834 FivePackedReplay.Through834.initial FivePackedReplay.Through834.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through834.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through834.replay Through834Agreement

private noncomputable def Through836Caps : ℕ → Limits
  | 834 => FivePackedReplay.Through836.caps834
  | 835 => FivePackedReplay.Through836.caps835
  | _ => ⟨0, 0⟩

private theorem Through836Agreement (i : ℕ) (lower : 834 ≤ i) (upper : i < 836) :
    FivePackedReplay.Through836.observe i = (Through836Caps i).check := by
  have whereAt : i = 834 ∨ i = 835 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through836Segment : ObservedSegment Through836Caps 834 836 FivePackedReplay.Through836.initial FivePackedReplay.Through836.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through836.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through836.replay Through836Agreement

private noncomputable def Through838Caps : ℕ → Limits
  | 836 => FivePackedReplay.Through838.caps836
  | 837 => FivePackedReplay.Through838.caps837
  | _ => ⟨0, 0⟩

private theorem Through838Agreement (i : ℕ) (lower : 836 ≤ i) (upper : i < 838) :
    FivePackedReplay.Through838.observe i = (Through838Caps i).check := by
  have whereAt : i = 836 ∨ i = 837 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through838Segment : ObservedSegment Through838Caps 836 838 FivePackedReplay.Through838.initial FivePackedReplay.Through838.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through838.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through838.replay Through838Agreement

private noncomputable def Through840Caps : ℕ → Limits
  | 838 => FivePackedReplay.Through840.caps838
  | 839 => FivePackedReplay.Through840.caps839
  | _ => ⟨0, 0⟩

private theorem Through840Agreement (i : ℕ) (lower : 838 ≤ i) (upper : i < 840) :
    FivePackedReplay.Through840.observe i = (Through840Caps i).check := by
  have whereAt : i = 838 ∨ i = 839 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through840Segment : ObservedSegment Through840Caps 838 840 FivePackedReplay.Through840.initial FivePackedReplay.Through840.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through840.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through840.replay Through840Agreement

private noncomputable def Through842Caps : ℕ → Limits
  | 840 => FivePackedReplay.Through842.caps840
  | 841 => FivePackedReplay.Through842.caps841
  | _ => ⟨0, 0⟩

private theorem Through842Agreement (i : ℕ) (lower : 840 ≤ i) (upper : i < 842) :
    FivePackedReplay.Through842.observe i = (Through842Caps i).check := by
  have whereAt : i = 840 ∨ i = 841 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through842Segment : ObservedSegment Through842Caps 840 842 FivePackedReplay.Through842.initial FivePackedReplay.Through842.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through842.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through842.replay Through842Agreement

private noncomputable def Through844Caps : ℕ → Limits
  | 842 => FivePackedReplay.Through844.caps842
  | 843 => FivePackedReplay.Through844.caps843
  | _ => ⟨0, 0⟩

private theorem Through844Agreement (i : ℕ) (lower : 842 ≤ i) (upper : i < 844) :
    FivePackedReplay.Through844.observe i = (Through844Caps i).check := by
  have whereAt : i = 842 ∨ i = 843 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through844Segment : ObservedSegment Through844Caps 842 844 FivePackedReplay.Through844.initial FivePackedReplay.Through844.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through844.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through844.replay Through844Agreement

private noncomputable def Through846Caps : ℕ → Limits
  | 844 => FivePackedReplay.Through846.caps844
  | 845 => FivePackedReplay.Through846.caps845
  | _ => ⟨0, 0⟩

private theorem Through846Agreement (i : ℕ) (lower : 844 ≤ i) (upper : i < 846) :
    FivePackedReplay.Through846.observe i = (Through846Caps i).check := by
  have whereAt : i = 844 ∨ i = 845 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through846Segment : ObservedSegment Through846Caps 844 846 FivePackedReplay.Through846.initial FivePackedReplay.Through846.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through846.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through846.replay Through846Agreement

private noncomputable def Through848Caps : ℕ → Limits
  | 846 => FivePackedReplay.Through848.caps846
  | 847 => FivePackedReplay.Through848.caps847
  | _ => ⟨0, 0⟩

private theorem Through848Agreement (i : ℕ) (lower : 846 ≤ i) (upper : i < 848) :
    FivePackedReplay.Through848.observe i = (Through848Caps i).check := by
  have whereAt : i = 846 ∨ i = 847 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through848Segment : ObservedSegment Through848Caps 846 848 FivePackedReplay.Through848.initial FivePackedReplay.Through848.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through848.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through848.replay Through848Agreement

private noncomputable def Through850Caps : ℕ → Limits
  | 848 => FivePackedReplay.Through850.caps848
  | 849 => FivePackedReplay.Through850.caps849
  | _ => ⟨0, 0⟩

private theorem Through850Agreement (i : ℕ) (lower : 848 ≤ i) (upper : i < 850) :
    FivePackedReplay.Through850.observe i = (Through850Caps i).check := by
  have whereAt : i = 848 ∨ i = 849 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through850Segment : ObservedSegment Through850Caps 848 850 FivePackedReplay.Through850.initial FivePackedReplay.Through850.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through850.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through850.replay Through850Agreement

private noncomputable def Through852Caps : ℕ → Limits
  | 850 => FivePackedReplay.Through852.caps850
  | 851 => FivePackedReplay.Through852.caps851
  | _ => ⟨0, 0⟩

private theorem Through852Agreement (i : ℕ) (lower : 850 ≤ i) (upper : i < 852) :
    FivePackedReplay.Through852.observe i = (Through852Caps i).check := by
  have whereAt : i = 850 ∨ i = 851 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through852Segment : ObservedSegment Through852Caps 850 852 FivePackedReplay.Through852.initial FivePackedReplay.Through852.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through852.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through852.replay Through852Agreement

private noncomputable def Through854Caps : ℕ → Limits
  | 852 => FivePackedReplay.Through854.caps852
  | 853 => FivePackedReplay.Through854.caps853
  | _ => ⟨0, 0⟩

private theorem Through854Agreement (i : ℕ) (lower : 852 ≤ i) (upper : i < 854) :
    FivePackedReplay.Through854.observe i = (Through854Caps i).check := by
  have whereAt : i = 852 ∨ i = 853 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through854Segment : ObservedSegment Through854Caps 852 854 FivePackedReplay.Through854.initial FivePackedReplay.Through854.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through854.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through854.replay Through854Agreement

private noncomputable def Through856Caps : ℕ → Limits
  | 854 => FivePackedReplay.Through856.caps854
  | 855 => FivePackedReplay.Through856.caps855
  | _ => ⟨0, 0⟩

private theorem Through856Agreement (i : ℕ) (lower : 854 ≤ i) (upper : i < 856) :
    FivePackedReplay.Through856.observe i = (Through856Caps i).check := by
  have whereAt : i = 854 ∨ i = 855 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through856Segment : ObservedSegment Through856Caps 854 856 FivePackedReplay.Through856.initial FivePackedReplay.Through856.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through856.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through856.replay Through856Agreement

private noncomputable def Through858Caps : ℕ → Limits
  | 856 => FivePackedReplay.Through858.caps856
  | 857 => FivePackedReplay.Through858.caps857
  | _ => ⟨0, 0⟩

private theorem Through858Agreement (i : ℕ) (lower : 856 ≤ i) (upper : i < 858) :
    FivePackedReplay.Through858.observe i = (Through858Caps i).check := by
  have whereAt : i = 856 ∨ i = 857 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through858Segment : ObservedSegment Through858Caps 856 858 FivePackedReplay.Through858.initial FivePackedReplay.Through858.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through858.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through858.replay Through858Agreement

private noncomputable def Through860Caps : ℕ → Limits
  | 858 => FivePackedReplay.Through860.caps858
  | 859 => FivePackedReplay.Through860.caps859
  | _ => ⟨0, 0⟩

private theorem Through860Agreement (i : ℕ) (lower : 858 ≤ i) (upper : i < 860) :
    FivePackedReplay.Through860.observe i = (Through860Caps i).check := by
  have whereAt : i = 858 ∨ i = 859 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through860Segment : ObservedSegment Through860Caps 858 860 FivePackedReplay.Through860.initial FivePackedReplay.Through860.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through860.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through860.replay Through860Agreement

private noncomputable def Through862Caps : ℕ → Limits
  | 860 => FivePackedReplay.Through862.caps860
  | 861 => FivePackedReplay.Through862.caps861
  | _ => ⟨0, 0⟩

private theorem Through862Agreement (i : ℕ) (lower : 860 ≤ i) (upper : i < 862) :
    FivePackedReplay.Through862.observe i = (Through862Caps i).check := by
  have whereAt : i = 860 ∨ i = 861 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through862Segment : ObservedSegment Through862Caps 860 862 FivePackedReplay.Through862.initial FivePackedReplay.Through862.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through862.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through862.replay Through862Agreement

private noncomputable def Through864Caps : ℕ → Limits
  | 862 => FivePackedReplay.Through864.caps862
  | 863 => FivePackedReplay.Through864.caps863
  | _ => ⟨0, 0⟩

private theorem Through864Agreement (i : ℕ) (lower : 862 ≤ i) (upper : i < 864) :
    FivePackedReplay.Through864.observe i = (Through864Caps i).check := by
  have whereAt : i = 862 ∨ i = 863 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through864Segment : ObservedSegment Through864Caps 862 864 FivePackedReplay.Through864.initial FivePackedReplay.Through864.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through864.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through864.replay Through864Agreement

private noncomputable def Through866Caps : ℕ → Limits
  | 864 => FivePackedReplay.Through866.caps864
  | 865 => FivePackedReplay.Through866.caps865
  | _ => ⟨0, 0⟩

private theorem Through866Agreement (i : ℕ) (lower : 864 ≤ i) (upper : i < 866) :
    FivePackedReplay.Through866.observe i = (Through866Caps i).check := by
  have whereAt : i = 864 ∨ i = 865 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through866Segment : ObservedSegment Through866Caps 864 866 FivePackedReplay.Through866.initial FivePackedReplay.Through866.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through866.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through866.replay Through866Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 842 (splitLimits 830 (splitLimits 824 (splitLimits 820 Through820Caps (splitLimits 822 Through822Caps Through824Caps)) (splitLimits 826 Through826Caps (splitLimits 828 Through828Caps Through830Caps))) (splitLimits 836 (splitLimits 832 Through832Caps (splitLimits 834 Through834Caps Through836Caps)) (splitLimits 838 Through838Caps (splitLimits 840 Through840Caps Through842Caps)))) (splitLimits 854 (splitLimits 848 (splitLimits 844 Through844Caps (splitLimits 846 Through846Caps Through848Caps)) (splitLimits 850 Through850Caps (splitLimits 852 Through852Caps Through854Caps))) (splitLimits 860 (splitLimits 856 Through856Caps (splitLimits 858 Through858Caps Through860Caps)) (splitLimits 862 Through862Caps (splitLimits 864 Through864Caps Through866Caps)))))

theorem segment : ObservedSegment limits 818 866
    FivePackedReplay.Through820.initial FivePackedReplay.Through866.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through820Segment (ObservedSegment.join Through822Segment Through824Segment)) (ObservedSegment.join Through826Segment (ObservedSegment.join Through828Segment Through830Segment))) (ObservedSegment.join (ObservedSegment.join Through832Segment (ObservedSegment.join Through834Segment Through836Segment)) (ObservedSegment.join Through838Segment (ObservedSegment.join Through840Segment Through842Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through844Segment (ObservedSegment.join Through846Segment Through848Segment)) (ObservedSegment.join Through850Segment (ObservedSegment.join Through852Segment Through854Segment))) (ObservedSegment.join (ObservedSegment.join Through856Segment (ObservedSegment.join Through858Segment Through860Segment)) (ObservedSegment.join Through862Segment (ObservedSegment.join Through864Segment Through866Segment)))))

end FiveObservedChunk866
