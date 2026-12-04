import OppermannP2.HalfTerminalFiveObservedAssembly
import Through724
import Through726
import Through728
import Through730
import Through732
import Through734
import Through736
import Through738
import Through740
import Through742
import Through744
import Through746
import Through748
import Through750
import Through752
import Through754
import Through756
import Through758
import Through760
import Through762
import Through764
import Through766
import Through768
import Through770
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk770

private noncomputable def Through724Caps : ℕ → Limits
  | 722 => FivePackedReplay.Through724.caps722
  | 723 => FivePackedReplay.Through724.caps723
  | _ => ⟨0, 0⟩

private theorem Through724Agreement (i : ℕ) (lower : 722 ≤ i) (upper : i < 724) :
    FivePackedReplay.Through724.observe i = (Through724Caps i).check := by
  have whereAt : i = 722 ∨ i = 723 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through724Segment : ObservedSegment Through724Caps 722 724 FivePackedReplay.Through724.initial FivePackedReplay.Through724.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through724.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through724.replay Through724Agreement

private noncomputable def Through726Caps : ℕ → Limits
  | 724 => FivePackedReplay.Through726.caps724
  | 725 => FivePackedReplay.Through726.caps725
  | _ => ⟨0, 0⟩

private theorem Through726Agreement (i : ℕ) (lower : 724 ≤ i) (upper : i < 726) :
    FivePackedReplay.Through726.observe i = (Through726Caps i).check := by
  have whereAt : i = 724 ∨ i = 725 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through726Segment : ObservedSegment Through726Caps 724 726 FivePackedReplay.Through726.initial FivePackedReplay.Through726.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through726.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through726.replay Through726Agreement

private noncomputable def Through728Caps : ℕ → Limits
  | 726 => FivePackedReplay.Through728.caps726
  | 727 => FivePackedReplay.Through728.caps727
  | _ => ⟨0, 0⟩

private theorem Through728Agreement (i : ℕ) (lower : 726 ≤ i) (upper : i < 728) :
    FivePackedReplay.Through728.observe i = (Through728Caps i).check := by
  have whereAt : i = 726 ∨ i = 727 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through728Segment : ObservedSegment Through728Caps 726 728 FivePackedReplay.Through728.initial FivePackedReplay.Through728.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through728.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through728.replay Through728Agreement

private noncomputable def Through730Caps : ℕ → Limits
  | 728 => FivePackedReplay.Through730.caps728
  | 729 => FivePackedReplay.Through730.caps729
  | _ => ⟨0, 0⟩

private theorem Through730Agreement (i : ℕ) (lower : 728 ≤ i) (upper : i < 730) :
    FivePackedReplay.Through730.observe i = (Through730Caps i).check := by
  have whereAt : i = 728 ∨ i = 729 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through730Segment : ObservedSegment Through730Caps 728 730 FivePackedReplay.Through730.initial FivePackedReplay.Through730.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through730.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through730.replay Through730Agreement

private noncomputable def Through732Caps : ℕ → Limits
  | 730 => FivePackedReplay.Through732.caps730
  | 731 => FivePackedReplay.Through732.caps731
  | _ => ⟨0, 0⟩

private theorem Through732Agreement (i : ℕ) (lower : 730 ≤ i) (upper : i < 732) :
    FivePackedReplay.Through732.observe i = (Through732Caps i).check := by
  have whereAt : i = 730 ∨ i = 731 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through732Segment : ObservedSegment Through732Caps 730 732 FivePackedReplay.Through732.initial FivePackedReplay.Through732.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through732.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through732.replay Through732Agreement

private noncomputable def Through734Caps : ℕ → Limits
  | 732 => FivePackedReplay.Through734.caps732
  | 733 => FivePackedReplay.Through734.caps733
  | _ => ⟨0, 0⟩

private theorem Through734Agreement (i : ℕ) (lower : 732 ≤ i) (upper : i < 734) :
    FivePackedReplay.Through734.observe i = (Through734Caps i).check := by
  have whereAt : i = 732 ∨ i = 733 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through734Segment : ObservedSegment Through734Caps 732 734 FivePackedReplay.Through734.initial FivePackedReplay.Through734.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through734.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through734.replay Through734Agreement

private noncomputable def Through736Caps : ℕ → Limits
  | 734 => FivePackedReplay.Through736.caps734
  | 735 => FivePackedReplay.Through736.caps735
  | _ => ⟨0, 0⟩

private theorem Through736Agreement (i : ℕ) (lower : 734 ≤ i) (upper : i < 736) :
    FivePackedReplay.Through736.observe i = (Through736Caps i).check := by
  have whereAt : i = 734 ∨ i = 735 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through736Segment : ObservedSegment Through736Caps 734 736 FivePackedReplay.Through736.initial FivePackedReplay.Through736.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through736.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through736.replay Through736Agreement

private noncomputable def Through738Caps : ℕ → Limits
  | 736 => FivePackedReplay.Through738.caps736
  | 737 => FivePackedReplay.Through738.caps737
  | _ => ⟨0, 0⟩

private theorem Through738Agreement (i : ℕ) (lower : 736 ≤ i) (upper : i < 738) :
    FivePackedReplay.Through738.observe i = (Through738Caps i).check := by
  have whereAt : i = 736 ∨ i = 737 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through738Segment : ObservedSegment Through738Caps 736 738 FivePackedReplay.Through738.initial FivePackedReplay.Through738.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through738.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through738.replay Through738Agreement

private noncomputable def Through740Caps : ℕ → Limits
  | 738 => FivePackedReplay.Through740.caps738
  | 739 => FivePackedReplay.Through740.caps739
  | _ => ⟨0, 0⟩

private theorem Through740Agreement (i : ℕ) (lower : 738 ≤ i) (upper : i < 740) :
    FivePackedReplay.Through740.observe i = (Through740Caps i).check := by
  have whereAt : i = 738 ∨ i = 739 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through740Segment : ObservedSegment Through740Caps 738 740 FivePackedReplay.Through740.initial FivePackedReplay.Through740.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through740.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through740.replay Through740Agreement

private noncomputable def Through742Caps : ℕ → Limits
  | 740 => FivePackedReplay.Through742.caps740
  | 741 => FivePackedReplay.Through742.caps741
  | _ => ⟨0, 0⟩

private theorem Through742Agreement (i : ℕ) (lower : 740 ≤ i) (upper : i < 742) :
    FivePackedReplay.Through742.observe i = (Through742Caps i).check := by
  have whereAt : i = 740 ∨ i = 741 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through742Segment : ObservedSegment Through742Caps 740 742 FivePackedReplay.Through742.initial FivePackedReplay.Through742.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through742.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through742.replay Through742Agreement

private noncomputable def Through744Caps : ℕ → Limits
  | 742 => FivePackedReplay.Through744.caps742
  | 743 => FivePackedReplay.Through744.caps743
  | _ => ⟨0, 0⟩

private theorem Through744Agreement (i : ℕ) (lower : 742 ≤ i) (upper : i < 744) :
    FivePackedReplay.Through744.observe i = (Through744Caps i).check := by
  have whereAt : i = 742 ∨ i = 743 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through744Segment : ObservedSegment Through744Caps 742 744 FivePackedReplay.Through744.initial FivePackedReplay.Through744.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through744.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through744.replay Through744Agreement

private noncomputable def Through746Caps : ℕ → Limits
  | 744 => FivePackedReplay.Through746.caps744
  | 745 => FivePackedReplay.Through746.caps745
  | _ => ⟨0, 0⟩

private theorem Through746Agreement (i : ℕ) (lower : 744 ≤ i) (upper : i < 746) :
    FivePackedReplay.Through746.observe i = (Through746Caps i).check := by
  have whereAt : i = 744 ∨ i = 745 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through746Segment : ObservedSegment Through746Caps 744 746 FivePackedReplay.Through746.initial FivePackedReplay.Through746.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through746.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through746.replay Through746Agreement

private noncomputable def Through748Caps : ℕ → Limits
  | 746 => FivePackedReplay.Through748.caps746
  | 747 => FivePackedReplay.Through748.caps747
  | _ => ⟨0, 0⟩

private theorem Through748Agreement (i : ℕ) (lower : 746 ≤ i) (upper : i < 748) :
    FivePackedReplay.Through748.observe i = (Through748Caps i).check := by
  have whereAt : i = 746 ∨ i = 747 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through748Segment : ObservedSegment Through748Caps 746 748 FivePackedReplay.Through748.initial FivePackedReplay.Through748.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through748.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through748.replay Through748Agreement

private noncomputable def Through750Caps : ℕ → Limits
  | 748 => FivePackedReplay.Through750.caps748
  | 749 => FivePackedReplay.Through750.caps749
  | _ => ⟨0, 0⟩

private theorem Through750Agreement (i : ℕ) (lower : 748 ≤ i) (upper : i < 750) :
    FivePackedReplay.Through750.observe i = (Through750Caps i).check := by
  have whereAt : i = 748 ∨ i = 749 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through750Segment : ObservedSegment Through750Caps 748 750 FivePackedReplay.Through750.initial FivePackedReplay.Through750.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through750.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through750.replay Through750Agreement

private noncomputable def Through752Caps : ℕ → Limits
  | 750 => FivePackedReplay.Through752.caps750
  | 751 => FivePackedReplay.Through752.caps751
  | _ => ⟨0, 0⟩

private theorem Through752Agreement (i : ℕ) (lower : 750 ≤ i) (upper : i < 752) :
    FivePackedReplay.Through752.observe i = (Through752Caps i).check := by
  have whereAt : i = 750 ∨ i = 751 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through752Segment : ObservedSegment Through752Caps 750 752 FivePackedReplay.Through752.initial FivePackedReplay.Through752.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through752.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through752.replay Through752Agreement

private noncomputable def Through754Caps : ℕ → Limits
  | 752 => FivePackedReplay.Through754.caps752
  | 753 => FivePackedReplay.Through754.caps753
  | _ => ⟨0, 0⟩

private theorem Through754Agreement (i : ℕ) (lower : 752 ≤ i) (upper : i < 754) :
    FivePackedReplay.Through754.observe i = (Through754Caps i).check := by
  have whereAt : i = 752 ∨ i = 753 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through754Segment : ObservedSegment Through754Caps 752 754 FivePackedReplay.Through754.initial FivePackedReplay.Through754.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through754.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through754.replay Through754Agreement

private noncomputable def Through756Caps : ℕ → Limits
  | 754 => FivePackedReplay.Through756.caps754
  | 755 => FivePackedReplay.Through756.caps755
  | _ => ⟨0, 0⟩

private theorem Through756Agreement (i : ℕ) (lower : 754 ≤ i) (upper : i < 756) :
    FivePackedReplay.Through756.observe i = (Through756Caps i).check := by
  have whereAt : i = 754 ∨ i = 755 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through756Segment : ObservedSegment Through756Caps 754 756 FivePackedReplay.Through756.initial FivePackedReplay.Through756.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through756.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through756.replay Through756Agreement

private noncomputable def Through758Caps : ℕ → Limits
  | 756 => FivePackedReplay.Through758.caps756
  | 757 => FivePackedReplay.Through758.caps757
  | _ => ⟨0, 0⟩

private theorem Through758Agreement (i : ℕ) (lower : 756 ≤ i) (upper : i < 758) :
    FivePackedReplay.Through758.observe i = (Through758Caps i).check := by
  have whereAt : i = 756 ∨ i = 757 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through758Segment : ObservedSegment Through758Caps 756 758 FivePackedReplay.Through758.initial FivePackedReplay.Through758.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through758.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through758.replay Through758Agreement

private noncomputable def Through760Caps : ℕ → Limits
  | 758 => FivePackedReplay.Through760.caps758
  | 759 => FivePackedReplay.Through760.caps759
  | _ => ⟨0, 0⟩

private theorem Through760Agreement (i : ℕ) (lower : 758 ≤ i) (upper : i < 760) :
    FivePackedReplay.Through760.observe i = (Through760Caps i).check := by
  have whereAt : i = 758 ∨ i = 759 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through760Segment : ObservedSegment Through760Caps 758 760 FivePackedReplay.Through760.initial FivePackedReplay.Through760.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through760.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through760.replay Through760Agreement

private noncomputable def Through762Caps : ℕ → Limits
  | 760 => FivePackedReplay.Through762.caps760
  | 761 => FivePackedReplay.Through762.caps761
  | _ => ⟨0, 0⟩

private theorem Through762Agreement (i : ℕ) (lower : 760 ≤ i) (upper : i < 762) :
    FivePackedReplay.Through762.observe i = (Through762Caps i).check := by
  have whereAt : i = 760 ∨ i = 761 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through762Segment : ObservedSegment Through762Caps 760 762 FivePackedReplay.Through762.initial FivePackedReplay.Through762.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through762.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through762.replay Through762Agreement

private noncomputable def Through764Caps : ℕ → Limits
  | 762 => FivePackedReplay.Through764.caps762
  | 763 => FivePackedReplay.Through764.caps763
  | _ => ⟨0, 0⟩

private theorem Through764Agreement (i : ℕ) (lower : 762 ≤ i) (upper : i < 764) :
    FivePackedReplay.Through764.observe i = (Through764Caps i).check := by
  have whereAt : i = 762 ∨ i = 763 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through764Segment : ObservedSegment Through764Caps 762 764 FivePackedReplay.Through764.initial FivePackedReplay.Through764.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through764.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through764.replay Through764Agreement

private noncomputable def Through766Caps : ℕ → Limits
  | 764 => FivePackedReplay.Through766.caps764
  | 765 => FivePackedReplay.Through766.caps765
  | _ => ⟨0, 0⟩

private theorem Through766Agreement (i : ℕ) (lower : 764 ≤ i) (upper : i < 766) :
    FivePackedReplay.Through766.observe i = (Through766Caps i).check := by
  have whereAt : i = 764 ∨ i = 765 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through766Segment : ObservedSegment Through766Caps 764 766 FivePackedReplay.Through766.initial FivePackedReplay.Through766.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through766.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through766.replay Through766Agreement

private noncomputable def Through768Caps : ℕ → Limits
  | 766 => FivePackedReplay.Through768.caps766
  | 767 => FivePackedReplay.Through768.caps767
  | _ => ⟨0, 0⟩

private theorem Through768Agreement (i : ℕ) (lower : 766 ≤ i) (upper : i < 768) :
    FivePackedReplay.Through768.observe i = (Through768Caps i).check := by
  have whereAt : i = 766 ∨ i = 767 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through768Segment : ObservedSegment Through768Caps 766 768 FivePackedReplay.Through768.initial FivePackedReplay.Through768.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through768.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through768.replay Through768Agreement

private noncomputable def Through770Caps : ℕ → Limits
  | 768 => FivePackedReplay.Through770.caps768
  | 769 => FivePackedReplay.Through770.caps769
  | _ => ⟨0, 0⟩

private theorem Through770Agreement (i : ℕ) (lower : 768 ≤ i) (upper : i < 770) :
    FivePackedReplay.Through770.observe i = (Through770Caps i).check := by
  have whereAt : i = 768 ∨ i = 769 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through770Segment : ObservedSegment Through770Caps 768 770 FivePackedReplay.Through770.initial FivePackedReplay.Through770.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through770.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through770.replay Through770Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 746 (splitLimits 734 (splitLimits 728 (splitLimits 724 Through724Caps (splitLimits 726 Through726Caps Through728Caps)) (splitLimits 730 Through730Caps (splitLimits 732 Through732Caps Through734Caps))) (splitLimits 740 (splitLimits 736 Through736Caps (splitLimits 738 Through738Caps Through740Caps)) (splitLimits 742 Through742Caps (splitLimits 744 Through744Caps Through746Caps)))) (splitLimits 758 (splitLimits 752 (splitLimits 748 Through748Caps (splitLimits 750 Through750Caps Through752Caps)) (splitLimits 754 Through754Caps (splitLimits 756 Through756Caps Through758Caps))) (splitLimits 764 (splitLimits 760 Through760Caps (splitLimits 762 Through762Caps Through764Caps)) (splitLimits 766 Through766Caps (splitLimits 768 Through768Caps Through770Caps)))))

theorem segment : ObservedSegment limits 722 770
    FivePackedReplay.Through724.initial FivePackedReplay.Through770.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through724Segment (ObservedSegment.join Through726Segment Through728Segment)) (ObservedSegment.join Through730Segment (ObservedSegment.join Through732Segment Through734Segment))) (ObservedSegment.join (ObservedSegment.join Through736Segment (ObservedSegment.join Through738Segment Through740Segment)) (ObservedSegment.join Through742Segment (ObservedSegment.join Through744Segment Through746Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through748Segment (ObservedSegment.join Through750Segment Through752Segment)) (ObservedSegment.join Through754Segment (ObservedSegment.join Through756Segment Through758Segment))) (ObservedSegment.join (ObservedSegment.join Through760Segment (ObservedSegment.join Through762Segment Through764Segment)) (ObservedSegment.join Through766Segment (ObservedSegment.join Through768Segment Through770Segment)))))

end FiveObservedChunk770
