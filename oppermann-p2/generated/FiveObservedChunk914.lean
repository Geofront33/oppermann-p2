import OppermannP2.HalfTerminalFiveObservedAssembly
import Through8
import Through868
import Through870
import Through872
import Through874
import Through876
import Through878
import Through880
import Through882
import Through884
import Through886
import Through888
import Through890
import Through892
import Through894
import Through896
import Through898
import Through900
import Through902
import Through904
import Through906
import Through908
import Through910
import Through912
import Through914

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk914

private noncomputable def Through868Caps : ℕ → Limits
  | 866 => FivePackedReplay.Through868.caps866
  | 867 => FivePackedReplay.Through868.caps867
  | _ => ⟨0, 0⟩

private theorem Through868Agreement (i : ℕ) (lower : 866 ≤ i) (upper : i < 868) :
    FivePackedReplay.Through868.observe i = (Through868Caps i).check := by
  have whereAt : i = 866 ∨ i = 867 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through868Segment : ObservedSegment Through868Caps 866 868 FivePackedReplay.Through868.initial FivePackedReplay.Through868.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through868.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through868.replay Through868Agreement

private noncomputable def Through870Caps : ℕ → Limits
  | 868 => FivePackedReplay.Through870.caps868
  | 869 => FivePackedReplay.Through870.caps869
  | _ => ⟨0, 0⟩

private theorem Through870Agreement (i : ℕ) (lower : 868 ≤ i) (upper : i < 870) :
    FivePackedReplay.Through870.observe i = (Through870Caps i).check := by
  have whereAt : i = 868 ∨ i = 869 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through870Segment : ObservedSegment Through870Caps 868 870 FivePackedReplay.Through870.initial FivePackedReplay.Through870.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through870.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through870.replay Through870Agreement

private noncomputable def Through872Caps : ℕ → Limits
  | 870 => FivePackedReplay.Through872.caps870
  | 871 => FivePackedReplay.Through872.caps871
  | _ => ⟨0, 0⟩

private theorem Through872Agreement (i : ℕ) (lower : 870 ≤ i) (upper : i < 872) :
    FivePackedReplay.Through872.observe i = (Through872Caps i).check := by
  have whereAt : i = 870 ∨ i = 871 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through872Segment : ObservedSegment Through872Caps 870 872 FivePackedReplay.Through872.initial FivePackedReplay.Through872.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through872.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through872.replay Through872Agreement

private noncomputable def Through874Caps : ℕ → Limits
  | 872 => FivePackedReplay.Through874.caps872
  | 873 => FivePackedReplay.Through874.caps873
  | _ => ⟨0, 0⟩

private theorem Through874Agreement (i : ℕ) (lower : 872 ≤ i) (upper : i < 874) :
    FivePackedReplay.Through874.observe i = (Through874Caps i).check := by
  have whereAt : i = 872 ∨ i = 873 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through874Segment : ObservedSegment Through874Caps 872 874 FivePackedReplay.Through874.initial FivePackedReplay.Through874.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through874.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through874.replay Through874Agreement

private noncomputable def Through876Caps : ℕ → Limits
  | 874 => FivePackedReplay.Through876.caps874
  | 875 => FivePackedReplay.Through876.caps875
  | _ => ⟨0, 0⟩

private theorem Through876Agreement (i : ℕ) (lower : 874 ≤ i) (upper : i < 876) :
    FivePackedReplay.Through876.observe i = (Through876Caps i).check := by
  have whereAt : i = 874 ∨ i = 875 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through876Segment : ObservedSegment Through876Caps 874 876 FivePackedReplay.Through876.initial FivePackedReplay.Through876.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through876.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through876.replay Through876Agreement

private noncomputable def Through878Caps : ℕ → Limits
  | 876 => FivePackedReplay.Through878.caps876
  | 877 => FivePackedReplay.Through878.caps877
  | _ => ⟨0, 0⟩

private theorem Through878Agreement (i : ℕ) (lower : 876 ≤ i) (upper : i < 878) :
    FivePackedReplay.Through878.observe i = (Through878Caps i).check := by
  have whereAt : i = 876 ∨ i = 877 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through878Segment : ObservedSegment Through878Caps 876 878 FivePackedReplay.Through878.initial FivePackedReplay.Through878.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through878.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through878.replay Through878Agreement

private noncomputable def Through880Caps : ℕ → Limits
  | 878 => FivePackedReplay.Through880.caps878
  | 879 => FivePackedReplay.Through880.caps879
  | _ => ⟨0, 0⟩

private theorem Through880Agreement (i : ℕ) (lower : 878 ≤ i) (upper : i < 880) :
    FivePackedReplay.Through880.observe i = (Through880Caps i).check := by
  have whereAt : i = 878 ∨ i = 879 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through880Segment : ObservedSegment Through880Caps 878 880 FivePackedReplay.Through880.initial FivePackedReplay.Through880.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through880.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through880.replay Through880Agreement

private noncomputable def Through882Caps : ℕ → Limits
  | 880 => FivePackedReplay.Through882.caps880
  | 881 => FivePackedReplay.Through882.caps881
  | _ => ⟨0, 0⟩

private theorem Through882Agreement (i : ℕ) (lower : 880 ≤ i) (upper : i < 882) :
    FivePackedReplay.Through882.observe i = (Through882Caps i).check := by
  have whereAt : i = 880 ∨ i = 881 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through882Segment : ObservedSegment Through882Caps 880 882 FivePackedReplay.Through882.initial FivePackedReplay.Through882.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through882.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through882.replay Through882Agreement

private noncomputable def Through884Caps : ℕ → Limits
  | 882 => FivePackedReplay.Through884.caps882
  | 883 => FivePackedReplay.Through884.caps883
  | _ => ⟨0, 0⟩

private theorem Through884Agreement (i : ℕ) (lower : 882 ≤ i) (upper : i < 884) :
    FivePackedReplay.Through884.observe i = (Through884Caps i).check := by
  have whereAt : i = 882 ∨ i = 883 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through884Segment : ObservedSegment Through884Caps 882 884 FivePackedReplay.Through884.initial FivePackedReplay.Through884.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through884.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through884.replay Through884Agreement

private noncomputable def Through886Caps : ℕ → Limits
  | 884 => FivePackedReplay.Through886.caps884
  | 885 => FivePackedReplay.Through886.caps885
  | _ => ⟨0, 0⟩

private theorem Through886Agreement (i : ℕ) (lower : 884 ≤ i) (upper : i < 886) :
    FivePackedReplay.Through886.observe i = (Through886Caps i).check := by
  have whereAt : i = 884 ∨ i = 885 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through886Segment : ObservedSegment Through886Caps 884 886 FivePackedReplay.Through886.initial FivePackedReplay.Through886.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through886.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through886.replay Through886Agreement

private noncomputable def Through888Caps : ℕ → Limits
  | 886 => FivePackedReplay.Through888.caps886
  | 887 => FivePackedReplay.Through888.caps887
  | _ => ⟨0, 0⟩

private theorem Through888Agreement (i : ℕ) (lower : 886 ≤ i) (upper : i < 888) :
    FivePackedReplay.Through888.observe i = (Through888Caps i).check := by
  have whereAt : i = 886 ∨ i = 887 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through888Segment : ObservedSegment Through888Caps 886 888 FivePackedReplay.Through888.initial FivePackedReplay.Through888.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through888.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through888.replay Through888Agreement

private noncomputable def Through890Caps : ℕ → Limits
  | 888 => FivePackedReplay.Through890.caps888
  | 889 => FivePackedReplay.Through890.caps889
  | _ => ⟨0, 0⟩

private theorem Through890Agreement (i : ℕ) (lower : 888 ≤ i) (upper : i < 890) :
    FivePackedReplay.Through890.observe i = (Through890Caps i).check := by
  have whereAt : i = 888 ∨ i = 889 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through890Segment : ObservedSegment Through890Caps 888 890 FivePackedReplay.Through890.initial FivePackedReplay.Through890.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through890.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through890.replay Through890Agreement

private noncomputable def Through892Caps : ℕ → Limits
  | 890 => FivePackedReplay.Through892.caps890
  | 891 => FivePackedReplay.Through892.caps891
  | _ => ⟨0, 0⟩

private theorem Through892Agreement (i : ℕ) (lower : 890 ≤ i) (upper : i < 892) :
    FivePackedReplay.Through892.observe i = (Through892Caps i).check := by
  have whereAt : i = 890 ∨ i = 891 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through892Segment : ObservedSegment Through892Caps 890 892 FivePackedReplay.Through892.initial FivePackedReplay.Through892.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through892.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through892.replay Through892Agreement

private noncomputable def Through894Caps : ℕ → Limits
  | 892 => FivePackedReplay.Through894.caps892
  | 893 => FivePackedReplay.Through894.caps893
  | _ => ⟨0, 0⟩

private theorem Through894Agreement (i : ℕ) (lower : 892 ≤ i) (upper : i < 894) :
    FivePackedReplay.Through894.observe i = (Through894Caps i).check := by
  have whereAt : i = 892 ∨ i = 893 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through894Segment : ObservedSegment Through894Caps 892 894 FivePackedReplay.Through894.initial FivePackedReplay.Through894.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through894.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through894.replay Through894Agreement

private noncomputable def Through896Caps : ℕ → Limits
  | 894 => FivePackedReplay.Through896.caps894
  | 895 => FivePackedReplay.Through896.caps895
  | _ => ⟨0, 0⟩

private theorem Through896Agreement (i : ℕ) (lower : 894 ≤ i) (upper : i < 896) :
    FivePackedReplay.Through896.observe i = (Through896Caps i).check := by
  have whereAt : i = 894 ∨ i = 895 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through896Segment : ObservedSegment Through896Caps 894 896 FivePackedReplay.Through896.initial FivePackedReplay.Through896.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through896.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through896.replay Through896Agreement

private noncomputable def Through898Caps : ℕ → Limits
  | 896 => FivePackedReplay.Through898.caps896
  | 897 => FivePackedReplay.Through898.caps897
  | _ => ⟨0, 0⟩

private theorem Through898Agreement (i : ℕ) (lower : 896 ≤ i) (upper : i < 898) :
    FivePackedReplay.Through898.observe i = (Through898Caps i).check := by
  have whereAt : i = 896 ∨ i = 897 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through898Segment : ObservedSegment Through898Caps 896 898 FivePackedReplay.Through898.initial FivePackedReplay.Through898.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through898.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through898.replay Through898Agreement

private noncomputable def Through900Caps : ℕ → Limits
  | 898 => FivePackedReplay.Through900.caps898
  | 899 => FivePackedReplay.Through900.caps899
  | _ => ⟨0, 0⟩

private theorem Through900Agreement (i : ℕ) (lower : 898 ≤ i) (upper : i < 900) :
    FivePackedReplay.Through900.observe i = (Through900Caps i).check := by
  have whereAt : i = 898 ∨ i = 899 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through900Segment : ObservedSegment Through900Caps 898 900 FivePackedReplay.Through900.initial FivePackedReplay.Through900.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through900.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through900.replay Through900Agreement

private noncomputable def Through902Caps : ℕ → Limits
  | 900 => FivePackedReplay.Through902.caps900
  | 901 => FivePackedReplay.Through902.caps901
  | _ => ⟨0, 0⟩

private theorem Through902Agreement (i : ℕ) (lower : 900 ≤ i) (upper : i < 902) :
    FivePackedReplay.Through902.observe i = (Through902Caps i).check := by
  have whereAt : i = 900 ∨ i = 901 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through902Segment : ObservedSegment Through902Caps 900 902 FivePackedReplay.Through902.initial FivePackedReplay.Through902.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through902.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through902.replay Through902Agreement

private noncomputable def Through904Caps : ℕ → Limits
  | 902 => FivePackedReplay.Through904.caps902
  | 903 => FivePackedReplay.Through904.caps903
  | _ => ⟨0, 0⟩

private theorem Through904Agreement (i : ℕ) (lower : 902 ≤ i) (upper : i < 904) :
    FivePackedReplay.Through904.observe i = (Through904Caps i).check := by
  have whereAt : i = 902 ∨ i = 903 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through904Segment : ObservedSegment Through904Caps 902 904 FivePackedReplay.Through904.initial FivePackedReplay.Through904.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through904.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through904.replay Through904Agreement

private noncomputable def Through906Caps : ℕ → Limits
  | 904 => FivePackedReplay.Through906.caps904
  | 905 => FivePackedReplay.Through906.caps905
  | _ => ⟨0, 0⟩

private theorem Through906Agreement (i : ℕ) (lower : 904 ≤ i) (upper : i < 906) :
    FivePackedReplay.Through906.observe i = (Through906Caps i).check := by
  have whereAt : i = 904 ∨ i = 905 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through906Segment : ObservedSegment Through906Caps 904 906 FivePackedReplay.Through906.initial FivePackedReplay.Through906.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through906.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through906.replay Through906Agreement

private noncomputable def Through908Caps : ℕ → Limits
  | 906 => FivePackedReplay.Through908.caps906
  | 907 => FivePackedReplay.Through908.caps907
  | _ => ⟨0, 0⟩

private theorem Through908Agreement (i : ℕ) (lower : 906 ≤ i) (upper : i < 908) :
    FivePackedReplay.Through908.observe i = (Through908Caps i).check := by
  have whereAt : i = 906 ∨ i = 907 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through908Segment : ObservedSegment Through908Caps 906 908 FivePackedReplay.Through908.initial FivePackedReplay.Through908.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through908.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through908.replay Through908Agreement

private noncomputable def Through910Caps : ℕ → Limits
  | 908 => FivePackedReplay.Through910.caps908
  | 909 => FivePackedReplay.Through910.caps909
  | _ => ⟨0, 0⟩

private theorem Through910Agreement (i : ℕ) (lower : 908 ≤ i) (upper : i < 910) :
    FivePackedReplay.Through910.observe i = (Through910Caps i).check := by
  have whereAt : i = 908 ∨ i = 909 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through910Segment : ObservedSegment Through910Caps 908 910 FivePackedReplay.Through910.initial FivePackedReplay.Through910.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through910.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through910.replay Through910Agreement

private noncomputable def Through912Caps : ℕ → Limits
  | 910 => FivePackedReplay.Through912.caps910
  | 911 => FivePackedReplay.Through912.caps911
  | _ => ⟨0, 0⟩

private theorem Through912Agreement (i : ℕ) (lower : 910 ≤ i) (upper : i < 912) :
    FivePackedReplay.Through912.observe i = (Through912Caps i).check := by
  have whereAt : i = 910 ∨ i = 911 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through912Segment : ObservedSegment Through912Caps 910 912 FivePackedReplay.Through912.initial FivePackedReplay.Through912.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through912.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through912.replay Through912Agreement

private noncomputable def Through914Caps : ℕ → Limits
  | 912 => FivePackedReplay.Through914.caps912
  | 913 => FivePackedReplay.Through914.caps913
  | _ => ⟨0, 0⟩

private theorem Through914Agreement (i : ℕ) (lower : 912 ≤ i) (upper : i < 914) :
    FivePackedReplay.Through914.observe i = (Through914Caps i).check := by
  have whereAt : i = 912 ∨ i = 913 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through914Segment : ObservedSegment Through914Caps 912 914 FivePackedReplay.Through914.initial FivePackedReplay.Through914.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through914.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through914.replay Through914Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 890 (splitLimits 878 (splitLimits 872 (splitLimits 868 Through868Caps (splitLimits 870 Through870Caps Through872Caps)) (splitLimits 874 Through874Caps (splitLimits 876 Through876Caps Through878Caps))) (splitLimits 884 (splitLimits 880 Through880Caps (splitLimits 882 Through882Caps Through884Caps)) (splitLimits 886 Through886Caps (splitLimits 888 Through888Caps Through890Caps)))) (splitLimits 902 (splitLimits 896 (splitLimits 892 Through892Caps (splitLimits 894 Through894Caps Through896Caps)) (splitLimits 898 Through898Caps (splitLimits 900 Through900Caps Through902Caps))) (splitLimits 908 (splitLimits 904 Through904Caps (splitLimits 906 Through906Caps Through908Caps)) (splitLimits 910 Through910Caps (splitLimits 912 Through912Caps Through914Caps)))))

theorem segment : ObservedSegment limits 866 914
    FivePackedReplay.Through868.initial FivePackedReplay.Through914.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through868Segment (ObservedSegment.join Through870Segment Through872Segment)) (ObservedSegment.join Through874Segment (ObservedSegment.join Through876Segment Through878Segment))) (ObservedSegment.join (ObservedSegment.join Through880Segment (ObservedSegment.join Through882Segment Through884Segment)) (ObservedSegment.join Through886Segment (ObservedSegment.join Through888Segment Through890Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through892Segment (ObservedSegment.join Through894Segment Through896Segment)) (ObservedSegment.join Through898Segment (ObservedSegment.join Through900Segment Through902Segment))) (ObservedSegment.join (ObservedSegment.join Through904Segment (ObservedSegment.join Through906Segment Through908Segment)) (ObservedSegment.join Through910Segment (ObservedSegment.join Through912Segment Through914Segment)))))

end FiveObservedChunk914
