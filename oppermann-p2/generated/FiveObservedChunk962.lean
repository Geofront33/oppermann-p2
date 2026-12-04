import OppermannP2.HalfTerminalFiveObservedAssembly
import Through8
import Through916
import Through918
import Through920
import Through922
import Through924
import Through926
import Through928
import Through930
import Through932
import Through934
import Through936
import Through938
import Through940
import Through942
import Through944
import Through946
import Through948
import Through950
import Through952
import Through954
import Through956
import Through958
import Through960
import Through962

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk962

private noncomputable def Through916Caps : ℕ → Limits
  | 914 => FivePackedReplay.Through916.caps914
  | 915 => FivePackedReplay.Through916.caps915
  | _ => ⟨0, 0⟩

private theorem Through916Agreement (i : ℕ) (lower : 914 ≤ i) (upper : i < 916) :
    FivePackedReplay.Through916.observe i = (Through916Caps i).check := by
  have whereAt : i = 914 ∨ i = 915 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through916Segment : ObservedSegment Through916Caps 914 916 FivePackedReplay.Through916.initial FivePackedReplay.Through916.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through916.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through916.replay Through916Agreement

private noncomputable def Through918Caps : ℕ → Limits
  | 916 => FivePackedReplay.Through918.caps916
  | 917 => FivePackedReplay.Through918.caps917
  | _ => ⟨0, 0⟩

private theorem Through918Agreement (i : ℕ) (lower : 916 ≤ i) (upper : i < 918) :
    FivePackedReplay.Through918.observe i = (Through918Caps i).check := by
  have whereAt : i = 916 ∨ i = 917 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through918Segment : ObservedSegment Through918Caps 916 918 FivePackedReplay.Through918.initial FivePackedReplay.Through918.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through918.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through918.replay Through918Agreement

private noncomputable def Through920Caps : ℕ → Limits
  | 918 => FivePackedReplay.Through920.caps918
  | 919 => FivePackedReplay.Through920.caps919
  | _ => ⟨0, 0⟩

private theorem Through920Agreement (i : ℕ) (lower : 918 ≤ i) (upper : i < 920) :
    FivePackedReplay.Through920.observe i = (Through920Caps i).check := by
  have whereAt : i = 918 ∨ i = 919 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through920Segment : ObservedSegment Through920Caps 918 920 FivePackedReplay.Through920.initial FivePackedReplay.Through920.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through920.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through920.replay Through920Agreement

private noncomputable def Through922Caps : ℕ → Limits
  | 920 => FivePackedReplay.Through922.caps920
  | 921 => FivePackedReplay.Through922.caps921
  | _ => ⟨0, 0⟩

private theorem Through922Agreement (i : ℕ) (lower : 920 ≤ i) (upper : i < 922) :
    FivePackedReplay.Through922.observe i = (Through922Caps i).check := by
  have whereAt : i = 920 ∨ i = 921 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through922Segment : ObservedSegment Through922Caps 920 922 FivePackedReplay.Through922.initial FivePackedReplay.Through922.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through922.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through922.replay Through922Agreement

private noncomputable def Through924Caps : ℕ → Limits
  | 922 => FivePackedReplay.Through924.caps922
  | 923 => FivePackedReplay.Through924.caps923
  | _ => ⟨0, 0⟩

private theorem Through924Agreement (i : ℕ) (lower : 922 ≤ i) (upper : i < 924) :
    FivePackedReplay.Through924.observe i = (Through924Caps i).check := by
  have whereAt : i = 922 ∨ i = 923 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through924Segment : ObservedSegment Through924Caps 922 924 FivePackedReplay.Through924.initial FivePackedReplay.Through924.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through924.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through924.replay Through924Agreement

private noncomputable def Through926Caps : ℕ → Limits
  | 924 => FivePackedReplay.Through926.caps924
  | 925 => FivePackedReplay.Through926.caps925
  | _ => ⟨0, 0⟩

private theorem Through926Agreement (i : ℕ) (lower : 924 ≤ i) (upper : i < 926) :
    FivePackedReplay.Through926.observe i = (Through926Caps i).check := by
  have whereAt : i = 924 ∨ i = 925 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through926Segment : ObservedSegment Through926Caps 924 926 FivePackedReplay.Through926.initial FivePackedReplay.Through926.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through926.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through926.replay Through926Agreement

private noncomputable def Through928Caps : ℕ → Limits
  | 926 => FivePackedReplay.Through928.caps926
  | 927 => FivePackedReplay.Through928.caps927
  | _ => ⟨0, 0⟩

private theorem Through928Agreement (i : ℕ) (lower : 926 ≤ i) (upper : i < 928) :
    FivePackedReplay.Through928.observe i = (Through928Caps i).check := by
  have whereAt : i = 926 ∨ i = 927 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through928Segment : ObservedSegment Through928Caps 926 928 FivePackedReplay.Through928.initial FivePackedReplay.Through928.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through928.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through928.replay Through928Agreement

private noncomputable def Through930Caps : ℕ → Limits
  | 928 => FivePackedReplay.Through930.caps928
  | 929 => FivePackedReplay.Through930.caps929
  | _ => ⟨0, 0⟩

private theorem Through930Agreement (i : ℕ) (lower : 928 ≤ i) (upper : i < 930) :
    FivePackedReplay.Through930.observe i = (Through930Caps i).check := by
  have whereAt : i = 928 ∨ i = 929 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through930Segment : ObservedSegment Through930Caps 928 930 FivePackedReplay.Through930.initial FivePackedReplay.Through930.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through930.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through930.replay Through930Agreement

private noncomputable def Through932Caps : ℕ → Limits
  | 930 => FivePackedReplay.Through932.caps930
  | 931 => FivePackedReplay.Through932.caps931
  | _ => ⟨0, 0⟩

private theorem Through932Agreement (i : ℕ) (lower : 930 ≤ i) (upper : i < 932) :
    FivePackedReplay.Through932.observe i = (Through932Caps i).check := by
  have whereAt : i = 930 ∨ i = 931 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through932Segment : ObservedSegment Through932Caps 930 932 FivePackedReplay.Through932.initial FivePackedReplay.Through932.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through932.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through932.replay Through932Agreement

private noncomputable def Through934Caps : ℕ → Limits
  | 932 => FivePackedReplay.Through934.caps932
  | 933 => FivePackedReplay.Through934.caps933
  | _ => ⟨0, 0⟩

private theorem Through934Agreement (i : ℕ) (lower : 932 ≤ i) (upper : i < 934) :
    FivePackedReplay.Through934.observe i = (Through934Caps i).check := by
  have whereAt : i = 932 ∨ i = 933 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through934Segment : ObservedSegment Through934Caps 932 934 FivePackedReplay.Through934.initial FivePackedReplay.Through934.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through934.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through934.replay Through934Agreement

private noncomputable def Through936Caps : ℕ → Limits
  | 934 => FivePackedReplay.Through936.caps934
  | 935 => FivePackedReplay.Through936.caps935
  | _ => ⟨0, 0⟩

private theorem Through936Agreement (i : ℕ) (lower : 934 ≤ i) (upper : i < 936) :
    FivePackedReplay.Through936.observe i = (Through936Caps i).check := by
  have whereAt : i = 934 ∨ i = 935 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through936Segment : ObservedSegment Through936Caps 934 936 FivePackedReplay.Through936.initial FivePackedReplay.Through936.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through936.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through936.replay Through936Agreement

private noncomputable def Through938Caps : ℕ → Limits
  | 936 => FivePackedReplay.Through938.caps936
  | 937 => FivePackedReplay.Through938.caps937
  | _ => ⟨0, 0⟩

private theorem Through938Agreement (i : ℕ) (lower : 936 ≤ i) (upper : i < 938) :
    FivePackedReplay.Through938.observe i = (Through938Caps i).check := by
  have whereAt : i = 936 ∨ i = 937 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through938Segment : ObservedSegment Through938Caps 936 938 FivePackedReplay.Through938.initial FivePackedReplay.Through938.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through938.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through938.replay Through938Agreement

private noncomputable def Through940Caps : ℕ → Limits
  | 938 => FivePackedReplay.Through940.caps938
  | 939 => FivePackedReplay.Through940.caps939
  | _ => ⟨0, 0⟩

private theorem Through940Agreement (i : ℕ) (lower : 938 ≤ i) (upper : i < 940) :
    FivePackedReplay.Through940.observe i = (Through940Caps i).check := by
  have whereAt : i = 938 ∨ i = 939 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through940Segment : ObservedSegment Through940Caps 938 940 FivePackedReplay.Through940.initial FivePackedReplay.Through940.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through940.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through940.replay Through940Agreement

private noncomputable def Through942Caps : ℕ → Limits
  | 940 => FivePackedReplay.Through942.caps940
  | 941 => FivePackedReplay.Through942.caps941
  | _ => ⟨0, 0⟩

private theorem Through942Agreement (i : ℕ) (lower : 940 ≤ i) (upper : i < 942) :
    FivePackedReplay.Through942.observe i = (Through942Caps i).check := by
  have whereAt : i = 940 ∨ i = 941 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through942Segment : ObservedSegment Through942Caps 940 942 FivePackedReplay.Through942.initial FivePackedReplay.Through942.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through942.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through942.replay Through942Agreement

private noncomputable def Through944Caps : ℕ → Limits
  | 942 => FivePackedReplay.Through944.caps942
  | 943 => FivePackedReplay.Through944.caps943
  | _ => ⟨0, 0⟩

private theorem Through944Agreement (i : ℕ) (lower : 942 ≤ i) (upper : i < 944) :
    FivePackedReplay.Through944.observe i = (Through944Caps i).check := by
  have whereAt : i = 942 ∨ i = 943 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through944Segment : ObservedSegment Through944Caps 942 944 FivePackedReplay.Through944.initial FivePackedReplay.Through944.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through944.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through944.replay Through944Agreement

private noncomputable def Through946Caps : ℕ → Limits
  | 944 => FivePackedReplay.Through946.caps944
  | 945 => FivePackedReplay.Through946.caps945
  | _ => ⟨0, 0⟩

private theorem Through946Agreement (i : ℕ) (lower : 944 ≤ i) (upper : i < 946) :
    FivePackedReplay.Through946.observe i = (Through946Caps i).check := by
  have whereAt : i = 944 ∨ i = 945 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through946Segment : ObservedSegment Through946Caps 944 946 FivePackedReplay.Through946.initial FivePackedReplay.Through946.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through946.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through946.replay Through946Agreement

private noncomputable def Through948Caps : ℕ → Limits
  | 946 => FivePackedReplay.Through948.caps946
  | 947 => FivePackedReplay.Through948.caps947
  | _ => ⟨0, 0⟩

private theorem Through948Agreement (i : ℕ) (lower : 946 ≤ i) (upper : i < 948) :
    FivePackedReplay.Through948.observe i = (Through948Caps i).check := by
  have whereAt : i = 946 ∨ i = 947 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through948Segment : ObservedSegment Through948Caps 946 948 FivePackedReplay.Through948.initial FivePackedReplay.Through948.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through948.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through948.replay Through948Agreement

private noncomputable def Through950Caps : ℕ → Limits
  | 948 => FivePackedReplay.Through950.caps948
  | 949 => FivePackedReplay.Through950.caps949
  | _ => ⟨0, 0⟩

private theorem Through950Agreement (i : ℕ) (lower : 948 ≤ i) (upper : i < 950) :
    FivePackedReplay.Through950.observe i = (Through950Caps i).check := by
  have whereAt : i = 948 ∨ i = 949 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through950Segment : ObservedSegment Through950Caps 948 950 FivePackedReplay.Through950.initial FivePackedReplay.Through950.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through950.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through950.replay Through950Agreement

private noncomputable def Through952Caps : ℕ → Limits
  | 950 => FivePackedReplay.Through952.caps950
  | 951 => FivePackedReplay.Through952.caps951
  | _ => ⟨0, 0⟩

private theorem Through952Agreement (i : ℕ) (lower : 950 ≤ i) (upper : i < 952) :
    FivePackedReplay.Through952.observe i = (Through952Caps i).check := by
  have whereAt : i = 950 ∨ i = 951 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through952Segment : ObservedSegment Through952Caps 950 952 FivePackedReplay.Through952.initial FivePackedReplay.Through952.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through952.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through952.replay Through952Agreement

private noncomputable def Through954Caps : ℕ → Limits
  | 952 => FivePackedReplay.Through954.caps952
  | 953 => FivePackedReplay.Through954.caps953
  | _ => ⟨0, 0⟩

private theorem Through954Agreement (i : ℕ) (lower : 952 ≤ i) (upper : i < 954) :
    FivePackedReplay.Through954.observe i = (Through954Caps i).check := by
  have whereAt : i = 952 ∨ i = 953 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through954Segment : ObservedSegment Through954Caps 952 954 FivePackedReplay.Through954.initial FivePackedReplay.Through954.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through954.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through954.replay Through954Agreement

private noncomputable def Through956Caps : ℕ → Limits
  | 954 => FivePackedReplay.Through956.caps954
  | 955 => FivePackedReplay.Through956.caps955
  | _ => ⟨0, 0⟩

private theorem Through956Agreement (i : ℕ) (lower : 954 ≤ i) (upper : i < 956) :
    FivePackedReplay.Through956.observe i = (Through956Caps i).check := by
  have whereAt : i = 954 ∨ i = 955 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through956Segment : ObservedSegment Through956Caps 954 956 FivePackedReplay.Through956.initial FivePackedReplay.Through956.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through956.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through956.replay Through956Agreement

private noncomputable def Through958Caps : ℕ → Limits
  | 956 => FivePackedReplay.Through958.caps956
  | 957 => FivePackedReplay.Through958.caps957
  | _ => ⟨0, 0⟩

private theorem Through958Agreement (i : ℕ) (lower : 956 ≤ i) (upper : i < 958) :
    FivePackedReplay.Through958.observe i = (Through958Caps i).check := by
  have whereAt : i = 956 ∨ i = 957 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through958Segment : ObservedSegment Through958Caps 956 958 FivePackedReplay.Through958.initial FivePackedReplay.Through958.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through958.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through958.replay Through958Agreement

private noncomputable def Through960Caps : ℕ → Limits
  | 958 => FivePackedReplay.Through960.caps958
  | 959 => FivePackedReplay.Through960.caps959
  | _ => ⟨0, 0⟩

private theorem Through960Agreement (i : ℕ) (lower : 958 ≤ i) (upper : i < 960) :
    FivePackedReplay.Through960.observe i = (Through960Caps i).check := by
  have whereAt : i = 958 ∨ i = 959 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through960Segment : ObservedSegment Through960Caps 958 960 FivePackedReplay.Through960.initial FivePackedReplay.Through960.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through960.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through960.replay Through960Agreement

private noncomputable def Through962Caps : ℕ → Limits
  | 960 => FivePackedReplay.Through962.caps960
  | 961 => FivePackedReplay.Through962.caps961
  | _ => ⟨0, 0⟩

private theorem Through962Agreement (i : ℕ) (lower : 960 ≤ i) (upper : i < 962) :
    FivePackedReplay.Through962.observe i = (Through962Caps i).check := by
  have whereAt : i = 960 ∨ i = 961 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through962Segment : ObservedSegment Through962Caps 960 962 FivePackedReplay.Through962.initial FivePackedReplay.Through962.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through962.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through962.replay Through962Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 938 (splitLimits 926 (splitLimits 920 (splitLimits 916 Through916Caps (splitLimits 918 Through918Caps Through920Caps)) (splitLimits 922 Through922Caps (splitLimits 924 Through924Caps Through926Caps))) (splitLimits 932 (splitLimits 928 Through928Caps (splitLimits 930 Through930Caps Through932Caps)) (splitLimits 934 Through934Caps (splitLimits 936 Through936Caps Through938Caps)))) (splitLimits 950 (splitLimits 944 (splitLimits 940 Through940Caps (splitLimits 942 Through942Caps Through944Caps)) (splitLimits 946 Through946Caps (splitLimits 948 Through948Caps Through950Caps))) (splitLimits 956 (splitLimits 952 Through952Caps (splitLimits 954 Through954Caps Through956Caps)) (splitLimits 958 Through958Caps (splitLimits 960 Through960Caps Through962Caps)))))

theorem segment : ObservedSegment limits 914 962
    FivePackedReplay.Through916.initial FivePackedReplay.Through962.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through916Segment (ObservedSegment.join Through918Segment Through920Segment)) (ObservedSegment.join Through922Segment (ObservedSegment.join Through924Segment Through926Segment))) (ObservedSegment.join (ObservedSegment.join Through928Segment (ObservedSegment.join Through930Segment Through932Segment)) (ObservedSegment.join Through934Segment (ObservedSegment.join Through936Segment Through938Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through940Segment (ObservedSegment.join Through942Segment Through944Segment)) (ObservedSegment.join Through946Segment (ObservedSegment.join Through948Segment Through950Segment))) (ObservedSegment.join (ObservedSegment.join Through952Segment (ObservedSegment.join Through954Segment Through956Segment)) (ObservedSegment.join Through958Segment (ObservedSegment.join Through960Segment Through962Segment)))))

end FiveObservedChunk962
