import OppermannP2.HalfTerminalFiveObservedAssembly
import Through1000
import Through1002
import Through1004
import Through1006
import Through1008
import Through1010
import Through8
import Through964
import Through966
import Through968
import Through970
import Through972
import Through974
import Through976
import Through978
import Through980
import Through982
import Through984
import Through986
import Through988
import Through990
import Through992
import Through994
import Through996
import Through998

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk1010

private noncomputable def Through964Caps : ℕ → Limits
  | 962 => FivePackedReplay.Through964.caps962
  | 963 => FivePackedReplay.Through964.caps963
  | _ => ⟨0, 0⟩

private theorem Through964Agreement (i : ℕ) (lower : 962 ≤ i) (upper : i < 964) :
    FivePackedReplay.Through964.observe i = (Through964Caps i).check := by
  have whereAt : i = 962 ∨ i = 963 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through964Segment : ObservedSegment Through964Caps 962 964 FivePackedReplay.Through964.initial FivePackedReplay.Through964.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through964.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through964.replay Through964Agreement

private noncomputable def Through966Caps : ℕ → Limits
  | 964 => FivePackedReplay.Through966.caps964
  | 965 => FivePackedReplay.Through966.caps965
  | _ => ⟨0, 0⟩

private theorem Through966Agreement (i : ℕ) (lower : 964 ≤ i) (upper : i < 966) :
    FivePackedReplay.Through966.observe i = (Through966Caps i).check := by
  have whereAt : i = 964 ∨ i = 965 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through966Segment : ObservedSegment Through966Caps 964 966 FivePackedReplay.Through966.initial FivePackedReplay.Through966.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through966.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through966.replay Through966Agreement

private noncomputable def Through968Caps : ℕ → Limits
  | 966 => FivePackedReplay.Through968.caps966
  | 967 => FivePackedReplay.Through968.caps967
  | _ => ⟨0, 0⟩

private theorem Through968Agreement (i : ℕ) (lower : 966 ≤ i) (upper : i < 968) :
    FivePackedReplay.Through968.observe i = (Through968Caps i).check := by
  have whereAt : i = 966 ∨ i = 967 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through968Segment : ObservedSegment Through968Caps 966 968 FivePackedReplay.Through968.initial FivePackedReplay.Through968.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through968.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through968.replay Through968Agreement

private noncomputable def Through970Caps : ℕ → Limits
  | 968 => FivePackedReplay.Through970.caps968
  | 969 => FivePackedReplay.Through970.caps969
  | _ => ⟨0, 0⟩

private theorem Through970Agreement (i : ℕ) (lower : 968 ≤ i) (upper : i < 970) :
    FivePackedReplay.Through970.observe i = (Through970Caps i).check := by
  have whereAt : i = 968 ∨ i = 969 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through970Segment : ObservedSegment Through970Caps 968 970 FivePackedReplay.Through970.initial FivePackedReplay.Through970.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through970.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through970.replay Through970Agreement

private noncomputable def Through972Caps : ℕ → Limits
  | 970 => FivePackedReplay.Through972.caps970
  | 971 => FivePackedReplay.Through972.caps971
  | _ => ⟨0, 0⟩

private theorem Through972Agreement (i : ℕ) (lower : 970 ≤ i) (upper : i < 972) :
    FivePackedReplay.Through972.observe i = (Through972Caps i).check := by
  have whereAt : i = 970 ∨ i = 971 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through972Segment : ObservedSegment Through972Caps 970 972 FivePackedReplay.Through972.initial FivePackedReplay.Through972.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through972.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through972.replay Through972Agreement

private noncomputable def Through974Caps : ℕ → Limits
  | 972 => FivePackedReplay.Through974.caps972
  | 973 => FivePackedReplay.Through974.caps973
  | _ => ⟨0, 0⟩

private theorem Through974Agreement (i : ℕ) (lower : 972 ≤ i) (upper : i < 974) :
    FivePackedReplay.Through974.observe i = (Through974Caps i).check := by
  have whereAt : i = 972 ∨ i = 973 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through974Segment : ObservedSegment Through974Caps 972 974 FivePackedReplay.Through974.initial FivePackedReplay.Through974.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through974.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through974.replay Through974Agreement

private noncomputable def Through976Caps : ℕ → Limits
  | 974 => FivePackedReplay.Through976.caps974
  | 975 => FivePackedReplay.Through976.caps975
  | _ => ⟨0, 0⟩

private theorem Through976Agreement (i : ℕ) (lower : 974 ≤ i) (upper : i < 976) :
    FivePackedReplay.Through976.observe i = (Through976Caps i).check := by
  have whereAt : i = 974 ∨ i = 975 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through976Segment : ObservedSegment Through976Caps 974 976 FivePackedReplay.Through976.initial FivePackedReplay.Through976.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through976.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through976.replay Through976Agreement

private noncomputable def Through978Caps : ℕ → Limits
  | 976 => FivePackedReplay.Through978.caps976
  | 977 => FivePackedReplay.Through978.caps977
  | _ => ⟨0, 0⟩

private theorem Through978Agreement (i : ℕ) (lower : 976 ≤ i) (upper : i < 978) :
    FivePackedReplay.Through978.observe i = (Through978Caps i).check := by
  have whereAt : i = 976 ∨ i = 977 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through978Segment : ObservedSegment Through978Caps 976 978 FivePackedReplay.Through978.initial FivePackedReplay.Through978.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through978.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through978.replay Through978Agreement

private noncomputable def Through980Caps : ℕ → Limits
  | 978 => FivePackedReplay.Through980.caps978
  | 979 => FivePackedReplay.Through980.caps979
  | _ => ⟨0, 0⟩

private theorem Through980Agreement (i : ℕ) (lower : 978 ≤ i) (upper : i < 980) :
    FivePackedReplay.Through980.observe i = (Through980Caps i).check := by
  have whereAt : i = 978 ∨ i = 979 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through980Segment : ObservedSegment Through980Caps 978 980 FivePackedReplay.Through980.initial FivePackedReplay.Through980.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through980.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through980.replay Through980Agreement

private noncomputable def Through982Caps : ℕ → Limits
  | 980 => FivePackedReplay.Through982.caps980
  | 981 => FivePackedReplay.Through982.caps981
  | _ => ⟨0, 0⟩

private theorem Through982Agreement (i : ℕ) (lower : 980 ≤ i) (upper : i < 982) :
    FivePackedReplay.Through982.observe i = (Through982Caps i).check := by
  have whereAt : i = 980 ∨ i = 981 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through982Segment : ObservedSegment Through982Caps 980 982 FivePackedReplay.Through982.initial FivePackedReplay.Through982.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through982.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through982.replay Through982Agreement

private noncomputable def Through984Caps : ℕ → Limits
  | 982 => FivePackedReplay.Through984.caps982
  | 983 => FivePackedReplay.Through984.caps983
  | _ => ⟨0, 0⟩

private theorem Through984Agreement (i : ℕ) (lower : 982 ≤ i) (upper : i < 984) :
    FivePackedReplay.Through984.observe i = (Through984Caps i).check := by
  have whereAt : i = 982 ∨ i = 983 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through984Segment : ObservedSegment Through984Caps 982 984 FivePackedReplay.Through984.initial FivePackedReplay.Through984.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through984.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through984.replay Through984Agreement

private noncomputable def Through986Caps : ℕ → Limits
  | 984 => FivePackedReplay.Through986.caps984
  | 985 => FivePackedReplay.Through986.caps985
  | _ => ⟨0, 0⟩

private theorem Through986Agreement (i : ℕ) (lower : 984 ≤ i) (upper : i < 986) :
    FivePackedReplay.Through986.observe i = (Through986Caps i).check := by
  have whereAt : i = 984 ∨ i = 985 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through986Segment : ObservedSegment Through986Caps 984 986 FivePackedReplay.Through986.initial FivePackedReplay.Through986.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through986.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through986.replay Through986Agreement

private noncomputable def Through988Caps : ℕ → Limits
  | 986 => FivePackedReplay.Through988.caps986
  | 987 => FivePackedReplay.Through988.caps987
  | _ => ⟨0, 0⟩

private theorem Through988Agreement (i : ℕ) (lower : 986 ≤ i) (upper : i < 988) :
    FivePackedReplay.Through988.observe i = (Through988Caps i).check := by
  have whereAt : i = 986 ∨ i = 987 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through988Segment : ObservedSegment Through988Caps 986 988 FivePackedReplay.Through988.initial FivePackedReplay.Through988.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through988.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through988.replay Through988Agreement

private noncomputable def Through990Caps : ℕ → Limits
  | 988 => FivePackedReplay.Through990.caps988
  | 989 => FivePackedReplay.Through990.caps989
  | _ => ⟨0, 0⟩

private theorem Through990Agreement (i : ℕ) (lower : 988 ≤ i) (upper : i < 990) :
    FivePackedReplay.Through990.observe i = (Through990Caps i).check := by
  have whereAt : i = 988 ∨ i = 989 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through990Segment : ObservedSegment Through990Caps 988 990 FivePackedReplay.Through990.initial FivePackedReplay.Through990.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through990.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through990.replay Through990Agreement

private noncomputable def Through992Caps : ℕ → Limits
  | 990 => FivePackedReplay.Through992.caps990
  | 991 => FivePackedReplay.Through992.caps991
  | _ => ⟨0, 0⟩

private theorem Through992Agreement (i : ℕ) (lower : 990 ≤ i) (upper : i < 992) :
    FivePackedReplay.Through992.observe i = (Through992Caps i).check := by
  have whereAt : i = 990 ∨ i = 991 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through992Segment : ObservedSegment Through992Caps 990 992 FivePackedReplay.Through992.initial FivePackedReplay.Through992.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through992.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through992.replay Through992Agreement

private noncomputable def Through994Caps : ℕ → Limits
  | 992 => FivePackedReplay.Through994.caps992
  | 993 => FivePackedReplay.Through994.caps993
  | _ => ⟨0, 0⟩

private theorem Through994Agreement (i : ℕ) (lower : 992 ≤ i) (upper : i < 994) :
    FivePackedReplay.Through994.observe i = (Through994Caps i).check := by
  have whereAt : i = 992 ∨ i = 993 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through994Segment : ObservedSegment Through994Caps 992 994 FivePackedReplay.Through994.initial FivePackedReplay.Through994.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through994.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through994.replay Through994Agreement

private noncomputable def Through996Caps : ℕ → Limits
  | 994 => FivePackedReplay.Through996.caps994
  | 995 => FivePackedReplay.Through996.caps995
  | _ => ⟨0, 0⟩

private theorem Through996Agreement (i : ℕ) (lower : 994 ≤ i) (upper : i < 996) :
    FivePackedReplay.Through996.observe i = (Through996Caps i).check := by
  have whereAt : i = 994 ∨ i = 995 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through996Segment : ObservedSegment Through996Caps 994 996 FivePackedReplay.Through996.initial FivePackedReplay.Through996.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through996.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through996.replay Through996Agreement

private noncomputable def Through998Caps : ℕ → Limits
  | 996 => FivePackedReplay.Through998.caps996
  | 997 => FivePackedReplay.Through998.caps997
  | _ => ⟨0, 0⟩

private theorem Through998Agreement (i : ℕ) (lower : 996 ≤ i) (upper : i < 998) :
    FivePackedReplay.Through998.observe i = (Through998Caps i).check := by
  have whereAt : i = 996 ∨ i = 997 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through998Segment : ObservedSegment Through998Caps 996 998 FivePackedReplay.Through998.initial FivePackedReplay.Through998.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through998.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through998.replay Through998Agreement

private noncomputable def Through1000Caps : ℕ → Limits
  | 998 => FivePackedReplay.Through1000.caps998
  | 999 => FivePackedReplay.Through1000.caps999
  | _ => ⟨0, 0⟩

private theorem Through1000Agreement (i : ℕ) (lower : 998 ≤ i) (upper : i < 1000) :
    FivePackedReplay.Through1000.observe i = (Through1000Caps i).check := by
  have whereAt : i = 998 ∨ i = 999 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1000Segment : ObservedSegment Through1000Caps 998 1000 FivePackedReplay.Through1000.initial FivePackedReplay.Through1000.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1000.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1000.replay Through1000Agreement

private noncomputable def Through1002Caps : ℕ → Limits
  | 1000 => FivePackedReplay.Through1002.caps1000
  | 1001 => FivePackedReplay.Through1002.caps1001
  | _ => ⟨0, 0⟩

private theorem Through1002Agreement (i : ℕ) (lower : 1000 ≤ i) (upper : i < 1002) :
    FivePackedReplay.Through1002.observe i = (Through1002Caps i).check := by
  have whereAt : i = 1000 ∨ i = 1001 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1002Segment : ObservedSegment Through1002Caps 1000 1002 FivePackedReplay.Through1002.initial FivePackedReplay.Through1002.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1002.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1002.replay Through1002Agreement

private noncomputable def Through1004Caps : ℕ → Limits
  | 1002 => FivePackedReplay.Through1004.caps1002
  | 1003 => FivePackedReplay.Through1004.caps1003
  | _ => ⟨0, 0⟩

private theorem Through1004Agreement (i : ℕ) (lower : 1002 ≤ i) (upper : i < 1004) :
    FivePackedReplay.Through1004.observe i = (Through1004Caps i).check := by
  have whereAt : i = 1002 ∨ i = 1003 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1004Segment : ObservedSegment Through1004Caps 1002 1004 FivePackedReplay.Through1004.initial FivePackedReplay.Through1004.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1004.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1004.replay Through1004Agreement

private noncomputable def Through1006Caps : ℕ → Limits
  | 1004 => FivePackedReplay.Through1006.caps1004
  | 1005 => FivePackedReplay.Through1006.caps1005
  | _ => ⟨0, 0⟩

private theorem Through1006Agreement (i : ℕ) (lower : 1004 ≤ i) (upper : i < 1006) :
    FivePackedReplay.Through1006.observe i = (Through1006Caps i).check := by
  have whereAt : i = 1004 ∨ i = 1005 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1006Segment : ObservedSegment Through1006Caps 1004 1006 FivePackedReplay.Through1006.initial FivePackedReplay.Through1006.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1006.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1006.replay Through1006Agreement

private noncomputable def Through1008Caps : ℕ → Limits
  | 1006 => FivePackedReplay.Through1008.caps1006
  | 1007 => FivePackedReplay.Through1008.caps1007
  | _ => ⟨0, 0⟩

private theorem Through1008Agreement (i : ℕ) (lower : 1006 ≤ i) (upper : i < 1008) :
    FivePackedReplay.Through1008.observe i = (Through1008Caps i).check := by
  have whereAt : i = 1006 ∨ i = 1007 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1008Segment : ObservedSegment Through1008Caps 1006 1008 FivePackedReplay.Through1008.initial FivePackedReplay.Through1008.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1008.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1008.replay Through1008Agreement

private noncomputable def Through1010Caps : ℕ → Limits
  | 1008 => FivePackedReplay.Through1010.caps1008
  | 1009 => FivePackedReplay.Through1010.caps1009
  | _ => ⟨0, 0⟩

private theorem Through1010Agreement (i : ℕ) (lower : 1008 ≤ i) (upper : i < 1010) :
    FivePackedReplay.Through1010.observe i = (Through1010Caps i).check := by
  have whereAt : i = 1008 ∨ i = 1009 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through1010Segment : ObservedSegment Through1010Caps 1008 1010 FivePackedReplay.Through1010.initial FivePackedReplay.Through1010.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through1010.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through1010.replay Through1010Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 986 (splitLimits 974 (splitLimits 968 (splitLimits 964 Through964Caps (splitLimits 966 Through966Caps Through968Caps)) (splitLimits 970 Through970Caps (splitLimits 972 Through972Caps Through974Caps))) (splitLimits 980 (splitLimits 976 Through976Caps (splitLimits 978 Through978Caps Through980Caps)) (splitLimits 982 Through982Caps (splitLimits 984 Through984Caps Through986Caps)))) (splitLimits 998 (splitLimits 992 (splitLimits 988 Through988Caps (splitLimits 990 Through990Caps Through992Caps)) (splitLimits 994 Through994Caps (splitLimits 996 Through996Caps Through998Caps))) (splitLimits 1004 (splitLimits 1000 Through1000Caps (splitLimits 1002 Through1002Caps Through1004Caps)) (splitLimits 1006 Through1006Caps (splitLimits 1008 Through1008Caps Through1010Caps)))))

theorem segment : ObservedSegment limits 962 1010
    FivePackedReplay.Through964.initial FivePackedReplay.Through1010.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through964Segment (ObservedSegment.join Through966Segment Through968Segment)) (ObservedSegment.join Through970Segment (ObservedSegment.join Through972Segment Through974Segment))) (ObservedSegment.join (ObservedSegment.join Through976Segment (ObservedSegment.join Through978Segment Through980Segment)) (ObservedSegment.join Through982Segment (ObservedSegment.join Through984Segment Through986Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through988Segment (ObservedSegment.join Through990Segment Through992Segment)) (ObservedSegment.join Through994Segment (ObservedSegment.join Through996Segment Through998Segment))) (ObservedSegment.join (ObservedSegment.join Through1000Segment (ObservedSegment.join Through1002Segment Through1004Segment)) (ObservedSegment.join Through1006Segment (ObservedSegment.join Through1008Segment Through1010Segment)))))

end FiveObservedChunk1010
