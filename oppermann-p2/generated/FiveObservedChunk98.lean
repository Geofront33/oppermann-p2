import OppermannP2.HalfTerminalFiveObservedAssembly
import Through12
import Through16
import Through20
import Through24
import Through28
import Through32
import Through36
import Through40
import Through44
import Through48
import Through52
import Through56
import Through60
import Through64
import Through68
import Through72
import Through76
import Through8
import Through80
import Through84
import Through88
import Through92
import Through96
import Through98

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk98

private noncomputable def Through8Caps : ℕ → Limits
  | 0 => FivePackedReplay.Through8.caps0
  | 1 => FivePackedReplay.Through8.caps1
  | 2 => FivePackedReplay.Through8.caps2
  | 3 => FivePackedReplay.Through8.caps3
  | 4 => FivePackedReplay.Through8.caps4
  | 5 => FivePackedReplay.Through8.caps5
  | 6 => FivePackedReplay.Through8.caps6
  | 7 => FivePackedReplay.Through8.caps7
  | _ => ⟨0, 0⟩

private theorem Through8Agreement (i : ℕ) (lower : 0 ≤ i) (upper : i < 8) :
    FivePackedReplay.Through8.observe i = (Through8Caps i).check := by
  have whereAt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem Through8Segment : ObservedSegment Through8Caps 0 8 FivePackedReplay.Through8.initial FivePackedReplay.Through8.ending :=
  ObservedSegment.of_replay rfl FivePackedReplay.Through8.replay Through8Agreement

private noncomputable def Through12Caps : ℕ → Limits
  | 8 => FivePackedReplay.Through12.caps8
  | 9 => FivePackedReplay.Through12.caps9
  | 10 => FivePackedReplay.Through12.caps10
  | 11 => FivePackedReplay.Through12.caps11
  | _ => ⟨0, 0⟩

private theorem Through12Agreement (i : ℕ) (lower : 8 ≤ i) (upper : i < 12) :
    FivePackedReplay.Through12.observe i = (Through12Caps i).check := by
  have whereAt : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through12Segment : ObservedSegment Through12Caps 8 12 FivePackedReplay.Through12.initial FivePackedReplay.Through12.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through12.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through12.replay Through12Agreement

private noncomputable def Through16Caps : ℕ → Limits
  | 12 => FivePackedReplay.Through16.caps12
  | 13 => FivePackedReplay.Through16.caps13
  | 14 => FivePackedReplay.Through16.caps14
  | 15 => FivePackedReplay.Through16.caps15
  | _ => ⟨0, 0⟩

private theorem Through16Agreement (i : ℕ) (lower : 12 ≤ i) (upper : i < 16) :
    FivePackedReplay.Through16.observe i = (Through16Caps i).check := by
  have whereAt : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through16Segment : ObservedSegment Through16Caps 12 16 FivePackedReplay.Through16.initial FivePackedReplay.Through16.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through16.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through16.replay Through16Agreement

private noncomputable def Through20Caps : ℕ → Limits
  | 16 => FivePackedReplay.Through20.caps16
  | 17 => FivePackedReplay.Through20.caps17
  | 18 => FivePackedReplay.Through20.caps18
  | 19 => FivePackedReplay.Through20.caps19
  | _ => ⟨0, 0⟩

private theorem Through20Agreement (i : ℕ) (lower : 16 ≤ i) (upper : i < 20) :
    FivePackedReplay.Through20.observe i = (Through20Caps i).check := by
  have whereAt : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through20Segment : ObservedSegment Through20Caps 16 20 FivePackedReplay.Through20.initial FivePackedReplay.Through20.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through20.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through20.replay Through20Agreement

private noncomputable def Through24Caps : ℕ → Limits
  | 20 => FivePackedReplay.Through24.caps20
  | 21 => FivePackedReplay.Through24.caps21
  | 22 => FivePackedReplay.Through24.caps22
  | 23 => FivePackedReplay.Through24.caps23
  | _ => ⟨0, 0⟩

private theorem Through24Agreement (i : ℕ) (lower : 20 ≤ i) (upper : i < 24) :
    FivePackedReplay.Through24.observe i = (Through24Caps i).check := by
  have whereAt : i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through24Segment : ObservedSegment Through24Caps 20 24 FivePackedReplay.Through24.initial FivePackedReplay.Through24.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through24.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through24.replay Through24Agreement

private noncomputable def Through28Caps : ℕ → Limits
  | 24 => FivePackedReplay.Through28.caps24
  | 25 => FivePackedReplay.Through28.caps25
  | 26 => FivePackedReplay.Through28.caps26
  | 27 => FivePackedReplay.Through28.caps27
  | _ => ⟨0, 0⟩

private theorem Through28Agreement (i : ℕ) (lower : 24 ≤ i) (upper : i < 28) :
    FivePackedReplay.Through28.observe i = (Through28Caps i).check := by
  have whereAt : i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through28Segment : ObservedSegment Through28Caps 24 28 FivePackedReplay.Through28.initial FivePackedReplay.Through28.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through28.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through28.replay Through28Agreement

private noncomputable def Through32Caps : ℕ → Limits
  | 28 => FivePackedReplay.Through32.caps28
  | 29 => FivePackedReplay.Through32.caps29
  | 30 => FivePackedReplay.Through32.caps30
  | 31 => FivePackedReplay.Through32.caps31
  | _ => ⟨0, 0⟩

private theorem Through32Agreement (i : ℕ) (lower : 28 ≤ i) (upper : i < 32) :
    FivePackedReplay.Through32.observe i = (Through32Caps i).check := by
  have whereAt : i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through32Segment : ObservedSegment Through32Caps 28 32 FivePackedReplay.Through32.initial FivePackedReplay.Through32.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through32.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through32.replay Through32Agreement

private noncomputable def Through36Caps : ℕ → Limits
  | 32 => FivePackedReplay.Through36.caps32
  | 33 => FivePackedReplay.Through36.caps33
  | 34 => FivePackedReplay.Through36.caps34
  | 35 => FivePackedReplay.Through36.caps35
  | _ => ⟨0, 0⟩

private theorem Through36Agreement (i : ℕ) (lower : 32 ≤ i) (upper : i < 36) :
    FivePackedReplay.Through36.observe i = (Through36Caps i).check := by
  have whereAt : i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through36Segment : ObservedSegment Through36Caps 32 36 FivePackedReplay.Through36.initial FivePackedReplay.Through36.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through36.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through36.replay Through36Agreement

private noncomputable def Through40Caps : ℕ → Limits
  | 36 => FivePackedReplay.Through40.caps36
  | 37 => FivePackedReplay.Through40.caps37
  | 38 => FivePackedReplay.Through40.caps38
  | 39 => FivePackedReplay.Through40.caps39
  | _ => ⟨0, 0⟩

private theorem Through40Agreement (i : ℕ) (lower : 36 ≤ i) (upper : i < 40) :
    FivePackedReplay.Through40.observe i = (Through40Caps i).check := by
  have whereAt : i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through40Segment : ObservedSegment Through40Caps 36 40 FivePackedReplay.Through40.initial FivePackedReplay.Through40.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through40.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through40.replay Through40Agreement

private noncomputable def Through44Caps : ℕ → Limits
  | 40 => FivePackedReplay.Through44.caps40
  | 41 => FivePackedReplay.Through44.caps41
  | 42 => FivePackedReplay.Through44.caps42
  | 43 => FivePackedReplay.Through44.caps43
  | _ => ⟨0, 0⟩

private theorem Through44Agreement (i : ℕ) (lower : 40 ≤ i) (upper : i < 44) :
    FivePackedReplay.Through44.observe i = (Through44Caps i).check := by
  have whereAt : i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through44Segment : ObservedSegment Through44Caps 40 44 FivePackedReplay.Through44.initial FivePackedReplay.Through44.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through44.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through44.replay Through44Agreement

private noncomputable def Through48Caps : ℕ → Limits
  | 44 => FivePackedReplay.Through48.caps44
  | 45 => FivePackedReplay.Through48.caps45
  | 46 => FivePackedReplay.Through48.caps46
  | 47 => FivePackedReplay.Through48.caps47
  | _ => ⟨0, 0⟩

private theorem Through48Agreement (i : ℕ) (lower : 44 ≤ i) (upper : i < 48) :
    FivePackedReplay.Through48.observe i = (Through48Caps i).check := by
  have whereAt : i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through48Segment : ObservedSegment Through48Caps 44 48 FivePackedReplay.Through48.initial FivePackedReplay.Through48.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through48.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through48.replay Through48Agreement

private noncomputable def Through52Caps : ℕ → Limits
  | 48 => FivePackedReplay.Through52.caps48
  | 49 => FivePackedReplay.Through52.caps49
  | 50 => FivePackedReplay.Through52.caps50
  | 51 => FivePackedReplay.Through52.caps51
  | _ => ⟨0, 0⟩

private theorem Through52Agreement (i : ℕ) (lower : 48 ≤ i) (upper : i < 52) :
    FivePackedReplay.Through52.observe i = (Through52Caps i).check := by
  have whereAt : i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through52Segment : ObservedSegment Through52Caps 48 52 FivePackedReplay.Through52.initial FivePackedReplay.Through52.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through52.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through52.replay Through52Agreement

private noncomputable def Through56Caps : ℕ → Limits
  | 52 => FivePackedReplay.Through56.caps52
  | 53 => FivePackedReplay.Through56.caps53
  | 54 => FivePackedReplay.Through56.caps54
  | 55 => FivePackedReplay.Through56.caps55
  | _ => ⟨0, 0⟩

private theorem Through56Agreement (i : ℕ) (lower : 52 ≤ i) (upper : i < 56) :
    FivePackedReplay.Through56.observe i = (Through56Caps i).check := by
  have whereAt : i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through56Segment : ObservedSegment Through56Caps 52 56 FivePackedReplay.Through56.initial FivePackedReplay.Through56.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through56.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through56.replay Through56Agreement

private noncomputable def Through60Caps : ℕ → Limits
  | 56 => FivePackedReplay.Through60.caps56
  | 57 => FivePackedReplay.Through60.caps57
  | 58 => FivePackedReplay.Through60.caps58
  | 59 => FivePackedReplay.Through60.caps59
  | _ => ⟨0, 0⟩

private theorem Through60Agreement (i : ℕ) (lower : 56 ≤ i) (upper : i < 60) :
    FivePackedReplay.Through60.observe i = (Through60Caps i).check := by
  have whereAt : i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through60Segment : ObservedSegment Through60Caps 56 60 FivePackedReplay.Through60.initial FivePackedReplay.Through60.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through60.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through60.replay Through60Agreement

private noncomputable def Through64Caps : ℕ → Limits
  | 60 => FivePackedReplay.Through64.caps60
  | 61 => FivePackedReplay.Through64.caps61
  | 62 => FivePackedReplay.Through64.caps62
  | 63 => FivePackedReplay.Through64.caps63
  | _ => ⟨0, 0⟩

private theorem Through64Agreement (i : ℕ) (lower : 60 ≤ i) (upper : i < 64) :
    FivePackedReplay.Through64.observe i = (Through64Caps i).check := by
  have whereAt : i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through64Segment : ObservedSegment Through64Caps 60 64 FivePackedReplay.Through64.initial FivePackedReplay.Through64.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through64.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through64.replay Through64Agreement

private noncomputable def Through68Caps : ℕ → Limits
  | 64 => FivePackedReplay.Through68.caps64
  | 65 => FivePackedReplay.Through68.caps65
  | 66 => FivePackedReplay.Through68.caps66
  | 67 => FivePackedReplay.Through68.caps67
  | _ => ⟨0, 0⟩

private theorem Through68Agreement (i : ℕ) (lower : 64 ≤ i) (upper : i < 68) :
    FivePackedReplay.Through68.observe i = (Through68Caps i).check := by
  have whereAt : i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through68Segment : ObservedSegment Through68Caps 64 68 FivePackedReplay.Through68.initial FivePackedReplay.Through68.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through68.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through68.replay Through68Agreement

private noncomputable def Through72Caps : ℕ → Limits
  | 68 => FivePackedReplay.Through72.caps68
  | 69 => FivePackedReplay.Through72.caps69
  | 70 => FivePackedReplay.Through72.caps70
  | 71 => FivePackedReplay.Through72.caps71
  | _ => ⟨0, 0⟩

private theorem Through72Agreement (i : ℕ) (lower : 68 ≤ i) (upper : i < 72) :
    FivePackedReplay.Through72.observe i = (Through72Caps i).check := by
  have whereAt : i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through72Segment : ObservedSegment Through72Caps 68 72 FivePackedReplay.Through72.initial FivePackedReplay.Through72.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through72.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through72.replay Through72Agreement

private noncomputable def Through76Caps : ℕ → Limits
  | 72 => FivePackedReplay.Through76.caps72
  | 73 => FivePackedReplay.Through76.caps73
  | 74 => FivePackedReplay.Through76.caps74
  | 75 => FivePackedReplay.Through76.caps75
  | _ => ⟨0, 0⟩

private theorem Through76Agreement (i : ℕ) (lower : 72 ≤ i) (upper : i < 76) :
    FivePackedReplay.Through76.observe i = (Through76Caps i).check := by
  have whereAt : i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through76Segment : ObservedSegment Through76Caps 72 76 FivePackedReplay.Through76.initial FivePackedReplay.Through76.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through76.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through76.replay Through76Agreement

private noncomputable def Through80Caps : ℕ → Limits
  | 76 => FivePackedReplay.Through80.caps76
  | 77 => FivePackedReplay.Through80.caps77
  | 78 => FivePackedReplay.Through80.caps78
  | 79 => FivePackedReplay.Through80.caps79
  | _ => ⟨0, 0⟩

private theorem Through80Agreement (i : ℕ) (lower : 76 ≤ i) (upper : i < 80) :
    FivePackedReplay.Through80.observe i = (Through80Caps i).check := by
  have whereAt : i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through80Segment : ObservedSegment Through80Caps 76 80 FivePackedReplay.Through80.initial FivePackedReplay.Through80.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through80.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through80.replay Through80Agreement

private noncomputable def Through84Caps : ℕ → Limits
  | 80 => FivePackedReplay.Through84.caps80
  | 81 => FivePackedReplay.Through84.caps81
  | 82 => FivePackedReplay.Through84.caps82
  | 83 => FivePackedReplay.Through84.caps83
  | _ => ⟨0, 0⟩

private theorem Through84Agreement (i : ℕ) (lower : 80 ≤ i) (upper : i < 84) :
    FivePackedReplay.Through84.observe i = (Through84Caps i).check := by
  have whereAt : i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through84Segment : ObservedSegment Through84Caps 80 84 FivePackedReplay.Through84.initial FivePackedReplay.Through84.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through84.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through84.replay Through84Agreement

private noncomputable def Through88Caps : ℕ → Limits
  | 84 => FivePackedReplay.Through88.caps84
  | 85 => FivePackedReplay.Through88.caps85
  | 86 => FivePackedReplay.Through88.caps86
  | 87 => FivePackedReplay.Through88.caps87
  | _ => ⟨0, 0⟩

private theorem Through88Agreement (i : ℕ) (lower : 84 ≤ i) (upper : i < 88) :
    FivePackedReplay.Through88.observe i = (Through88Caps i).check := by
  have whereAt : i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through88Segment : ObservedSegment Through88Caps 84 88 FivePackedReplay.Through88.initial FivePackedReplay.Through88.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through88.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through88.replay Through88Agreement

private noncomputable def Through92Caps : ℕ → Limits
  | 88 => FivePackedReplay.Through92.caps88
  | 89 => FivePackedReplay.Through92.caps89
  | 90 => FivePackedReplay.Through92.caps90
  | 91 => FivePackedReplay.Through92.caps91
  | _ => ⟨0, 0⟩

private theorem Through92Agreement (i : ℕ) (lower : 88 ≤ i) (upper : i < 92) :
    FivePackedReplay.Through92.observe i = (Through92Caps i).check := by
  have whereAt : i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through92Segment : ObservedSegment Through92Caps 88 92 FivePackedReplay.Through92.initial FivePackedReplay.Through92.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through92.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through92.replay Through92Agreement

private noncomputable def Through96Caps : ℕ → Limits
  | 92 => FivePackedReplay.Through96.caps92
  | 93 => FivePackedReplay.Through96.caps93
  | 94 => FivePackedReplay.Through96.caps94
  | 95 => FivePackedReplay.Through96.caps95
  | _ => ⟨0, 0⟩

private theorem Through96Agreement (i : ℕ) (lower : 92 ≤ i) (upper : i < 96) :
    FivePackedReplay.Through96.observe i = (Through96Caps i).check := by
  have whereAt : i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 := by omega
  rcases whereAt with rfl | rfl | rfl | rfl <;> rfl

private theorem Through96Segment : ObservedSegment Through96Caps 92 96 FivePackedReplay.Through96.initial FivePackedReplay.Through96.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through96.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through96.replay Through96Agreement

private noncomputable def Through98Caps : ℕ → Limits
  | 96 => FivePackedReplay.Through98.caps96
  | 97 => FivePackedReplay.Through98.caps97
  | _ => ⟨0, 0⟩

private theorem Through98Agreement (i : ℕ) (lower : 96 ≤ i) (upper : i < 98) :
    FivePackedReplay.Through98.observe i = (Through98Caps i).check := by
  have whereAt : i = 96 ∨ i = 97 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through98Segment : ObservedSegment Through98Caps 96 98 FivePackedReplay.Through98.initial FivePackedReplay.Through98.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through98.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through98.replay Through98Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 52 (splitLimits 28 (splitLimits 16 (splitLimits 8 Through8Caps (splitLimits 12 Through12Caps Through16Caps)) (splitLimits 20 Through20Caps (splitLimits 24 Through24Caps Through28Caps))) (splitLimits 40 (splitLimits 32 Through32Caps (splitLimits 36 Through36Caps Through40Caps)) (splitLimits 44 Through44Caps (splitLimits 48 Through48Caps Through52Caps)))) (splitLimits 76 (splitLimits 64 (splitLimits 56 Through56Caps (splitLimits 60 Through60Caps Through64Caps)) (splitLimits 68 Through68Caps (splitLimits 72 Through72Caps Through76Caps))) (splitLimits 88 (splitLimits 80 Through80Caps (splitLimits 84 Through84Caps Through88Caps)) (splitLimits 92 Through92Caps (splitLimits 96 Through96Caps Through98Caps)))))

theorem segment : ObservedSegment limits 0 98
    FivePackedReplay.Through8.initial FivePackedReplay.Through98.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through8Segment (ObservedSegment.join Through12Segment Through16Segment)) (ObservedSegment.join Through20Segment (ObservedSegment.join Through24Segment Through28Segment))) (ObservedSegment.join (ObservedSegment.join Through32Segment (ObservedSegment.join Through36Segment Through40Segment)) (ObservedSegment.join Through44Segment (ObservedSegment.join Through48Segment Through52Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through56Segment (ObservedSegment.join Through60Segment Through64Segment)) (ObservedSegment.join Through68Segment (ObservedSegment.join Through72Segment Through76Segment))) (ObservedSegment.join (ObservedSegment.join Through80Segment (ObservedSegment.join Through84Segment Through88Segment)) (ObservedSegment.join Through92Segment (ObservedSegment.join Through96Segment Through98Segment)))))

end FiveObservedChunk98
