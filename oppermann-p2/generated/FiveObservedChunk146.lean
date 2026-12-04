import OppermannP2.HalfTerminalFiveObservedAssembly
import Through100
import Through102
import Through104
import Through106
import Through108
import Through110
import Through112
import Through114
import Through116
import Through118
import Through120
import Through122
import Through124
import Through126
import Through128
import Through130
import Through132
import Through134
import Through136
import Through138
import Through140
import Through142
import Through144
import Through146
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk146

private noncomputable def Through100Caps : ℕ → Limits
  | 98 => FivePackedReplay.Through100.caps98
  | 99 => FivePackedReplay.Through100.caps99
  | _ => ⟨0, 0⟩

private theorem Through100Agreement (i : ℕ) (lower : 98 ≤ i) (upper : i < 100) :
    FivePackedReplay.Through100.observe i = (Through100Caps i).check := by
  have whereAt : i = 98 ∨ i = 99 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through100Segment : ObservedSegment Through100Caps 98 100 FivePackedReplay.Through100.initial FivePackedReplay.Through100.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through100.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through100.replay Through100Agreement

private noncomputable def Through102Caps : ℕ → Limits
  | 100 => FivePackedReplay.Through102.caps100
  | 101 => FivePackedReplay.Through102.caps101
  | _ => ⟨0, 0⟩

private theorem Through102Agreement (i : ℕ) (lower : 100 ≤ i) (upper : i < 102) :
    FivePackedReplay.Through102.observe i = (Through102Caps i).check := by
  have whereAt : i = 100 ∨ i = 101 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through102Segment : ObservedSegment Through102Caps 100 102 FivePackedReplay.Through102.initial FivePackedReplay.Through102.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through102.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through102.replay Through102Agreement

private noncomputable def Through104Caps : ℕ → Limits
  | 102 => FivePackedReplay.Through104.caps102
  | 103 => FivePackedReplay.Through104.caps103
  | _ => ⟨0, 0⟩

private theorem Through104Agreement (i : ℕ) (lower : 102 ≤ i) (upper : i < 104) :
    FivePackedReplay.Through104.observe i = (Through104Caps i).check := by
  have whereAt : i = 102 ∨ i = 103 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through104Segment : ObservedSegment Through104Caps 102 104 FivePackedReplay.Through104.initial FivePackedReplay.Through104.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through104.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through104.replay Through104Agreement

private noncomputable def Through106Caps : ℕ → Limits
  | 104 => FivePackedReplay.Through106.caps104
  | 105 => FivePackedReplay.Through106.caps105
  | _ => ⟨0, 0⟩

private theorem Through106Agreement (i : ℕ) (lower : 104 ≤ i) (upper : i < 106) :
    FivePackedReplay.Through106.observe i = (Through106Caps i).check := by
  have whereAt : i = 104 ∨ i = 105 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through106Segment : ObservedSegment Through106Caps 104 106 FivePackedReplay.Through106.initial FivePackedReplay.Through106.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through106.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through106.replay Through106Agreement

private noncomputable def Through108Caps : ℕ → Limits
  | 106 => FivePackedReplay.Through108.caps106
  | 107 => FivePackedReplay.Through108.caps107
  | _ => ⟨0, 0⟩

private theorem Through108Agreement (i : ℕ) (lower : 106 ≤ i) (upper : i < 108) :
    FivePackedReplay.Through108.observe i = (Through108Caps i).check := by
  have whereAt : i = 106 ∨ i = 107 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through108Segment : ObservedSegment Through108Caps 106 108 FivePackedReplay.Through108.initial FivePackedReplay.Through108.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through108.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through108.replay Through108Agreement

private noncomputable def Through110Caps : ℕ → Limits
  | 108 => FivePackedReplay.Through110.caps108
  | 109 => FivePackedReplay.Through110.caps109
  | _ => ⟨0, 0⟩

private theorem Through110Agreement (i : ℕ) (lower : 108 ≤ i) (upper : i < 110) :
    FivePackedReplay.Through110.observe i = (Through110Caps i).check := by
  have whereAt : i = 108 ∨ i = 109 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through110Segment : ObservedSegment Through110Caps 108 110 FivePackedReplay.Through110.initial FivePackedReplay.Through110.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through110.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through110.replay Through110Agreement

private noncomputable def Through112Caps : ℕ → Limits
  | 110 => FivePackedReplay.Through112.caps110
  | 111 => FivePackedReplay.Through112.caps111
  | _ => ⟨0, 0⟩

private theorem Through112Agreement (i : ℕ) (lower : 110 ≤ i) (upper : i < 112) :
    FivePackedReplay.Through112.observe i = (Through112Caps i).check := by
  have whereAt : i = 110 ∨ i = 111 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through112Segment : ObservedSegment Through112Caps 110 112 FivePackedReplay.Through112.initial FivePackedReplay.Through112.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through112.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through112.replay Through112Agreement

private noncomputable def Through114Caps : ℕ → Limits
  | 112 => FivePackedReplay.Through114.caps112
  | 113 => FivePackedReplay.Through114.caps113
  | _ => ⟨0, 0⟩

private theorem Through114Agreement (i : ℕ) (lower : 112 ≤ i) (upper : i < 114) :
    FivePackedReplay.Through114.observe i = (Through114Caps i).check := by
  have whereAt : i = 112 ∨ i = 113 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through114Segment : ObservedSegment Through114Caps 112 114 FivePackedReplay.Through114.initial FivePackedReplay.Through114.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through114.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through114.replay Through114Agreement

private noncomputable def Through116Caps : ℕ → Limits
  | 114 => FivePackedReplay.Through116.caps114
  | 115 => FivePackedReplay.Through116.caps115
  | _ => ⟨0, 0⟩

private theorem Through116Agreement (i : ℕ) (lower : 114 ≤ i) (upper : i < 116) :
    FivePackedReplay.Through116.observe i = (Through116Caps i).check := by
  have whereAt : i = 114 ∨ i = 115 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through116Segment : ObservedSegment Through116Caps 114 116 FivePackedReplay.Through116.initial FivePackedReplay.Through116.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through116.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through116.replay Through116Agreement

private noncomputable def Through118Caps : ℕ → Limits
  | 116 => FivePackedReplay.Through118.caps116
  | 117 => FivePackedReplay.Through118.caps117
  | _ => ⟨0, 0⟩

private theorem Through118Agreement (i : ℕ) (lower : 116 ≤ i) (upper : i < 118) :
    FivePackedReplay.Through118.observe i = (Through118Caps i).check := by
  have whereAt : i = 116 ∨ i = 117 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through118Segment : ObservedSegment Through118Caps 116 118 FivePackedReplay.Through118.initial FivePackedReplay.Through118.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through118.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through118.replay Through118Agreement

private noncomputable def Through120Caps : ℕ → Limits
  | 118 => FivePackedReplay.Through120.caps118
  | 119 => FivePackedReplay.Through120.caps119
  | _ => ⟨0, 0⟩

private theorem Through120Agreement (i : ℕ) (lower : 118 ≤ i) (upper : i < 120) :
    FivePackedReplay.Through120.observe i = (Through120Caps i).check := by
  have whereAt : i = 118 ∨ i = 119 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through120Segment : ObservedSegment Through120Caps 118 120 FivePackedReplay.Through120.initial FivePackedReplay.Through120.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through120.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through120.replay Through120Agreement

private noncomputable def Through122Caps : ℕ → Limits
  | 120 => FivePackedReplay.Through122.caps120
  | 121 => FivePackedReplay.Through122.caps121
  | _ => ⟨0, 0⟩

private theorem Through122Agreement (i : ℕ) (lower : 120 ≤ i) (upper : i < 122) :
    FivePackedReplay.Through122.observe i = (Through122Caps i).check := by
  have whereAt : i = 120 ∨ i = 121 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through122Segment : ObservedSegment Through122Caps 120 122 FivePackedReplay.Through122.initial FivePackedReplay.Through122.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through122.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through122.replay Through122Agreement

private noncomputable def Through124Caps : ℕ → Limits
  | 122 => FivePackedReplay.Through124.caps122
  | 123 => FivePackedReplay.Through124.caps123
  | _ => ⟨0, 0⟩

private theorem Through124Agreement (i : ℕ) (lower : 122 ≤ i) (upper : i < 124) :
    FivePackedReplay.Through124.observe i = (Through124Caps i).check := by
  have whereAt : i = 122 ∨ i = 123 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through124Segment : ObservedSegment Through124Caps 122 124 FivePackedReplay.Through124.initial FivePackedReplay.Through124.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through124.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through124.replay Through124Agreement

private noncomputable def Through126Caps : ℕ → Limits
  | 124 => FivePackedReplay.Through126.caps124
  | 125 => FivePackedReplay.Through126.caps125
  | _ => ⟨0, 0⟩

private theorem Through126Agreement (i : ℕ) (lower : 124 ≤ i) (upper : i < 126) :
    FivePackedReplay.Through126.observe i = (Through126Caps i).check := by
  have whereAt : i = 124 ∨ i = 125 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through126Segment : ObservedSegment Through126Caps 124 126 FivePackedReplay.Through126.initial FivePackedReplay.Through126.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through126.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through126.replay Through126Agreement

private noncomputable def Through128Caps : ℕ → Limits
  | 126 => FivePackedReplay.Through128.caps126
  | 127 => FivePackedReplay.Through128.caps127
  | _ => ⟨0, 0⟩

private theorem Through128Agreement (i : ℕ) (lower : 126 ≤ i) (upper : i < 128) :
    FivePackedReplay.Through128.observe i = (Through128Caps i).check := by
  have whereAt : i = 126 ∨ i = 127 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through128Segment : ObservedSegment Through128Caps 126 128 FivePackedReplay.Through128.initial FivePackedReplay.Through128.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through128.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through128.replay Through128Agreement

private noncomputable def Through130Caps : ℕ → Limits
  | 128 => FivePackedReplay.Through130.caps128
  | 129 => FivePackedReplay.Through130.caps129
  | _ => ⟨0, 0⟩

private theorem Through130Agreement (i : ℕ) (lower : 128 ≤ i) (upper : i < 130) :
    FivePackedReplay.Through130.observe i = (Through130Caps i).check := by
  have whereAt : i = 128 ∨ i = 129 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through130Segment : ObservedSegment Through130Caps 128 130 FivePackedReplay.Through130.initial FivePackedReplay.Through130.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through130.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through130.replay Through130Agreement

private noncomputable def Through132Caps : ℕ → Limits
  | 130 => FivePackedReplay.Through132.caps130
  | 131 => FivePackedReplay.Through132.caps131
  | _ => ⟨0, 0⟩

private theorem Through132Agreement (i : ℕ) (lower : 130 ≤ i) (upper : i < 132) :
    FivePackedReplay.Through132.observe i = (Through132Caps i).check := by
  have whereAt : i = 130 ∨ i = 131 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through132Segment : ObservedSegment Through132Caps 130 132 FivePackedReplay.Through132.initial FivePackedReplay.Through132.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through132.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through132.replay Through132Agreement

private noncomputable def Through134Caps : ℕ → Limits
  | 132 => FivePackedReplay.Through134.caps132
  | 133 => FivePackedReplay.Through134.caps133
  | _ => ⟨0, 0⟩

private theorem Through134Agreement (i : ℕ) (lower : 132 ≤ i) (upper : i < 134) :
    FivePackedReplay.Through134.observe i = (Through134Caps i).check := by
  have whereAt : i = 132 ∨ i = 133 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through134Segment : ObservedSegment Through134Caps 132 134 FivePackedReplay.Through134.initial FivePackedReplay.Through134.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through134.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through134.replay Through134Agreement

private noncomputable def Through136Caps : ℕ → Limits
  | 134 => FivePackedReplay.Through136.caps134
  | 135 => FivePackedReplay.Through136.caps135
  | _ => ⟨0, 0⟩

private theorem Through136Agreement (i : ℕ) (lower : 134 ≤ i) (upper : i < 136) :
    FivePackedReplay.Through136.observe i = (Through136Caps i).check := by
  have whereAt : i = 134 ∨ i = 135 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through136Segment : ObservedSegment Through136Caps 134 136 FivePackedReplay.Through136.initial FivePackedReplay.Through136.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through136.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through136.replay Through136Agreement

private noncomputable def Through138Caps : ℕ → Limits
  | 136 => FivePackedReplay.Through138.caps136
  | 137 => FivePackedReplay.Through138.caps137
  | _ => ⟨0, 0⟩

private theorem Through138Agreement (i : ℕ) (lower : 136 ≤ i) (upper : i < 138) :
    FivePackedReplay.Through138.observe i = (Through138Caps i).check := by
  have whereAt : i = 136 ∨ i = 137 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through138Segment : ObservedSegment Through138Caps 136 138 FivePackedReplay.Through138.initial FivePackedReplay.Through138.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through138.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through138.replay Through138Agreement

private noncomputable def Through140Caps : ℕ → Limits
  | 138 => FivePackedReplay.Through140.caps138
  | 139 => FivePackedReplay.Through140.caps139
  | _ => ⟨0, 0⟩

private theorem Through140Agreement (i : ℕ) (lower : 138 ≤ i) (upper : i < 140) :
    FivePackedReplay.Through140.observe i = (Through140Caps i).check := by
  have whereAt : i = 138 ∨ i = 139 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through140Segment : ObservedSegment Through140Caps 138 140 FivePackedReplay.Through140.initial FivePackedReplay.Through140.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through140.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through140.replay Through140Agreement

private noncomputable def Through142Caps : ℕ → Limits
  | 140 => FivePackedReplay.Through142.caps140
  | 141 => FivePackedReplay.Through142.caps141
  | _ => ⟨0, 0⟩

private theorem Through142Agreement (i : ℕ) (lower : 140 ≤ i) (upper : i < 142) :
    FivePackedReplay.Through142.observe i = (Through142Caps i).check := by
  have whereAt : i = 140 ∨ i = 141 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through142Segment : ObservedSegment Through142Caps 140 142 FivePackedReplay.Through142.initial FivePackedReplay.Through142.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through142.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through142.replay Through142Agreement

private noncomputable def Through144Caps : ℕ → Limits
  | 142 => FivePackedReplay.Through144.caps142
  | 143 => FivePackedReplay.Through144.caps143
  | _ => ⟨0, 0⟩

private theorem Through144Agreement (i : ℕ) (lower : 142 ≤ i) (upper : i < 144) :
    FivePackedReplay.Through144.observe i = (Through144Caps i).check := by
  have whereAt : i = 142 ∨ i = 143 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through144Segment : ObservedSegment Through144Caps 142 144 FivePackedReplay.Through144.initial FivePackedReplay.Through144.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through144.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through144.replay Through144Agreement

private noncomputable def Through146Caps : ℕ → Limits
  | 144 => FivePackedReplay.Through146.caps144
  | 145 => FivePackedReplay.Through146.caps145
  | _ => ⟨0, 0⟩

private theorem Through146Agreement (i : ℕ) (lower : 144 ≤ i) (upper : i < 146) :
    FivePackedReplay.Through146.observe i = (Through146Caps i).check := by
  have whereAt : i = 144 ∨ i = 145 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through146Segment : ObservedSegment Through146Caps 144 146 FivePackedReplay.Through146.initial FivePackedReplay.Through146.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through146.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through146.replay Through146Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 122 (splitLimits 110 (splitLimits 104 (splitLimits 100 Through100Caps (splitLimits 102 Through102Caps Through104Caps)) (splitLimits 106 Through106Caps (splitLimits 108 Through108Caps Through110Caps))) (splitLimits 116 (splitLimits 112 Through112Caps (splitLimits 114 Through114Caps Through116Caps)) (splitLimits 118 Through118Caps (splitLimits 120 Through120Caps Through122Caps)))) (splitLimits 134 (splitLimits 128 (splitLimits 124 Through124Caps (splitLimits 126 Through126Caps Through128Caps)) (splitLimits 130 Through130Caps (splitLimits 132 Through132Caps Through134Caps))) (splitLimits 140 (splitLimits 136 Through136Caps (splitLimits 138 Through138Caps Through140Caps)) (splitLimits 142 Through142Caps (splitLimits 144 Through144Caps Through146Caps)))))

theorem segment : ObservedSegment limits 98 146
    FivePackedReplay.Through100.initial FivePackedReplay.Through146.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through100Segment (ObservedSegment.join Through102Segment Through104Segment)) (ObservedSegment.join Through106Segment (ObservedSegment.join Through108Segment Through110Segment))) (ObservedSegment.join (ObservedSegment.join Through112Segment (ObservedSegment.join Through114Segment Through116Segment)) (ObservedSegment.join Through118Segment (ObservedSegment.join Through120Segment Through122Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through124Segment (ObservedSegment.join Through126Segment Through128Segment)) (ObservedSegment.join Through130Segment (ObservedSegment.join Through132Segment Through134Segment))) (ObservedSegment.join (ObservedSegment.join Through136Segment (ObservedSegment.join Through138Segment Through140Segment)) (ObservedSegment.join Through142Segment (ObservedSegment.join Through144Segment Through146Segment)))))

end FiveObservedChunk146
