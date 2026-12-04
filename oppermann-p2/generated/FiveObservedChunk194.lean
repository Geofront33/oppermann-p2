import OppermannP2.HalfTerminalFiveObservedAssembly
import Through148
import Through150
import Through152
import Through154
import Through156
import Through158
import Through160
import Through162
import Through164
import Through166
import Through168
import Through170
import Through172
import Through174
import Through176
import Through178
import Through180
import Through182
import Through184
import Through186
import Through188
import Through190
import Through192
import Through194
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk194

private noncomputable def Through148Caps : ℕ → Limits
  | 146 => FivePackedReplay.Through148.caps146
  | 147 => FivePackedReplay.Through148.caps147
  | _ => ⟨0, 0⟩

private theorem Through148Agreement (i : ℕ) (lower : 146 ≤ i) (upper : i < 148) :
    FivePackedReplay.Through148.observe i = (Through148Caps i).check := by
  have whereAt : i = 146 ∨ i = 147 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through148Segment : ObservedSegment Through148Caps 146 148 FivePackedReplay.Through148.initial FivePackedReplay.Through148.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through148.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through148.replay Through148Agreement

private noncomputable def Through150Caps : ℕ → Limits
  | 148 => FivePackedReplay.Through150.caps148
  | 149 => FivePackedReplay.Through150.caps149
  | _ => ⟨0, 0⟩

private theorem Through150Agreement (i : ℕ) (lower : 148 ≤ i) (upper : i < 150) :
    FivePackedReplay.Through150.observe i = (Through150Caps i).check := by
  have whereAt : i = 148 ∨ i = 149 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through150Segment : ObservedSegment Through150Caps 148 150 FivePackedReplay.Through150.initial FivePackedReplay.Through150.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through150.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through150.replay Through150Agreement

private noncomputable def Through152Caps : ℕ → Limits
  | 150 => FivePackedReplay.Through152.caps150
  | 151 => FivePackedReplay.Through152.caps151
  | _ => ⟨0, 0⟩

private theorem Through152Agreement (i : ℕ) (lower : 150 ≤ i) (upper : i < 152) :
    FivePackedReplay.Through152.observe i = (Through152Caps i).check := by
  have whereAt : i = 150 ∨ i = 151 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through152Segment : ObservedSegment Through152Caps 150 152 FivePackedReplay.Through152.initial FivePackedReplay.Through152.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through152.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through152.replay Through152Agreement

private noncomputable def Through154Caps : ℕ → Limits
  | 152 => FivePackedReplay.Through154.caps152
  | 153 => FivePackedReplay.Through154.caps153
  | _ => ⟨0, 0⟩

private theorem Through154Agreement (i : ℕ) (lower : 152 ≤ i) (upper : i < 154) :
    FivePackedReplay.Through154.observe i = (Through154Caps i).check := by
  have whereAt : i = 152 ∨ i = 153 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through154Segment : ObservedSegment Through154Caps 152 154 FivePackedReplay.Through154.initial FivePackedReplay.Through154.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through154.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through154.replay Through154Agreement

private noncomputable def Through156Caps : ℕ → Limits
  | 154 => FivePackedReplay.Through156.caps154
  | 155 => FivePackedReplay.Through156.caps155
  | _ => ⟨0, 0⟩

private theorem Through156Agreement (i : ℕ) (lower : 154 ≤ i) (upper : i < 156) :
    FivePackedReplay.Through156.observe i = (Through156Caps i).check := by
  have whereAt : i = 154 ∨ i = 155 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through156Segment : ObservedSegment Through156Caps 154 156 FivePackedReplay.Through156.initial FivePackedReplay.Through156.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through156.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through156.replay Through156Agreement

private noncomputable def Through158Caps : ℕ → Limits
  | 156 => FivePackedReplay.Through158.caps156
  | 157 => FivePackedReplay.Through158.caps157
  | _ => ⟨0, 0⟩

private theorem Through158Agreement (i : ℕ) (lower : 156 ≤ i) (upper : i < 158) :
    FivePackedReplay.Through158.observe i = (Through158Caps i).check := by
  have whereAt : i = 156 ∨ i = 157 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through158Segment : ObservedSegment Through158Caps 156 158 FivePackedReplay.Through158.initial FivePackedReplay.Through158.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through158.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through158.replay Through158Agreement

private noncomputable def Through160Caps : ℕ → Limits
  | 158 => FivePackedReplay.Through160.caps158
  | 159 => FivePackedReplay.Through160.caps159
  | _ => ⟨0, 0⟩

private theorem Through160Agreement (i : ℕ) (lower : 158 ≤ i) (upper : i < 160) :
    FivePackedReplay.Through160.observe i = (Through160Caps i).check := by
  have whereAt : i = 158 ∨ i = 159 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through160Segment : ObservedSegment Through160Caps 158 160 FivePackedReplay.Through160.initial FivePackedReplay.Through160.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through160.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through160.replay Through160Agreement

private noncomputable def Through162Caps : ℕ → Limits
  | 160 => FivePackedReplay.Through162.caps160
  | 161 => FivePackedReplay.Through162.caps161
  | _ => ⟨0, 0⟩

private theorem Through162Agreement (i : ℕ) (lower : 160 ≤ i) (upper : i < 162) :
    FivePackedReplay.Through162.observe i = (Through162Caps i).check := by
  have whereAt : i = 160 ∨ i = 161 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through162Segment : ObservedSegment Through162Caps 160 162 FivePackedReplay.Through162.initial FivePackedReplay.Through162.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through162.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through162.replay Through162Agreement

private noncomputable def Through164Caps : ℕ → Limits
  | 162 => FivePackedReplay.Through164.caps162
  | 163 => FivePackedReplay.Through164.caps163
  | _ => ⟨0, 0⟩

private theorem Through164Agreement (i : ℕ) (lower : 162 ≤ i) (upper : i < 164) :
    FivePackedReplay.Through164.observe i = (Through164Caps i).check := by
  have whereAt : i = 162 ∨ i = 163 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through164Segment : ObservedSegment Through164Caps 162 164 FivePackedReplay.Through164.initial FivePackedReplay.Through164.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through164.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through164.replay Through164Agreement

private noncomputable def Through166Caps : ℕ → Limits
  | 164 => FivePackedReplay.Through166.caps164
  | 165 => FivePackedReplay.Through166.caps165
  | _ => ⟨0, 0⟩

private theorem Through166Agreement (i : ℕ) (lower : 164 ≤ i) (upper : i < 166) :
    FivePackedReplay.Through166.observe i = (Through166Caps i).check := by
  have whereAt : i = 164 ∨ i = 165 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through166Segment : ObservedSegment Through166Caps 164 166 FivePackedReplay.Through166.initial FivePackedReplay.Through166.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through166.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through166.replay Through166Agreement

private noncomputable def Through168Caps : ℕ → Limits
  | 166 => FivePackedReplay.Through168.caps166
  | 167 => FivePackedReplay.Through168.caps167
  | _ => ⟨0, 0⟩

private theorem Through168Agreement (i : ℕ) (lower : 166 ≤ i) (upper : i < 168) :
    FivePackedReplay.Through168.observe i = (Through168Caps i).check := by
  have whereAt : i = 166 ∨ i = 167 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through168Segment : ObservedSegment Through168Caps 166 168 FivePackedReplay.Through168.initial FivePackedReplay.Through168.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through168.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through168.replay Through168Agreement

private noncomputable def Through170Caps : ℕ → Limits
  | 168 => FivePackedReplay.Through170.caps168
  | 169 => FivePackedReplay.Through170.caps169
  | _ => ⟨0, 0⟩

private theorem Through170Agreement (i : ℕ) (lower : 168 ≤ i) (upper : i < 170) :
    FivePackedReplay.Through170.observe i = (Through170Caps i).check := by
  have whereAt : i = 168 ∨ i = 169 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through170Segment : ObservedSegment Through170Caps 168 170 FivePackedReplay.Through170.initial FivePackedReplay.Through170.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through170.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through170.replay Through170Agreement

private noncomputable def Through172Caps : ℕ → Limits
  | 170 => FivePackedReplay.Through172.caps170
  | 171 => FivePackedReplay.Through172.caps171
  | _ => ⟨0, 0⟩

private theorem Through172Agreement (i : ℕ) (lower : 170 ≤ i) (upper : i < 172) :
    FivePackedReplay.Through172.observe i = (Through172Caps i).check := by
  have whereAt : i = 170 ∨ i = 171 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through172Segment : ObservedSegment Through172Caps 170 172 FivePackedReplay.Through172.initial FivePackedReplay.Through172.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through172.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through172.replay Through172Agreement

private noncomputable def Through174Caps : ℕ → Limits
  | 172 => FivePackedReplay.Through174.caps172
  | 173 => FivePackedReplay.Through174.caps173
  | _ => ⟨0, 0⟩

private theorem Through174Agreement (i : ℕ) (lower : 172 ≤ i) (upper : i < 174) :
    FivePackedReplay.Through174.observe i = (Through174Caps i).check := by
  have whereAt : i = 172 ∨ i = 173 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through174Segment : ObservedSegment Through174Caps 172 174 FivePackedReplay.Through174.initial FivePackedReplay.Through174.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through174.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through174.replay Through174Agreement

private noncomputable def Through176Caps : ℕ → Limits
  | 174 => FivePackedReplay.Through176.caps174
  | 175 => FivePackedReplay.Through176.caps175
  | _ => ⟨0, 0⟩

private theorem Through176Agreement (i : ℕ) (lower : 174 ≤ i) (upper : i < 176) :
    FivePackedReplay.Through176.observe i = (Through176Caps i).check := by
  have whereAt : i = 174 ∨ i = 175 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through176Segment : ObservedSegment Through176Caps 174 176 FivePackedReplay.Through176.initial FivePackedReplay.Through176.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through176.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through176.replay Through176Agreement

private noncomputable def Through178Caps : ℕ → Limits
  | 176 => FivePackedReplay.Through178.caps176
  | 177 => FivePackedReplay.Through178.caps177
  | _ => ⟨0, 0⟩

private theorem Through178Agreement (i : ℕ) (lower : 176 ≤ i) (upper : i < 178) :
    FivePackedReplay.Through178.observe i = (Through178Caps i).check := by
  have whereAt : i = 176 ∨ i = 177 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through178Segment : ObservedSegment Through178Caps 176 178 FivePackedReplay.Through178.initial FivePackedReplay.Through178.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through178.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through178.replay Through178Agreement

private noncomputable def Through180Caps : ℕ → Limits
  | 178 => FivePackedReplay.Through180.caps178
  | 179 => FivePackedReplay.Through180.caps179
  | _ => ⟨0, 0⟩

private theorem Through180Agreement (i : ℕ) (lower : 178 ≤ i) (upper : i < 180) :
    FivePackedReplay.Through180.observe i = (Through180Caps i).check := by
  have whereAt : i = 178 ∨ i = 179 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through180Segment : ObservedSegment Through180Caps 178 180 FivePackedReplay.Through180.initial FivePackedReplay.Through180.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through180.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through180.replay Through180Agreement

private noncomputable def Through182Caps : ℕ → Limits
  | 180 => FivePackedReplay.Through182.caps180
  | 181 => FivePackedReplay.Through182.caps181
  | _ => ⟨0, 0⟩

private theorem Through182Agreement (i : ℕ) (lower : 180 ≤ i) (upper : i < 182) :
    FivePackedReplay.Through182.observe i = (Through182Caps i).check := by
  have whereAt : i = 180 ∨ i = 181 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through182Segment : ObservedSegment Through182Caps 180 182 FivePackedReplay.Through182.initial FivePackedReplay.Through182.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through182.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through182.replay Through182Agreement

private noncomputable def Through184Caps : ℕ → Limits
  | 182 => FivePackedReplay.Through184.caps182
  | 183 => FivePackedReplay.Through184.caps183
  | _ => ⟨0, 0⟩

private theorem Through184Agreement (i : ℕ) (lower : 182 ≤ i) (upper : i < 184) :
    FivePackedReplay.Through184.observe i = (Through184Caps i).check := by
  have whereAt : i = 182 ∨ i = 183 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through184Segment : ObservedSegment Through184Caps 182 184 FivePackedReplay.Through184.initial FivePackedReplay.Through184.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through184.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through184.replay Through184Agreement

private noncomputable def Through186Caps : ℕ → Limits
  | 184 => FivePackedReplay.Through186.caps184
  | 185 => FivePackedReplay.Through186.caps185
  | _ => ⟨0, 0⟩

private theorem Through186Agreement (i : ℕ) (lower : 184 ≤ i) (upper : i < 186) :
    FivePackedReplay.Through186.observe i = (Through186Caps i).check := by
  have whereAt : i = 184 ∨ i = 185 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through186Segment : ObservedSegment Through186Caps 184 186 FivePackedReplay.Through186.initial FivePackedReplay.Through186.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through186.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through186.replay Through186Agreement

private noncomputable def Through188Caps : ℕ → Limits
  | 186 => FivePackedReplay.Through188.caps186
  | 187 => FivePackedReplay.Through188.caps187
  | _ => ⟨0, 0⟩

private theorem Through188Agreement (i : ℕ) (lower : 186 ≤ i) (upper : i < 188) :
    FivePackedReplay.Through188.observe i = (Through188Caps i).check := by
  have whereAt : i = 186 ∨ i = 187 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through188Segment : ObservedSegment Through188Caps 186 188 FivePackedReplay.Through188.initial FivePackedReplay.Through188.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through188.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through188.replay Through188Agreement

private noncomputable def Through190Caps : ℕ → Limits
  | 188 => FivePackedReplay.Through190.caps188
  | 189 => FivePackedReplay.Through190.caps189
  | _ => ⟨0, 0⟩

private theorem Through190Agreement (i : ℕ) (lower : 188 ≤ i) (upper : i < 190) :
    FivePackedReplay.Through190.observe i = (Through190Caps i).check := by
  have whereAt : i = 188 ∨ i = 189 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through190Segment : ObservedSegment Through190Caps 188 190 FivePackedReplay.Through190.initial FivePackedReplay.Through190.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through190.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through190.replay Through190Agreement

private noncomputable def Through192Caps : ℕ → Limits
  | 190 => FivePackedReplay.Through192.caps190
  | 191 => FivePackedReplay.Through192.caps191
  | _ => ⟨0, 0⟩

private theorem Through192Agreement (i : ℕ) (lower : 190 ≤ i) (upper : i < 192) :
    FivePackedReplay.Through192.observe i = (Through192Caps i).check := by
  have whereAt : i = 190 ∨ i = 191 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through192Segment : ObservedSegment Through192Caps 190 192 FivePackedReplay.Through192.initial FivePackedReplay.Through192.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through192.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through192.replay Through192Agreement

private noncomputable def Through194Caps : ℕ → Limits
  | 192 => FivePackedReplay.Through194.caps192
  | 193 => FivePackedReplay.Through194.caps193
  | _ => ⟨0, 0⟩

private theorem Through194Agreement (i : ℕ) (lower : 192 ≤ i) (upper : i < 194) :
    FivePackedReplay.Through194.observe i = (Through194Caps i).check := by
  have whereAt : i = 192 ∨ i = 193 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through194Segment : ObservedSegment Through194Caps 192 194 FivePackedReplay.Through194.initial FivePackedReplay.Through194.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through194.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through194.replay Through194Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 170 (splitLimits 158 (splitLimits 152 (splitLimits 148 Through148Caps (splitLimits 150 Through150Caps Through152Caps)) (splitLimits 154 Through154Caps (splitLimits 156 Through156Caps Through158Caps))) (splitLimits 164 (splitLimits 160 Through160Caps (splitLimits 162 Through162Caps Through164Caps)) (splitLimits 166 Through166Caps (splitLimits 168 Through168Caps Through170Caps)))) (splitLimits 182 (splitLimits 176 (splitLimits 172 Through172Caps (splitLimits 174 Through174Caps Through176Caps)) (splitLimits 178 Through178Caps (splitLimits 180 Through180Caps Through182Caps))) (splitLimits 188 (splitLimits 184 Through184Caps (splitLimits 186 Through186Caps Through188Caps)) (splitLimits 190 Through190Caps (splitLimits 192 Through192Caps Through194Caps)))))

theorem segment : ObservedSegment limits 146 194
    FivePackedReplay.Through148.initial FivePackedReplay.Through194.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through148Segment (ObservedSegment.join Through150Segment Through152Segment)) (ObservedSegment.join Through154Segment (ObservedSegment.join Through156Segment Through158Segment))) (ObservedSegment.join (ObservedSegment.join Through160Segment (ObservedSegment.join Through162Segment Through164Segment)) (ObservedSegment.join Through166Segment (ObservedSegment.join Through168Segment Through170Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through172Segment (ObservedSegment.join Through174Segment Through176Segment)) (ObservedSegment.join Through178Segment (ObservedSegment.join Through180Segment Through182Segment))) (ObservedSegment.join (ObservedSegment.join Through184Segment (ObservedSegment.join Through186Segment Through188Segment)) (ObservedSegment.join Through190Segment (ObservedSegment.join Through192Segment Through194Segment)))))

end FiveObservedChunk194
