import OppermannP2.HalfTerminalFiveObservedAssembly
import Through196
import Through198
import Through200
import Through202
import Through204
import Through206
import Through208
import Through210
import Through212
import Through214
import Through216
import Through218
import Through220
import Through222
import Through224
import Through226
import Through228
import Through230
import Through232
import Through234
import Through236
import Through238
import Through240
import Through242
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk242

private noncomputable def Through196Caps : ℕ → Limits
  | 194 => FivePackedReplay.Through196.caps194
  | 195 => FivePackedReplay.Through196.caps195
  | _ => ⟨0, 0⟩

private theorem Through196Agreement (i : ℕ) (lower : 194 ≤ i) (upper : i < 196) :
    FivePackedReplay.Through196.observe i = (Through196Caps i).check := by
  have whereAt : i = 194 ∨ i = 195 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through196Segment : ObservedSegment Through196Caps 194 196 FivePackedReplay.Through196.initial FivePackedReplay.Through196.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through196.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through196.replay Through196Agreement

private noncomputable def Through198Caps : ℕ → Limits
  | 196 => FivePackedReplay.Through198.caps196
  | 197 => FivePackedReplay.Through198.caps197
  | _ => ⟨0, 0⟩

private theorem Through198Agreement (i : ℕ) (lower : 196 ≤ i) (upper : i < 198) :
    FivePackedReplay.Through198.observe i = (Through198Caps i).check := by
  have whereAt : i = 196 ∨ i = 197 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through198Segment : ObservedSegment Through198Caps 196 198 FivePackedReplay.Through198.initial FivePackedReplay.Through198.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through198.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through198.replay Through198Agreement

private noncomputable def Through200Caps : ℕ → Limits
  | 198 => FivePackedReplay.Through200.caps198
  | 199 => FivePackedReplay.Through200.caps199
  | _ => ⟨0, 0⟩

private theorem Through200Agreement (i : ℕ) (lower : 198 ≤ i) (upper : i < 200) :
    FivePackedReplay.Through200.observe i = (Through200Caps i).check := by
  have whereAt : i = 198 ∨ i = 199 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through200Segment : ObservedSegment Through200Caps 198 200 FivePackedReplay.Through200.initial FivePackedReplay.Through200.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through200.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through200.replay Through200Agreement

private noncomputable def Through202Caps : ℕ → Limits
  | 200 => FivePackedReplay.Through202.caps200
  | 201 => FivePackedReplay.Through202.caps201
  | _ => ⟨0, 0⟩

private theorem Through202Agreement (i : ℕ) (lower : 200 ≤ i) (upper : i < 202) :
    FivePackedReplay.Through202.observe i = (Through202Caps i).check := by
  have whereAt : i = 200 ∨ i = 201 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through202Segment : ObservedSegment Through202Caps 200 202 FivePackedReplay.Through202.initial FivePackedReplay.Through202.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through202.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through202.replay Through202Agreement

private noncomputable def Through204Caps : ℕ → Limits
  | 202 => FivePackedReplay.Through204.caps202
  | 203 => FivePackedReplay.Through204.caps203
  | _ => ⟨0, 0⟩

private theorem Through204Agreement (i : ℕ) (lower : 202 ≤ i) (upper : i < 204) :
    FivePackedReplay.Through204.observe i = (Through204Caps i).check := by
  have whereAt : i = 202 ∨ i = 203 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through204Segment : ObservedSegment Through204Caps 202 204 FivePackedReplay.Through204.initial FivePackedReplay.Through204.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through204.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through204.replay Through204Agreement

private noncomputable def Through206Caps : ℕ → Limits
  | 204 => FivePackedReplay.Through206.caps204
  | 205 => FivePackedReplay.Through206.caps205
  | _ => ⟨0, 0⟩

private theorem Through206Agreement (i : ℕ) (lower : 204 ≤ i) (upper : i < 206) :
    FivePackedReplay.Through206.observe i = (Through206Caps i).check := by
  have whereAt : i = 204 ∨ i = 205 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through206Segment : ObservedSegment Through206Caps 204 206 FivePackedReplay.Through206.initial FivePackedReplay.Through206.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through206.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through206.replay Through206Agreement

private noncomputable def Through208Caps : ℕ → Limits
  | 206 => FivePackedReplay.Through208.caps206
  | 207 => FivePackedReplay.Through208.caps207
  | _ => ⟨0, 0⟩

private theorem Through208Agreement (i : ℕ) (lower : 206 ≤ i) (upper : i < 208) :
    FivePackedReplay.Through208.observe i = (Through208Caps i).check := by
  have whereAt : i = 206 ∨ i = 207 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through208Segment : ObservedSegment Through208Caps 206 208 FivePackedReplay.Through208.initial FivePackedReplay.Through208.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through208.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through208.replay Through208Agreement

private noncomputable def Through210Caps : ℕ → Limits
  | 208 => FivePackedReplay.Through210.caps208
  | 209 => FivePackedReplay.Through210.caps209
  | _ => ⟨0, 0⟩

private theorem Through210Agreement (i : ℕ) (lower : 208 ≤ i) (upper : i < 210) :
    FivePackedReplay.Through210.observe i = (Through210Caps i).check := by
  have whereAt : i = 208 ∨ i = 209 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through210Segment : ObservedSegment Through210Caps 208 210 FivePackedReplay.Through210.initial FivePackedReplay.Through210.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through210.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through210.replay Through210Agreement

private noncomputable def Through212Caps : ℕ → Limits
  | 210 => FivePackedReplay.Through212.caps210
  | 211 => FivePackedReplay.Through212.caps211
  | _ => ⟨0, 0⟩

private theorem Through212Agreement (i : ℕ) (lower : 210 ≤ i) (upper : i < 212) :
    FivePackedReplay.Through212.observe i = (Through212Caps i).check := by
  have whereAt : i = 210 ∨ i = 211 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through212Segment : ObservedSegment Through212Caps 210 212 FivePackedReplay.Through212.initial FivePackedReplay.Through212.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through212.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through212.replay Through212Agreement

private noncomputable def Through214Caps : ℕ → Limits
  | 212 => FivePackedReplay.Through214.caps212
  | 213 => FivePackedReplay.Through214.caps213
  | _ => ⟨0, 0⟩

private theorem Through214Agreement (i : ℕ) (lower : 212 ≤ i) (upper : i < 214) :
    FivePackedReplay.Through214.observe i = (Through214Caps i).check := by
  have whereAt : i = 212 ∨ i = 213 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through214Segment : ObservedSegment Through214Caps 212 214 FivePackedReplay.Through214.initial FivePackedReplay.Through214.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through214.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through214.replay Through214Agreement

private noncomputable def Through216Caps : ℕ → Limits
  | 214 => FivePackedReplay.Through216.caps214
  | 215 => FivePackedReplay.Through216.caps215
  | _ => ⟨0, 0⟩

private theorem Through216Agreement (i : ℕ) (lower : 214 ≤ i) (upper : i < 216) :
    FivePackedReplay.Through216.observe i = (Through216Caps i).check := by
  have whereAt : i = 214 ∨ i = 215 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through216Segment : ObservedSegment Through216Caps 214 216 FivePackedReplay.Through216.initial FivePackedReplay.Through216.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through216.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through216.replay Through216Agreement

private noncomputable def Through218Caps : ℕ → Limits
  | 216 => FivePackedReplay.Through218.caps216
  | 217 => FivePackedReplay.Through218.caps217
  | _ => ⟨0, 0⟩

private theorem Through218Agreement (i : ℕ) (lower : 216 ≤ i) (upper : i < 218) :
    FivePackedReplay.Through218.observe i = (Through218Caps i).check := by
  have whereAt : i = 216 ∨ i = 217 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through218Segment : ObservedSegment Through218Caps 216 218 FivePackedReplay.Through218.initial FivePackedReplay.Through218.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through218.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through218.replay Through218Agreement

private noncomputable def Through220Caps : ℕ → Limits
  | 218 => FivePackedReplay.Through220.caps218
  | 219 => FivePackedReplay.Through220.caps219
  | _ => ⟨0, 0⟩

private theorem Through220Agreement (i : ℕ) (lower : 218 ≤ i) (upper : i < 220) :
    FivePackedReplay.Through220.observe i = (Through220Caps i).check := by
  have whereAt : i = 218 ∨ i = 219 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through220Segment : ObservedSegment Through220Caps 218 220 FivePackedReplay.Through220.initial FivePackedReplay.Through220.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through220.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through220.replay Through220Agreement

private noncomputable def Through222Caps : ℕ → Limits
  | 220 => FivePackedReplay.Through222.caps220
  | 221 => FivePackedReplay.Through222.caps221
  | _ => ⟨0, 0⟩

private theorem Through222Agreement (i : ℕ) (lower : 220 ≤ i) (upper : i < 222) :
    FivePackedReplay.Through222.observe i = (Through222Caps i).check := by
  have whereAt : i = 220 ∨ i = 221 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through222Segment : ObservedSegment Through222Caps 220 222 FivePackedReplay.Through222.initial FivePackedReplay.Through222.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through222.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through222.replay Through222Agreement

private noncomputable def Through224Caps : ℕ → Limits
  | 222 => FivePackedReplay.Through224.caps222
  | 223 => FivePackedReplay.Through224.caps223
  | _ => ⟨0, 0⟩

private theorem Through224Agreement (i : ℕ) (lower : 222 ≤ i) (upper : i < 224) :
    FivePackedReplay.Through224.observe i = (Through224Caps i).check := by
  have whereAt : i = 222 ∨ i = 223 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through224Segment : ObservedSegment Through224Caps 222 224 FivePackedReplay.Through224.initial FivePackedReplay.Through224.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through224.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through224.replay Through224Agreement

private noncomputable def Through226Caps : ℕ → Limits
  | 224 => FivePackedReplay.Through226.caps224
  | 225 => FivePackedReplay.Through226.caps225
  | _ => ⟨0, 0⟩

private theorem Through226Agreement (i : ℕ) (lower : 224 ≤ i) (upper : i < 226) :
    FivePackedReplay.Through226.observe i = (Through226Caps i).check := by
  have whereAt : i = 224 ∨ i = 225 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through226Segment : ObservedSegment Through226Caps 224 226 FivePackedReplay.Through226.initial FivePackedReplay.Through226.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through226.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through226.replay Through226Agreement

private noncomputable def Through228Caps : ℕ → Limits
  | 226 => FivePackedReplay.Through228.caps226
  | 227 => FivePackedReplay.Through228.caps227
  | _ => ⟨0, 0⟩

private theorem Through228Agreement (i : ℕ) (lower : 226 ≤ i) (upper : i < 228) :
    FivePackedReplay.Through228.observe i = (Through228Caps i).check := by
  have whereAt : i = 226 ∨ i = 227 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through228Segment : ObservedSegment Through228Caps 226 228 FivePackedReplay.Through228.initial FivePackedReplay.Through228.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through228.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through228.replay Through228Agreement

private noncomputable def Through230Caps : ℕ → Limits
  | 228 => FivePackedReplay.Through230.caps228
  | 229 => FivePackedReplay.Through230.caps229
  | _ => ⟨0, 0⟩

private theorem Through230Agreement (i : ℕ) (lower : 228 ≤ i) (upper : i < 230) :
    FivePackedReplay.Through230.observe i = (Through230Caps i).check := by
  have whereAt : i = 228 ∨ i = 229 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through230Segment : ObservedSegment Through230Caps 228 230 FivePackedReplay.Through230.initial FivePackedReplay.Through230.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through230.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through230.replay Through230Agreement

private noncomputable def Through232Caps : ℕ → Limits
  | 230 => FivePackedReplay.Through232.caps230
  | 231 => FivePackedReplay.Through232.caps231
  | _ => ⟨0, 0⟩

private theorem Through232Agreement (i : ℕ) (lower : 230 ≤ i) (upper : i < 232) :
    FivePackedReplay.Through232.observe i = (Through232Caps i).check := by
  have whereAt : i = 230 ∨ i = 231 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through232Segment : ObservedSegment Through232Caps 230 232 FivePackedReplay.Through232.initial FivePackedReplay.Through232.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through232.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through232.replay Through232Agreement

private noncomputable def Through234Caps : ℕ → Limits
  | 232 => FivePackedReplay.Through234.caps232
  | 233 => FivePackedReplay.Through234.caps233
  | _ => ⟨0, 0⟩

private theorem Through234Agreement (i : ℕ) (lower : 232 ≤ i) (upper : i < 234) :
    FivePackedReplay.Through234.observe i = (Through234Caps i).check := by
  have whereAt : i = 232 ∨ i = 233 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through234Segment : ObservedSegment Through234Caps 232 234 FivePackedReplay.Through234.initial FivePackedReplay.Through234.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through234.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through234.replay Through234Agreement

private noncomputable def Through236Caps : ℕ → Limits
  | 234 => FivePackedReplay.Through236.caps234
  | 235 => FivePackedReplay.Through236.caps235
  | _ => ⟨0, 0⟩

private theorem Through236Agreement (i : ℕ) (lower : 234 ≤ i) (upper : i < 236) :
    FivePackedReplay.Through236.observe i = (Through236Caps i).check := by
  have whereAt : i = 234 ∨ i = 235 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through236Segment : ObservedSegment Through236Caps 234 236 FivePackedReplay.Through236.initial FivePackedReplay.Through236.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through236.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through236.replay Through236Agreement

private noncomputable def Through238Caps : ℕ → Limits
  | 236 => FivePackedReplay.Through238.caps236
  | 237 => FivePackedReplay.Through238.caps237
  | _ => ⟨0, 0⟩

private theorem Through238Agreement (i : ℕ) (lower : 236 ≤ i) (upper : i < 238) :
    FivePackedReplay.Through238.observe i = (Through238Caps i).check := by
  have whereAt : i = 236 ∨ i = 237 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through238Segment : ObservedSegment Through238Caps 236 238 FivePackedReplay.Through238.initial FivePackedReplay.Through238.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through238.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through238.replay Through238Agreement

private noncomputable def Through240Caps : ℕ → Limits
  | 238 => FivePackedReplay.Through240.caps238
  | 239 => FivePackedReplay.Through240.caps239
  | _ => ⟨0, 0⟩

private theorem Through240Agreement (i : ℕ) (lower : 238 ≤ i) (upper : i < 240) :
    FivePackedReplay.Through240.observe i = (Through240Caps i).check := by
  have whereAt : i = 238 ∨ i = 239 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through240Segment : ObservedSegment Through240Caps 238 240 FivePackedReplay.Through240.initial FivePackedReplay.Through240.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through240.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through240.replay Through240Agreement

private noncomputable def Through242Caps : ℕ → Limits
  | 240 => FivePackedReplay.Through242.caps240
  | 241 => FivePackedReplay.Through242.caps241
  | _ => ⟨0, 0⟩

private theorem Through242Agreement (i : ℕ) (lower : 240 ≤ i) (upper : i < 242) :
    FivePackedReplay.Through242.observe i = (Through242Caps i).check := by
  have whereAt : i = 240 ∨ i = 241 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through242Segment : ObservedSegment Through242Caps 240 242 FivePackedReplay.Through242.initial FivePackedReplay.Through242.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through242.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through242.replay Through242Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 218 (splitLimits 206 (splitLimits 200 (splitLimits 196 Through196Caps (splitLimits 198 Through198Caps Through200Caps)) (splitLimits 202 Through202Caps (splitLimits 204 Through204Caps Through206Caps))) (splitLimits 212 (splitLimits 208 Through208Caps (splitLimits 210 Through210Caps Through212Caps)) (splitLimits 214 Through214Caps (splitLimits 216 Through216Caps Through218Caps)))) (splitLimits 230 (splitLimits 224 (splitLimits 220 Through220Caps (splitLimits 222 Through222Caps Through224Caps)) (splitLimits 226 Through226Caps (splitLimits 228 Through228Caps Through230Caps))) (splitLimits 236 (splitLimits 232 Through232Caps (splitLimits 234 Through234Caps Through236Caps)) (splitLimits 238 Through238Caps (splitLimits 240 Through240Caps Through242Caps)))))

theorem segment : ObservedSegment limits 194 242
    FivePackedReplay.Through196.initial FivePackedReplay.Through242.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through196Segment (ObservedSegment.join Through198Segment Through200Segment)) (ObservedSegment.join Through202Segment (ObservedSegment.join Through204Segment Through206Segment))) (ObservedSegment.join (ObservedSegment.join Through208Segment (ObservedSegment.join Through210Segment Through212Segment)) (ObservedSegment.join Through214Segment (ObservedSegment.join Through216Segment Through218Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through220Segment (ObservedSegment.join Through222Segment Through224Segment)) (ObservedSegment.join Through226Segment (ObservedSegment.join Through228Segment Through230Segment))) (ObservedSegment.join (ObservedSegment.join Through232Segment (ObservedSegment.join Through234Segment Through236Segment)) (ObservedSegment.join Through238Segment (ObservedSegment.join Through240Segment Through242Segment)))))

end FiveObservedChunk242
