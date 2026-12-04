import OppermannP2.HalfTerminalFiveObservedAssembly
import Through2212
import Through2214
import Through2216
import Through2218
import Through2220
import Through2222
import Through2224
import Through2226
import Through2228
import Through2230
import Through2232
import Through2234
import Through2236
import Through2238
import Through2240
import Through2242
import Through2244
import Through2246
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk2246

private noncomputable def Through2212Caps : ℕ → Limits
  | 2210 => FivePackedReplay.Through2212.caps2210
  | 2211 => FivePackedReplay.Through2212.caps2211
  | _ => ⟨0, 0⟩

private theorem Through2212Agreement (i : ℕ) (lower : 2210 ≤ i) (upper : i < 2212) :
    FivePackedReplay.Through2212.observe i = (Through2212Caps i).check := by
  have whereAt : i = 2210 ∨ i = 2211 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2212Segment : ObservedSegment Through2212Caps 2210 2212 FivePackedReplay.Through2212.initial FivePackedReplay.Through2212.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2212.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2212.replay Through2212Agreement

private noncomputable def Through2214Caps : ℕ → Limits
  | 2212 => FivePackedReplay.Through2214.caps2212
  | 2213 => FivePackedReplay.Through2214.caps2213
  | _ => ⟨0, 0⟩

private theorem Through2214Agreement (i : ℕ) (lower : 2212 ≤ i) (upper : i < 2214) :
    FivePackedReplay.Through2214.observe i = (Through2214Caps i).check := by
  have whereAt : i = 2212 ∨ i = 2213 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2214Segment : ObservedSegment Through2214Caps 2212 2214 FivePackedReplay.Through2214.initial FivePackedReplay.Through2214.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2214.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2214.replay Through2214Agreement

private noncomputable def Through2216Caps : ℕ → Limits
  | 2214 => FivePackedReplay.Through2216.caps2214
  | 2215 => FivePackedReplay.Through2216.caps2215
  | _ => ⟨0, 0⟩

private theorem Through2216Agreement (i : ℕ) (lower : 2214 ≤ i) (upper : i < 2216) :
    FivePackedReplay.Through2216.observe i = (Through2216Caps i).check := by
  have whereAt : i = 2214 ∨ i = 2215 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2216Segment : ObservedSegment Through2216Caps 2214 2216 FivePackedReplay.Through2216.initial FivePackedReplay.Through2216.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2216.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2216.replay Through2216Agreement

private noncomputable def Through2218Caps : ℕ → Limits
  | 2216 => FivePackedReplay.Through2218.caps2216
  | 2217 => FivePackedReplay.Through2218.caps2217
  | _ => ⟨0, 0⟩

private theorem Through2218Agreement (i : ℕ) (lower : 2216 ≤ i) (upper : i < 2218) :
    FivePackedReplay.Through2218.observe i = (Through2218Caps i).check := by
  have whereAt : i = 2216 ∨ i = 2217 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2218Segment : ObservedSegment Through2218Caps 2216 2218 FivePackedReplay.Through2218.initial FivePackedReplay.Through2218.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2218.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2218.replay Through2218Agreement

private noncomputable def Through2220Caps : ℕ → Limits
  | 2218 => FivePackedReplay.Through2220.caps2218
  | 2219 => FivePackedReplay.Through2220.caps2219
  | _ => ⟨0, 0⟩

private theorem Through2220Agreement (i : ℕ) (lower : 2218 ≤ i) (upper : i < 2220) :
    FivePackedReplay.Through2220.observe i = (Through2220Caps i).check := by
  have whereAt : i = 2218 ∨ i = 2219 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2220Segment : ObservedSegment Through2220Caps 2218 2220 FivePackedReplay.Through2220.initial FivePackedReplay.Through2220.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2220.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2220.replay Through2220Agreement

private noncomputable def Through2222Caps : ℕ → Limits
  | 2220 => FivePackedReplay.Through2222.caps2220
  | 2221 => FivePackedReplay.Through2222.caps2221
  | _ => ⟨0, 0⟩

private theorem Through2222Agreement (i : ℕ) (lower : 2220 ≤ i) (upper : i < 2222) :
    FivePackedReplay.Through2222.observe i = (Through2222Caps i).check := by
  have whereAt : i = 2220 ∨ i = 2221 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2222Segment : ObservedSegment Through2222Caps 2220 2222 FivePackedReplay.Through2222.initial FivePackedReplay.Through2222.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2222.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2222.replay Through2222Agreement

private noncomputable def Through2224Caps : ℕ → Limits
  | 2222 => FivePackedReplay.Through2224.caps2222
  | 2223 => FivePackedReplay.Through2224.caps2223
  | _ => ⟨0, 0⟩

private theorem Through2224Agreement (i : ℕ) (lower : 2222 ≤ i) (upper : i < 2224) :
    FivePackedReplay.Through2224.observe i = (Through2224Caps i).check := by
  have whereAt : i = 2222 ∨ i = 2223 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2224Segment : ObservedSegment Through2224Caps 2222 2224 FivePackedReplay.Through2224.initial FivePackedReplay.Through2224.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2224.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2224.replay Through2224Agreement

private noncomputable def Through2226Caps : ℕ → Limits
  | 2224 => FivePackedReplay.Through2226.caps2224
  | 2225 => FivePackedReplay.Through2226.caps2225
  | _ => ⟨0, 0⟩

private theorem Through2226Agreement (i : ℕ) (lower : 2224 ≤ i) (upper : i < 2226) :
    FivePackedReplay.Through2226.observe i = (Through2226Caps i).check := by
  have whereAt : i = 2224 ∨ i = 2225 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2226Segment : ObservedSegment Through2226Caps 2224 2226 FivePackedReplay.Through2226.initial FivePackedReplay.Through2226.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2226.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2226.replay Through2226Agreement

private noncomputable def Through2228Caps : ℕ → Limits
  | 2226 => FivePackedReplay.Through2228.caps2226
  | 2227 => FivePackedReplay.Through2228.caps2227
  | _ => ⟨0, 0⟩

private theorem Through2228Agreement (i : ℕ) (lower : 2226 ≤ i) (upper : i < 2228) :
    FivePackedReplay.Through2228.observe i = (Through2228Caps i).check := by
  have whereAt : i = 2226 ∨ i = 2227 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2228Segment : ObservedSegment Through2228Caps 2226 2228 FivePackedReplay.Through2228.initial FivePackedReplay.Through2228.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2228.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2228.replay Through2228Agreement

private noncomputable def Through2230Caps : ℕ → Limits
  | 2228 => FivePackedReplay.Through2230.caps2228
  | 2229 => FivePackedReplay.Through2230.caps2229
  | _ => ⟨0, 0⟩

private theorem Through2230Agreement (i : ℕ) (lower : 2228 ≤ i) (upper : i < 2230) :
    FivePackedReplay.Through2230.observe i = (Through2230Caps i).check := by
  have whereAt : i = 2228 ∨ i = 2229 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2230Segment : ObservedSegment Through2230Caps 2228 2230 FivePackedReplay.Through2230.initial FivePackedReplay.Through2230.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2230.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2230.replay Through2230Agreement

private noncomputable def Through2232Caps : ℕ → Limits
  | 2230 => FivePackedReplay.Through2232.caps2230
  | 2231 => FivePackedReplay.Through2232.caps2231
  | _ => ⟨0, 0⟩

private theorem Through2232Agreement (i : ℕ) (lower : 2230 ≤ i) (upper : i < 2232) :
    FivePackedReplay.Through2232.observe i = (Through2232Caps i).check := by
  have whereAt : i = 2230 ∨ i = 2231 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2232Segment : ObservedSegment Through2232Caps 2230 2232 FivePackedReplay.Through2232.initial FivePackedReplay.Through2232.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2232.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2232.replay Through2232Agreement

private noncomputable def Through2234Caps : ℕ → Limits
  | 2232 => FivePackedReplay.Through2234.caps2232
  | 2233 => FivePackedReplay.Through2234.caps2233
  | _ => ⟨0, 0⟩

private theorem Through2234Agreement (i : ℕ) (lower : 2232 ≤ i) (upper : i < 2234) :
    FivePackedReplay.Through2234.observe i = (Through2234Caps i).check := by
  have whereAt : i = 2232 ∨ i = 2233 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2234Segment : ObservedSegment Through2234Caps 2232 2234 FivePackedReplay.Through2234.initial FivePackedReplay.Through2234.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2234.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2234.replay Through2234Agreement

private noncomputable def Through2236Caps : ℕ → Limits
  | 2234 => FivePackedReplay.Through2236.caps2234
  | 2235 => FivePackedReplay.Through2236.caps2235
  | _ => ⟨0, 0⟩

private theorem Through2236Agreement (i : ℕ) (lower : 2234 ≤ i) (upper : i < 2236) :
    FivePackedReplay.Through2236.observe i = (Through2236Caps i).check := by
  have whereAt : i = 2234 ∨ i = 2235 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2236Segment : ObservedSegment Through2236Caps 2234 2236 FivePackedReplay.Through2236.initial FivePackedReplay.Through2236.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2236.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2236.replay Through2236Agreement

private noncomputable def Through2238Caps : ℕ → Limits
  | 2236 => FivePackedReplay.Through2238.caps2236
  | 2237 => FivePackedReplay.Through2238.caps2237
  | _ => ⟨0, 0⟩

private theorem Through2238Agreement (i : ℕ) (lower : 2236 ≤ i) (upper : i < 2238) :
    FivePackedReplay.Through2238.observe i = (Through2238Caps i).check := by
  have whereAt : i = 2236 ∨ i = 2237 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2238Segment : ObservedSegment Through2238Caps 2236 2238 FivePackedReplay.Through2238.initial FivePackedReplay.Through2238.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2238.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2238.replay Through2238Agreement

private noncomputable def Through2240Caps : ℕ → Limits
  | 2238 => FivePackedReplay.Through2240.caps2238
  | 2239 => FivePackedReplay.Through2240.caps2239
  | _ => ⟨0, 0⟩

private theorem Through2240Agreement (i : ℕ) (lower : 2238 ≤ i) (upper : i < 2240) :
    FivePackedReplay.Through2240.observe i = (Through2240Caps i).check := by
  have whereAt : i = 2238 ∨ i = 2239 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2240Segment : ObservedSegment Through2240Caps 2238 2240 FivePackedReplay.Through2240.initial FivePackedReplay.Through2240.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2240.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2240.replay Through2240Agreement

private noncomputable def Through2242Caps : ℕ → Limits
  | 2240 => FivePackedReplay.Through2242.caps2240
  | 2241 => FivePackedReplay.Through2242.caps2241
  | _ => ⟨0, 0⟩

private theorem Through2242Agreement (i : ℕ) (lower : 2240 ≤ i) (upper : i < 2242) :
    FivePackedReplay.Through2242.observe i = (Through2242Caps i).check := by
  have whereAt : i = 2240 ∨ i = 2241 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2242Segment : ObservedSegment Through2242Caps 2240 2242 FivePackedReplay.Through2242.initial FivePackedReplay.Through2242.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2242.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2242.replay Through2242Agreement

private noncomputable def Through2244Caps : ℕ → Limits
  | 2242 => FivePackedReplay.Through2244.caps2242
  | 2243 => FivePackedReplay.Through2244.caps2243
  | _ => ⟨0, 0⟩

private theorem Through2244Agreement (i : ℕ) (lower : 2242 ≤ i) (upper : i < 2244) :
    FivePackedReplay.Through2244.observe i = (Through2244Caps i).check := by
  have whereAt : i = 2242 ∨ i = 2243 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2244Segment : ObservedSegment Through2244Caps 2242 2244 FivePackedReplay.Through2244.initial FivePackedReplay.Through2244.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2244.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2244.replay Through2244Agreement

private noncomputable def Through2246Caps : ℕ → Limits
  | 2244 => FivePackedReplay.Through2246.caps2244
  | 2245 => FivePackedReplay.Through2246.caps2245
  | _ => ⟨0, 0⟩

private theorem Through2246Agreement (i : ℕ) (lower : 2244 ≤ i) (upper : i < 2246) :
    FivePackedReplay.Through2246.observe i = (Through2246Caps i).check := by
  have whereAt : i = 2244 ∨ i = 2245 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2246Segment : ObservedSegment Through2246Caps 2244 2246 FivePackedReplay.Through2246.initial FivePackedReplay.Through2246.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2246.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2246.replay Through2246Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 2228 (splitLimits 2218 (splitLimits 2214 (splitLimits 2212 Through2212Caps Through2214Caps) (splitLimits 2216 Through2216Caps Through2218Caps)) (splitLimits 2222 (splitLimits 2220 Through2220Caps Through2222Caps) (splitLimits 2224 Through2224Caps (splitLimits 2226 Through2226Caps Through2228Caps)))) (splitLimits 2236 (splitLimits 2232 (splitLimits 2230 Through2230Caps Through2232Caps) (splitLimits 2234 Through2234Caps Through2236Caps)) (splitLimits 2240 (splitLimits 2238 Through2238Caps Through2240Caps) (splitLimits 2242 Through2242Caps (splitLimits 2244 Through2244Caps Through2246Caps)))))

theorem segment : ObservedSegment limits 2210 2246
    FivePackedReplay.Through2212.initial FivePackedReplay.Through2246.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2212Segment Through2214Segment) (ObservedSegment.join Through2216Segment Through2218Segment)) (ObservedSegment.join (ObservedSegment.join Through2220Segment Through2222Segment) (ObservedSegment.join Through2224Segment (ObservedSegment.join Through2226Segment Through2228Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2230Segment Through2232Segment) (ObservedSegment.join Through2234Segment Through2236Segment)) (ObservedSegment.join (ObservedSegment.join Through2238Segment Through2240Segment) (ObservedSegment.join Through2242Segment (ObservedSegment.join Through2244Segment Through2246Segment)))))

end FiveObservedChunk2246
