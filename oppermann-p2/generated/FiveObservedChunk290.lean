import OppermannP2.HalfTerminalFiveObservedAssembly
import Through244
import Through246
import Through248
import Through250
import Through252
import Through254
import Through256
import Through258
import Through260
import Through262
import Through264
import Through266
import Through268
import Through270
import Through272
import Through274
import Through276
import Through278
import Through280
import Through282
import Through284
import Through286
import Through288
import Through290
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk290

private noncomputable def Through244Caps : ℕ → Limits
  | 242 => FivePackedReplay.Through244.caps242
  | 243 => FivePackedReplay.Through244.caps243
  | _ => ⟨0, 0⟩

private theorem Through244Agreement (i : ℕ) (lower : 242 ≤ i) (upper : i < 244) :
    FivePackedReplay.Through244.observe i = (Through244Caps i).check := by
  have whereAt : i = 242 ∨ i = 243 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through244Segment : ObservedSegment Through244Caps 242 244 FivePackedReplay.Through244.initial FivePackedReplay.Through244.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through244.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through244.replay Through244Agreement

private noncomputable def Through246Caps : ℕ → Limits
  | 244 => FivePackedReplay.Through246.caps244
  | 245 => FivePackedReplay.Through246.caps245
  | _ => ⟨0, 0⟩

private theorem Through246Agreement (i : ℕ) (lower : 244 ≤ i) (upper : i < 246) :
    FivePackedReplay.Through246.observe i = (Through246Caps i).check := by
  have whereAt : i = 244 ∨ i = 245 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through246Segment : ObservedSegment Through246Caps 244 246 FivePackedReplay.Through246.initial FivePackedReplay.Through246.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through246.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through246.replay Through246Agreement

private noncomputable def Through248Caps : ℕ → Limits
  | 246 => FivePackedReplay.Through248.caps246
  | 247 => FivePackedReplay.Through248.caps247
  | _ => ⟨0, 0⟩

private theorem Through248Agreement (i : ℕ) (lower : 246 ≤ i) (upper : i < 248) :
    FivePackedReplay.Through248.observe i = (Through248Caps i).check := by
  have whereAt : i = 246 ∨ i = 247 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through248Segment : ObservedSegment Through248Caps 246 248 FivePackedReplay.Through248.initial FivePackedReplay.Through248.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through248.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through248.replay Through248Agreement

private noncomputable def Through250Caps : ℕ → Limits
  | 248 => FivePackedReplay.Through250.caps248
  | 249 => FivePackedReplay.Through250.caps249
  | _ => ⟨0, 0⟩

private theorem Through250Agreement (i : ℕ) (lower : 248 ≤ i) (upper : i < 250) :
    FivePackedReplay.Through250.observe i = (Through250Caps i).check := by
  have whereAt : i = 248 ∨ i = 249 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through250Segment : ObservedSegment Through250Caps 248 250 FivePackedReplay.Through250.initial FivePackedReplay.Through250.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through250.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through250.replay Through250Agreement

private noncomputable def Through252Caps : ℕ → Limits
  | 250 => FivePackedReplay.Through252.caps250
  | 251 => FivePackedReplay.Through252.caps251
  | _ => ⟨0, 0⟩

private theorem Through252Agreement (i : ℕ) (lower : 250 ≤ i) (upper : i < 252) :
    FivePackedReplay.Through252.observe i = (Through252Caps i).check := by
  have whereAt : i = 250 ∨ i = 251 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through252Segment : ObservedSegment Through252Caps 250 252 FivePackedReplay.Through252.initial FivePackedReplay.Through252.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through252.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through252.replay Through252Agreement

private noncomputable def Through254Caps : ℕ → Limits
  | 252 => FivePackedReplay.Through254.caps252
  | 253 => FivePackedReplay.Through254.caps253
  | _ => ⟨0, 0⟩

private theorem Through254Agreement (i : ℕ) (lower : 252 ≤ i) (upper : i < 254) :
    FivePackedReplay.Through254.observe i = (Through254Caps i).check := by
  have whereAt : i = 252 ∨ i = 253 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through254Segment : ObservedSegment Through254Caps 252 254 FivePackedReplay.Through254.initial FivePackedReplay.Through254.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through254.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through254.replay Through254Agreement

private noncomputable def Through256Caps : ℕ → Limits
  | 254 => FivePackedReplay.Through256.caps254
  | 255 => FivePackedReplay.Through256.caps255
  | _ => ⟨0, 0⟩

private theorem Through256Agreement (i : ℕ) (lower : 254 ≤ i) (upper : i < 256) :
    FivePackedReplay.Through256.observe i = (Through256Caps i).check := by
  have whereAt : i = 254 ∨ i = 255 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through256Segment : ObservedSegment Through256Caps 254 256 FivePackedReplay.Through256.initial FivePackedReplay.Through256.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through256.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through256.replay Through256Agreement

private noncomputable def Through258Caps : ℕ → Limits
  | 256 => FivePackedReplay.Through258.caps256
  | 257 => FivePackedReplay.Through258.caps257
  | _ => ⟨0, 0⟩

private theorem Through258Agreement (i : ℕ) (lower : 256 ≤ i) (upper : i < 258) :
    FivePackedReplay.Through258.observe i = (Through258Caps i).check := by
  have whereAt : i = 256 ∨ i = 257 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through258Segment : ObservedSegment Through258Caps 256 258 FivePackedReplay.Through258.initial FivePackedReplay.Through258.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through258.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through258.replay Through258Agreement

private noncomputable def Through260Caps : ℕ → Limits
  | 258 => FivePackedReplay.Through260.caps258
  | 259 => FivePackedReplay.Through260.caps259
  | _ => ⟨0, 0⟩

private theorem Through260Agreement (i : ℕ) (lower : 258 ≤ i) (upper : i < 260) :
    FivePackedReplay.Through260.observe i = (Through260Caps i).check := by
  have whereAt : i = 258 ∨ i = 259 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through260Segment : ObservedSegment Through260Caps 258 260 FivePackedReplay.Through260.initial FivePackedReplay.Through260.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through260.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through260.replay Through260Agreement

private noncomputable def Through262Caps : ℕ → Limits
  | 260 => FivePackedReplay.Through262.caps260
  | 261 => FivePackedReplay.Through262.caps261
  | _ => ⟨0, 0⟩

private theorem Through262Agreement (i : ℕ) (lower : 260 ≤ i) (upper : i < 262) :
    FivePackedReplay.Through262.observe i = (Through262Caps i).check := by
  have whereAt : i = 260 ∨ i = 261 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through262Segment : ObservedSegment Through262Caps 260 262 FivePackedReplay.Through262.initial FivePackedReplay.Through262.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through262.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through262.replay Through262Agreement

private noncomputable def Through264Caps : ℕ → Limits
  | 262 => FivePackedReplay.Through264.caps262
  | 263 => FivePackedReplay.Through264.caps263
  | _ => ⟨0, 0⟩

private theorem Through264Agreement (i : ℕ) (lower : 262 ≤ i) (upper : i < 264) :
    FivePackedReplay.Through264.observe i = (Through264Caps i).check := by
  have whereAt : i = 262 ∨ i = 263 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through264Segment : ObservedSegment Through264Caps 262 264 FivePackedReplay.Through264.initial FivePackedReplay.Through264.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through264.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through264.replay Through264Agreement

private noncomputable def Through266Caps : ℕ → Limits
  | 264 => FivePackedReplay.Through266.caps264
  | 265 => FivePackedReplay.Through266.caps265
  | _ => ⟨0, 0⟩

private theorem Through266Agreement (i : ℕ) (lower : 264 ≤ i) (upper : i < 266) :
    FivePackedReplay.Through266.observe i = (Through266Caps i).check := by
  have whereAt : i = 264 ∨ i = 265 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through266Segment : ObservedSegment Through266Caps 264 266 FivePackedReplay.Through266.initial FivePackedReplay.Through266.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through266.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through266.replay Through266Agreement

private noncomputable def Through268Caps : ℕ → Limits
  | 266 => FivePackedReplay.Through268.caps266
  | 267 => FivePackedReplay.Through268.caps267
  | _ => ⟨0, 0⟩

private theorem Through268Agreement (i : ℕ) (lower : 266 ≤ i) (upper : i < 268) :
    FivePackedReplay.Through268.observe i = (Through268Caps i).check := by
  have whereAt : i = 266 ∨ i = 267 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through268Segment : ObservedSegment Through268Caps 266 268 FivePackedReplay.Through268.initial FivePackedReplay.Through268.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through268.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through268.replay Through268Agreement

private noncomputable def Through270Caps : ℕ → Limits
  | 268 => FivePackedReplay.Through270.caps268
  | 269 => FivePackedReplay.Through270.caps269
  | _ => ⟨0, 0⟩

private theorem Through270Agreement (i : ℕ) (lower : 268 ≤ i) (upper : i < 270) :
    FivePackedReplay.Through270.observe i = (Through270Caps i).check := by
  have whereAt : i = 268 ∨ i = 269 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through270Segment : ObservedSegment Through270Caps 268 270 FivePackedReplay.Through270.initial FivePackedReplay.Through270.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through270.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through270.replay Through270Agreement

private noncomputable def Through272Caps : ℕ → Limits
  | 270 => FivePackedReplay.Through272.caps270
  | 271 => FivePackedReplay.Through272.caps271
  | _ => ⟨0, 0⟩

private theorem Through272Agreement (i : ℕ) (lower : 270 ≤ i) (upper : i < 272) :
    FivePackedReplay.Through272.observe i = (Through272Caps i).check := by
  have whereAt : i = 270 ∨ i = 271 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through272Segment : ObservedSegment Through272Caps 270 272 FivePackedReplay.Through272.initial FivePackedReplay.Through272.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through272.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through272.replay Through272Agreement

private noncomputable def Through274Caps : ℕ → Limits
  | 272 => FivePackedReplay.Through274.caps272
  | 273 => FivePackedReplay.Through274.caps273
  | _ => ⟨0, 0⟩

private theorem Through274Agreement (i : ℕ) (lower : 272 ≤ i) (upper : i < 274) :
    FivePackedReplay.Through274.observe i = (Through274Caps i).check := by
  have whereAt : i = 272 ∨ i = 273 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through274Segment : ObservedSegment Through274Caps 272 274 FivePackedReplay.Through274.initial FivePackedReplay.Through274.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through274.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through274.replay Through274Agreement

private noncomputable def Through276Caps : ℕ → Limits
  | 274 => FivePackedReplay.Through276.caps274
  | 275 => FivePackedReplay.Through276.caps275
  | _ => ⟨0, 0⟩

private theorem Through276Agreement (i : ℕ) (lower : 274 ≤ i) (upper : i < 276) :
    FivePackedReplay.Through276.observe i = (Through276Caps i).check := by
  have whereAt : i = 274 ∨ i = 275 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through276Segment : ObservedSegment Through276Caps 274 276 FivePackedReplay.Through276.initial FivePackedReplay.Through276.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through276.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through276.replay Through276Agreement

private noncomputable def Through278Caps : ℕ → Limits
  | 276 => FivePackedReplay.Through278.caps276
  | 277 => FivePackedReplay.Through278.caps277
  | _ => ⟨0, 0⟩

private theorem Through278Agreement (i : ℕ) (lower : 276 ≤ i) (upper : i < 278) :
    FivePackedReplay.Through278.observe i = (Through278Caps i).check := by
  have whereAt : i = 276 ∨ i = 277 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through278Segment : ObservedSegment Through278Caps 276 278 FivePackedReplay.Through278.initial FivePackedReplay.Through278.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through278.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through278.replay Through278Agreement

private noncomputable def Through280Caps : ℕ → Limits
  | 278 => FivePackedReplay.Through280.caps278
  | 279 => FivePackedReplay.Through280.caps279
  | _ => ⟨0, 0⟩

private theorem Through280Agreement (i : ℕ) (lower : 278 ≤ i) (upper : i < 280) :
    FivePackedReplay.Through280.observe i = (Through280Caps i).check := by
  have whereAt : i = 278 ∨ i = 279 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through280Segment : ObservedSegment Through280Caps 278 280 FivePackedReplay.Through280.initial FivePackedReplay.Through280.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through280.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through280.replay Through280Agreement

private noncomputable def Through282Caps : ℕ → Limits
  | 280 => FivePackedReplay.Through282.caps280
  | 281 => FivePackedReplay.Through282.caps281
  | _ => ⟨0, 0⟩

private theorem Through282Agreement (i : ℕ) (lower : 280 ≤ i) (upper : i < 282) :
    FivePackedReplay.Through282.observe i = (Through282Caps i).check := by
  have whereAt : i = 280 ∨ i = 281 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through282Segment : ObservedSegment Through282Caps 280 282 FivePackedReplay.Through282.initial FivePackedReplay.Through282.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through282.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through282.replay Through282Agreement

private noncomputable def Through284Caps : ℕ → Limits
  | 282 => FivePackedReplay.Through284.caps282
  | 283 => FivePackedReplay.Through284.caps283
  | _ => ⟨0, 0⟩

private theorem Through284Agreement (i : ℕ) (lower : 282 ≤ i) (upper : i < 284) :
    FivePackedReplay.Through284.observe i = (Through284Caps i).check := by
  have whereAt : i = 282 ∨ i = 283 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through284Segment : ObservedSegment Through284Caps 282 284 FivePackedReplay.Through284.initial FivePackedReplay.Through284.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through284.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through284.replay Through284Agreement

private noncomputable def Through286Caps : ℕ → Limits
  | 284 => FivePackedReplay.Through286.caps284
  | 285 => FivePackedReplay.Through286.caps285
  | _ => ⟨0, 0⟩

private theorem Through286Agreement (i : ℕ) (lower : 284 ≤ i) (upper : i < 286) :
    FivePackedReplay.Through286.observe i = (Through286Caps i).check := by
  have whereAt : i = 284 ∨ i = 285 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through286Segment : ObservedSegment Through286Caps 284 286 FivePackedReplay.Through286.initial FivePackedReplay.Through286.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through286.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through286.replay Through286Agreement

private noncomputable def Through288Caps : ℕ → Limits
  | 286 => FivePackedReplay.Through288.caps286
  | 287 => FivePackedReplay.Through288.caps287
  | _ => ⟨0, 0⟩

private theorem Through288Agreement (i : ℕ) (lower : 286 ≤ i) (upper : i < 288) :
    FivePackedReplay.Through288.observe i = (Through288Caps i).check := by
  have whereAt : i = 286 ∨ i = 287 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through288Segment : ObservedSegment Through288Caps 286 288 FivePackedReplay.Through288.initial FivePackedReplay.Through288.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through288.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through288.replay Through288Agreement

private noncomputable def Through290Caps : ℕ → Limits
  | 288 => FivePackedReplay.Through290.caps288
  | 289 => FivePackedReplay.Through290.caps289
  | _ => ⟨0, 0⟩

private theorem Through290Agreement (i : ℕ) (lower : 288 ≤ i) (upper : i < 290) :
    FivePackedReplay.Through290.observe i = (Through290Caps i).check := by
  have whereAt : i = 288 ∨ i = 289 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through290Segment : ObservedSegment Through290Caps 288 290 FivePackedReplay.Through290.initial FivePackedReplay.Through290.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through290.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through290.replay Through290Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 266 (splitLimits 254 (splitLimits 248 (splitLimits 244 Through244Caps (splitLimits 246 Through246Caps Through248Caps)) (splitLimits 250 Through250Caps (splitLimits 252 Through252Caps Through254Caps))) (splitLimits 260 (splitLimits 256 Through256Caps (splitLimits 258 Through258Caps Through260Caps)) (splitLimits 262 Through262Caps (splitLimits 264 Through264Caps Through266Caps)))) (splitLimits 278 (splitLimits 272 (splitLimits 268 Through268Caps (splitLimits 270 Through270Caps Through272Caps)) (splitLimits 274 Through274Caps (splitLimits 276 Through276Caps Through278Caps))) (splitLimits 284 (splitLimits 280 Through280Caps (splitLimits 282 Through282Caps Through284Caps)) (splitLimits 286 Through286Caps (splitLimits 288 Through288Caps Through290Caps)))))

theorem segment : ObservedSegment limits 242 290
    FivePackedReplay.Through244.initial FivePackedReplay.Through290.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through244Segment (ObservedSegment.join Through246Segment Through248Segment)) (ObservedSegment.join Through250Segment (ObservedSegment.join Through252Segment Through254Segment))) (ObservedSegment.join (ObservedSegment.join Through256Segment (ObservedSegment.join Through258Segment Through260Segment)) (ObservedSegment.join Through262Segment (ObservedSegment.join Through264Segment Through266Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through268Segment (ObservedSegment.join Through270Segment Through272Segment)) (ObservedSegment.join Through274Segment (ObservedSegment.join Through276Segment Through278Segment))) (ObservedSegment.join (ObservedSegment.join Through280Segment (ObservedSegment.join Through282Segment Through284Segment)) (ObservedSegment.join Through286Segment (ObservedSegment.join Through288Segment Through290Segment)))))

end FiveObservedChunk290
