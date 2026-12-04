import OppermannP2.HalfTerminalFiveObservedAssembly
import Through292
import Through294
import Through296
import Through298
import Through300
import Through302
import Through304
import Through306
import Through308
import Through310
import Through312
import Through314
import Through316
import Through318
import Through320
import Through322
import Through324
import Through326
import Through328
import Through330
import Through332
import Through334
import Through336
import Through338
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk338

private noncomputable def Through292Caps : ℕ → Limits
  | 290 => FivePackedReplay.Through292.caps290
  | 291 => FivePackedReplay.Through292.caps291
  | _ => ⟨0, 0⟩

private theorem Through292Agreement (i : ℕ) (lower : 290 ≤ i) (upper : i < 292) :
    FivePackedReplay.Through292.observe i = (Through292Caps i).check := by
  have whereAt : i = 290 ∨ i = 291 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through292Segment : ObservedSegment Through292Caps 290 292 FivePackedReplay.Through292.initial FivePackedReplay.Through292.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through292.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through292.replay Through292Agreement

private noncomputable def Through294Caps : ℕ → Limits
  | 292 => FivePackedReplay.Through294.caps292
  | 293 => FivePackedReplay.Through294.caps293
  | _ => ⟨0, 0⟩

private theorem Through294Agreement (i : ℕ) (lower : 292 ≤ i) (upper : i < 294) :
    FivePackedReplay.Through294.observe i = (Through294Caps i).check := by
  have whereAt : i = 292 ∨ i = 293 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through294Segment : ObservedSegment Through294Caps 292 294 FivePackedReplay.Through294.initial FivePackedReplay.Through294.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through294.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through294.replay Through294Agreement

private noncomputable def Through296Caps : ℕ → Limits
  | 294 => FivePackedReplay.Through296.caps294
  | 295 => FivePackedReplay.Through296.caps295
  | _ => ⟨0, 0⟩

private theorem Through296Agreement (i : ℕ) (lower : 294 ≤ i) (upper : i < 296) :
    FivePackedReplay.Through296.observe i = (Through296Caps i).check := by
  have whereAt : i = 294 ∨ i = 295 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through296Segment : ObservedSegment Through296Caps 294 296 FivePackedReplay.Through296.initial FivePackedReplay.Through296.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through296.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through296.replay Through296Agreement

private noncomputable def Through298Caps : ℕ → Limits
  | 296 => FivePackedReplay.Through298.caps296
  | 297 => FivePackedReplay.Through298.caps297
  | _ => ⟨0, 0⟩

private theorem Through298Agreement (i : ℕ) (lower : 296 ≤ i) (upper : i < 298) :
    FivePackedReplay.Through298.observe i = (Through298Caps i).check := by
  have whereAt : i = 296 ∨ i = 297 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through298Segment : ObservedSegment Through298Caps 296 298 FivePackedReplay.Through298.initial FivePackedReplay.Through298.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through298.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through298.replay Through298Agreement

private noncomputable def Through300Caps : ℕ → Limits
  | 298 => FivePackedReplay.Through300.caps298
  | 299 => FivePackedReplay.Through300.caps299
  | _ => ⟨0, 0⟩

private theorem Through300Agreement (i : ℕ) (lower : 298 ≤ i) (upper : i < 300) :
    FivePackedReplay.Through300.observe i = (Through300Caps i).check := by
  have whereAt : i = 298 ∨ i = 299 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through300Segment : ObservedSegment Through300Caps 298 300 FivePackedReplay.Through300.initial FivePackedReplay.Through300.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through300.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through300.replay Through300Agreement

private noncomputable def Through302Caps : ℕ → Limits
  | 300 => FivePackedReplay.Through302.caps300
  | 301 => FivePackedReplay.Through302.caps301
  | _ => ⟨0, 0⟩

private theorem Through302Agreement (i : ℕ) (lower : 300 ≤ i) (upper : i < 302) :
    FivePackedReplay.Through302.observe i = (Through302Caps i).check := by
  have whereAt : i = 300 ∨ i = 301 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through302Segment : ObservedSegment Through302Caps 300 302 FivePackedReplay.Through302.initial FivePackedReplay.Through302.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through302.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through302.replay Through302Agreement

private noncomputable def Through304Caps : ℕ → Limits
  | 302 => FivePackedReplay.Through304.caps302
  | 303 => FivePackedReplay.Through304.caps303
  | _ => ⟨0, 0⟩

private theorem Through304Agreement (i : ℕ) (lower : 302 ≤ i) (upper : i < 304) :
    FivePackedReplay.Through304.observe i = (Through304Caps i).check := by
  have whereAt : i = 302 ∨ i = 303 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through304Segment : ObservedSegment Through304Caps 302 304 FivePackedReplay.Through304.initial FivePackedReplay.Through304.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through304.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through304.replay Through304Agreement

private noncomputable def Through306Caps : ℕ → Limits
  | 304 => FivePackedReplay.Through306.caps304
  | 305 => FivePackedReplay.Through306.caps305
  | _ => ⟨0, 0⟩

private theorem Through306Agreement (i : ℕ) (lower : 304 ≤ i) (upper : i < 306) :
    FivePackedReplay.Through306.observe i = (Through306Caps i).check := by
  have whereAt : i = 304 ∨ i = 305 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through306Segment : ObservedSegment Through306Caps 304 306 FivePackedReplay.Through306.initial FivePackedReplay.Through306.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through306.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through306.replay Through306Agreement

private noncomputable def Through308Caps : ℕ → Limits
  | 306 => FivePackedReplay.Through308.caps306
  | 307 => FivePackedReplay.Through308.caps307
  | _ => ⟨0, 0⟩

private theorem Through308Agreement (i : ℕ) (lower : 306 ≤ i) (upper : i < 308) :
    FivePackedReplay.Through308.observe i = (Through308Caps i).check := by
  have whereAt : i = 306 ∨ i = 307 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through308Segment : ObservedSegment Through308Caps 306 308 FivePackedReplay.Through308.initial FivePackedReplay.Through308.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through308.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through308.replay Through308Agreement

private noncomputable def Through310Caps : ℕ → Limits
  | 308 => FivePackedReplay.Through310.caps308
  | 309 => FivePackedReplay.Through310.caps309
  | _ => ⟨0, 0⟩

private theorem Through310Agreement (i : ℕ) (lower : 308 ≤ i) (upper : i < 310) :
    FivePackedReplay.Through310.observe i = (Through310Caps i).check := by
  have whereAt : i = 308 ∨ i = 309 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through310Segment : ObservedSegment Through310Caps 308 310 FivePackedReplay.Through310.initial FivePackedReplay.Through310.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through310.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through310.replay Through310Agreement

private noncomputable def Through312Caps : ℕ → Limits
  | 310 => FivePackedReplay.Through312.caps310
  | 311 => FivePackedReplay.Through312.caps311
  | _ => ⟨0, 0⟩

private theorem Through312Agreement (i : ℕ) (lower : 310 ≤ i) (upper : i < 312) :
    FivePackedReplay.Through312.observe i = (Through312Caps i).check := by
  have whereAt : i = 310 ∨ i = 311 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through312Segment : ObservedSegment Through312Caps 310 312 FivePackedReplay.Through312.initial FivePackedReplay.Through312.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through312.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through312.replay Through312Agreement

private noncomputable def Through314Caps : ℕ → Limits
  | 312 => FivePackedReplay.Through314.caps312
  | 313 => FivePackedReplay.Through314.caps313
  | _ => ⟨0, 0⟩

private theorem Through314Agreement (i : ℕ) (lower : 312 ≤ i) (upper : i < 314) :
    FivePackedReplay.Through314.observe i = (Through314Caps i).check := by
  have whereAt : i = 312 ∨ i = 313 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through314Segment : ObservedSegment Through314Caps 312 314 FivePackedReplay.Through314.initial FivePackedReplay.Through314.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through314.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through314.replay Through314Agreement

private noncomputable def Through316Caps : ℕ → Limits
  | 314 => FivePackedReplay.Through316.caps314
  | 315 => FivePackedReplay.Through316.caps315
  | _ => ⟨0, 0⟩

private theorem Through316Agreement (i : ℕ) (lower : 314 ≤ i) (upper : i < 316) :
    FivePackedReplay.Through316.observe i = (Through316Caps i).check := by
  have whereAt : i = 314 ∨ i = 315 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through316Segment : ObservedSegment Through316Caps 314 316 FivePackedReplay.Through316.initial FivePackedReplay.Through316.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through316.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through316.replay Through316Agreement

private noncomputable def Through318Caps : ℕ → Limits
  | 316 => FivePackedReplay.Through318.caps316
  | 317 => FivePackedReplay.Through318.caps317
  | _ => ⟨0, 0⟩

private theorem Through318Agreement (i : ℕ) (lower : 316 ≤ i) (upper : i < 318) :
    FivePackedReplay.Through318.observe i = (Through318Caps i).check := by
  have whereAt : i = 316 ∨ i = 317 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through318Segment : ObservedSegment Through318Caps 316 318 FivePackedReplay.Through318.initial FivePackedReplay.Through318.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through318.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through318.replay Through318Agreement

private noncomputable def Through320Caps : ℕ → Limits
  | 318 => FivePackedReplay.Through320.caps318
  | 319 => FivePackedReplay.Through320.caps319
  | _ => ⟨0, 0⟩

private theorem Through320Agreement (i : ℕ) (lower : 318 ≤ i) (upper : i < 320) :
    FivePackedReplay.Through320.observe i = (Through320Caps i).check := by
  have whereAt : i = 318 ∨ i = 319 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through320Segment : ObservedSegment Through320Caps 318 320 FivePackedReplay.Through320.initial FivePackedReplay.Through320.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through320.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through320.replay Through320Agreement

private noncomputable def Through322Caps : ℕ → Limits
  | 320 => FivePackedReplay.Through322.caps320
  | 321 => FivePackedReplay.Through322.caps321
  | _ => ⟨0, 0⟩

private theorem Through322Agreement (i : ℕ) (lower : 320 ≤ i) (upper : i < 322) :
    FivePackedReplay.Through322.observe i = (Through322Caps i).check := by
  have whereAt : i = 320 ∨ i = 321 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through322Segment : ObservedSegment Through322Caps 320 322 FivePackedReplay.Through322.initial FivePackedReplay.Through322.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through322.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through322.replay Through322Agreement

private noncomputable def Through324Caps : ℕ → Limits
  | 322 => FivePackedReplay.Through324.caps322
  | 323 => FivePackedReplay.Through324.caps323
  | _ => ⟨0, 0⟩

private theorem Through324Agreement (i : ℕ) (lower : 322 ≤ i) (upper : i < 324) :
    FivePackedReplay.Through324.observe i = (Through324Caps i).check := by
  have whereAt : i = 322 ∨ i = 323 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through324Segment : ObservedSegment Through324Caps 322 324 FivePackedReplay.Through324.initial FivePackedReplay.Through324.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through324.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through324.replay Through324Agreement

private noncomputable def Through326Caps : ℕ → Limits
  | 324 => FivePackedReplay.Through326.caps324
  | 325 => FivePackedReplay.Through326.caps325
  | _ => ⟨0, 0⟩

private theorem Through326Agreement (i : ℕ) (lower : 324 ≤ i) (upper : i < 326) :
    FivePackedReplay.Through326.observe i = (Through326Caps i).check := by
  have whereAt : i = 324 ∨ i = 325 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through326Segment : ObservedSegment Through326Caps 324 326 FivePackedReplay.Through326.initial FivePackedReplay.Through326.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through326.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through326.replay Through326Agreement

private noncomputable def Through328Caps : ℕ → Limits
  | 326 => FivePackedReplay.Through328.caps326
  | 327 => FivePackedReplay.Through328.caps327
  | _ => ⟨0, 0⟩

private theorem Through328Agreement (i : ℕ) (lower : 326 ≤ i) (upper : i < 328) :
    FivePackedReplay.Through328.observe i = (Through328Caps i).check := by
  have whereAt : i = 326 ∨ i = 327 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through328Segment : ObservedSegment Through328Caps 326 328 FivePackedReplay.Through328.initial FivePackedReplay.Through328.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through328.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through328.replay Through328Agreement

private noncomputable def Through330Caps : ℕ → Limits
  | 328 => FivePackedReplay.Through330.caps328
  | 329 => FivePackedReplay.Through330.caps329
  | _ => ⟨0, 0⟩

private theorem Through330Agreement (i : ℕ) (lower : 328 ≤ i) (upper : i < 330) :
    FivePackedReplay.Through330.observe i = (Through330Caps i).check := by
  have whereAt : i = 328 ∨ i = 329 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through330Segment : ObservedSegment Through330Caps 328 330 FivePackedReplay.Through330.initial FivePackedReplay.Through330.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through330.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through330.replay Through330Agreement

private noncomputable def Through332Caps : ℕ → Limits
  | 330 => FivePackedReplay.Through332.caps330
  | 331 => FivePackedReplay.Through332.caps331
  | _ => ⟨0, 0⟩

private theorem Through332Agreement (i : ℕ) (lower : 330 ≤ i) (upper : i < 332) :
    FivePackedReplay.Through332.observe i = (Through332Caps i).check := by
  have whereAt : i = 330 ∨ i = 331 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through332Segment : ObservedSegment Through332Caps 330 332 FivePackedReplay.Through332.initial FivePackedReplay.Through332.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through332.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through332.replay Through332Agreement

private noncomputable def Through334Caps : ℕ → Limits
  | 332 => FivePackedReplay.Through334.caps332
  | 333 => FivePackedReplay.Through334.caps333
  | _ => ⟨0, 0⟩

private theorem Through334Agreement (i : ℕ) (lower : 332 ≤ i) (upper : i < 334) :
    FivePackedReplay.Through334.observe i = (Through334Caps i).check := by
  have whereAt : i = 332 ∨ i = 333 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through334Segment : ObservedSegment Through334Caps 332 334 FivePackedReplay.Through334.initial FivePackedReplay.Through334.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through334.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through334.replay Through334Agreement

private noncomputable def Through336Caps : ℕ → Limits
  | 334 => FivePackedReplay.Through336.caps334
  | 335 => FivePackedReplay.Through336.caps335
  | _ => ⟨0, 0⟩

private theorem Through336Agreement (i : ℕ) (lower : 334 ≤ i) (upper : i < 336) :
    FivePackedReplay.Through336.observe i = (Through336Caps i).check := by
  have whereAt : i = 334 ∨ i = 335 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through336Segment : ObservedSegment Through336Caps 334 336 FivePackedReplay.Through336.initial FivePackedReplay.Through336.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through336.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through336.replay Through336Agreement

private noncomputable def Through338Caps : ℕ → Limits
  | 336 => FivePackedReplay.Through338.caps336
  | 337 => FivePackedReplay.Through338.caps337
  | _ => ⟨0, 0⟩

private theorem Through338Agreement (i : ℕ) (lower : 336 ≤ i) (upper : i < 338) :
    FivePackedReplay.Through338.observe i = (Through338Caps i).check := by
  have whereAt : i = 336 ∨ i = 337 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through338Segment : ObservedSegment Through338Caps 336 338 FivePackedReplay.Through338.initial FivePackedReplay.Through338.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through338.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through338.replay Through338Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 314 (splitLimits 302 (splitLimits 296 (splitLimits 292 Through292Caps (splitLimits 294 Through294Caps Through296Caps)) (splitLimits 298 Through298Caps (splitLimits 300 Through300Caps Through302Caps))) (splitLimits 308 (splitLimits 304 Through304Caps (splitLimits 306 Through306Caps Through308Caps)) (splitLimits 310 Through310Caps (splitLimits 312 Through312Caps Through314Caps)))) (splitLimits 326 (splitLimits 320 (splitLimits 316 Through316Caps (splitLimits 318 Through318Caps Through320Caps)) (splitLimits 322 Through322Caps (splitLimits 324 Through324Caps Through326Caps))) (splitLimits 332 (splitLimits 328 Through328Caps (splitLimits 330 Through330Caps Through332Caps)) (splitLimits 334 Through334Caps (splitLimits 336 Through336Caps Through338Caps)))))

theorem segment : ObservedSegment limits 290 338
    FivePackedReplay.Through292.initial FivePackedReplay.Through338.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through292Segment (ObservedSegment.join Through294Segment Through296Segment)) (ObservedSegment.join Through298Segment (ObservedSegment.join Through300Segment Through302Segment))) (ObservedSegment.join (ObservedSegment.join Through304Segment (ObservedSegment.join Through306Segment Through308Segment)) (ObservedSegment.join Through310Segment (ObservedSegment.join Through312Segment Through314Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through316Segment (ObservedSegment.join Through318Segment Through320Segment)) (ObservedSegment.join Through322Segment (ObservedSegment.join Through324Segment Through326Segment))) (ObservedSegment.join (ObservedSegment.join Through328Segment (ObservedSegment.join Through330Segment Through332Segment)) (ObservedSegment.join Through334Segment (ObservedSegment.join Through336Segment Through338Segment)))))

end FiveObservedChunk338
