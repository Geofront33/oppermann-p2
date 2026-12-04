import OppermannP2.HalfTerminalFiveObservedAssembly
import Through2296
import Through2298
import Through2300
import Through2302
import Through2304
import Through2306
import Through2308
import Through2310
import Through2312
import Through2314
import Through2316
import Through2318
import Through2320
import Through2322
import Through2324
import Through2326
import Through2328
import Through2330
import Through2332
import Through2334
import Through2336
import Through2338
import Through2340
import Through2342
import Through8

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedChunk2342

private noncomputable def Through2296Caps : ℕ → Limits
  | 2294 => FivePackedReplay.Through2296.caps2294
  | 2295 => FivePackedReplay.Through2296.caps2295
  | _ => ⟨0, 0⟩

private theorem Through2296Agreement (i : ℕ) (lower : 2294 ≤ i) (upper : i < 2296) :
    FivePackedReplay.Through2296.observe i = (Through2296Caps i).check := by
  have whereAt : i = 2294 ∨ i = 2295 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2296Segment : ObservedSegment Through2296Caps 2294 2296 FivePackedReplay.Through2296.initial FivePackedReplay.Through2296.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2296.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2296.replay Through2296Agreement

private noncomputable def Through2298Caps : ℕ → Limits
  | 2296 => FivePackedReplay.Through2298.caps2296
  | 2297 => FivePackedReplay.Through2298.caps2297
  | _ => ⟨0, 0⟩

private theorem Through2298Agreement (i : ℕ) (lower : 2296 ≤ i) (upper : i < 2298) :
    FivePackedReplay.Through2298.observe i = (Through2298Caps i).check := by
  have whereAt : i = 2296 ∨ i = 2297 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2298Segment : ObservedSegment Through2298Caps 2296 2298 FivePackedReplay.Through2298.initial FivePackedReplay.Through2298.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2298.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2298.replay Through2298Agreement

private noncomputable def Through2300Caps : ℕ → Limits
  | 2298 => FivePackedReplay.Through2300.caps2298
  | 2299 => FivePackedReplay.Through2300.caps2299
  | _ => ⟨0, 0⟩

private theorem Through2300Agreement (i : ℕ) (lower : 2298 ≤ i) (upper : i < 2300) :
    FivePackedReplay.Through2300.observe i = (Through2300Caps i).check := by
  have whereAt : i = 2298 ∨ i = 2299 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2300Segment : ObservedSegment Through2300Caps 2298 2300 FivePackedReplay.Through2300.initial FivePackedReplay.Through2300.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2300.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2300.replay Through2300Agreement

private noncomputable def Through2302Caps : ℕ → Limits
  | 2300 => FivePackedReplay.Through2302.caps2300
  | 2301 => FivePackedReplay.Through2302.caps2301
  | _ => ⟨0, 0⟩

private theorem Through2302Agreement (i : ℕ) (lower : 2300 ≤ i) (upper : i < 2302) :
    FivePackedReplay.Through2302.observe i = (Through2302Caps i).check := by
  have whereAt : i = 2300 ∨ i = 2301 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2302Segment : ObservedSegment Through2302Caps 2300 2302 FivePackedReplay.Through2302.initial FivePackedReplay.Through2302.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2302.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2302.replay Through2302Agreement

private noncomputable def Through2304Caps : ℕ → Limits
  | 2302 => FivePackedReplay.Through2304.caps2302
  | 2303 => FivePackedReplay.Through2304.caps2303
  | _ => ⟨0, 0⟩

private theorem Through2304Agreement (i : ℕ) (lower : 2302 ≤ i) (upper : i < 2304) :
    FivePackedReplay.Through2304.observe i = (Through2304Caps i).check := by
  have whereAt : i = 2302 ∨ i = 2303 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2304Segment : ObservedSegment Through2304Caps 2302 2304 FivePackedReplay.Through2304.initial FivePackedReplay.Through2304.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2304.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2304.replay Through2304Agreement

private noncomputable def Through2306Caps : ℕ → Limits
  | 2304 => FivePackedReplay.Through2306.caps2304
  | 2305 => FivePackedReplay.Through2306.caps2305
  | _ => ⟨0, 0⟩

private theorem Through2306Agreement (i : ℕ) (lower : 2304 ≤ i) (upper : i < 2306) :
    FivePackedReplay.Through2306.observe i = (Through2306Caps i).check := by
  have whereAt : i = 2304 ∨ i = 2305 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2306Segment : ObservedSegment Through2306Caps 2304 2306 FivePackedReplay.Through2306.initial FivePackedReplay.Through2306.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2306.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2306.replay Through2306Agreement

private noncomputable def Through2308Caps : ℕ → Limits
  | 2306 => FivePackedReplay.Through2308.caps2306
  | 2307 => FivePackedReplay.Through2308.caps2307
  | _ => ⟨0, 0⟩

private theorem Through2308Agreement (i : ℕ) (lower : 2306 ≤ i) (upper : i < 2308) :
    FivePackedReplay.Through2308.observe i = (Through2308Caps i).check := by
  have whereAt : i = 2306 ∨ i = 2307 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2308Segment : ObservedSegment Through2308Caps 2306 2308 FivePackedReplay.Through2308.initial FivePackedReplay.Through2308.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2308.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2308.replay Through2308Agreement

private noncomputable def Through2310Caps : ℕ → Limits
  | 2308 => FivePackedReplay.Through2310.caps2308
  | 2309 => FivePackedReplay.Through2310.caps2309
  | _ => ⟨0, 0⟩

private theorem Through2310Agreement (i : ℕ) (lower : 2308 ≤ i) (upper : i < 2310) :
    FivePackedReplay.Through2310.observe i = (Through2310Caps i).check := by
  have whereAt : i = 2308 ∨ i = 2309 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2310Segment : ObservedSegment Through2310Caps 2308 2310 FivePackedReplay.Through2310.initial FivePackedReplay.Through2310.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2310.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2310.replay Through2310Agreement

private noncomputable def Through2312Caps : ℕ → Limits
  | 2310 => FivePackedReplay.Through2312.caps2310
  | 2311 => FivePackedReplay.Through2312.caps2311
  | _ => ⟨0, 0⟩

private theorem Through2312Agreement (i : ℕ) (lower : 2310 ≤ i) (upper : i < 2312) :
    FivePackedReplay.Through2312.observe i = (Through2312Caps i).check := by
  have whereAt : i = 2310 ∨ i = 2311 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2312Segment : ObservedSegment Through2312Caps 2310 2312 FivePackedReplay.Through2312.initial FivePackedReplay.Through2312.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2312.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2312.replay Through2312Agreement

private noncomputable def Through2314Caps : ℕ → Limits
  | 2312 => FivePackedReplay.Through2314.caps2312
  | 2313 => FivePackedReplay.Through2314.caps2313
  | _ => ⟨0, 0⟩

private theorem Through2314Agreement (i : ℕ) (lower : 2312 ≤ i) (upper : i < 2314) :
    FivePackedReplay.Through2314.observe i = (Through2314Caps i).check := by
  have whereAt : i = 2312 ∨ i = 2313 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2314Segment : ObservedSegment Through2314Caps 2312 2314 FivePackedReplay.Through2314.initial FivePackedReplay.Through2314.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2314.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2314.replay Through2314Agreement

private noncomputable def Through2316Caps : ℕ → Limits
  | 2314 => FivePackedReplay.Through2316.caps2314
  | 2315 => FivePackedReplay.Through2316.caps2315
  | _ => ⟨0, 0⟩

private theorem Through2316Agreement (i : ℕ) (lower : 2314 ≤ i) (upper : i < 2316) :
    FivePackedReplay.Through2316.observe i = (Through2316Caps i).check := by
  have whereAt : i = 2314 ∨ i = 2315 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2316Segment : ObservedSegment Through2316Caps 2314 2316 FivePackedReplay.Through2316.initial FivePackedReplay.Through2316.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2316.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2316.replay Through2316Agreement

private noncomputable def Through2318Caps : ℕ → Limits
  | 2316 => FivePackedReplay.Through2318.caps2316
  | 2317 => FivePackedReplay.Through2318.caps2317
  | _ => ⟨0, 0⟩

private theorem Through2318Agreement (i : ℕ) (lower : 2316 ≤ i) (upper : i < 2318) :
    FivePackedReplay.Through2318.observe i = (Through2318Caps i).check := by
  have whereAt : i = 2316 ∨ i = 2317 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2318Segment : ObservedSegment Through2318Caps 2316 2318 FivePackedReplay.Through2318.initial FivePackedReplay.Through2318.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2318.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2318.replay Through2318Agreement

private noncomputable def Through2320Caps : ℕ → Limits
  | 2318 => FivePackedReplay.Through2320.caps2318
  | 2319 => FivePackedReplay.Through2320.caps2319
  | _ => ⟨0, 0⟩

private theorem Through2320Agreement (i : ℕ) (lower : 2318 ≤ i) (upper : i < 2320) :
    FivePackedReplay.Through2320.observe i = (Through2320Caps i).check := by
  have whereAt : i = 2318 ∨ i = 2319 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2320Segment : ObservedSegment Through2320Caps 2318 2320 FivePackedReplay.Through2320.initial FivePackedReplay.Through2320.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2320.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2320.replay Through2320Agreement

private noncomputable def Through2322Caps : ℕ → Limits
  | 2320 => FivePackedReplay.Through2322.caps2320
  | 2321 => FivePackedReplay.Through2322.caps2321
  | _ => ⟨0, 0⟩

private theorem Through2322Agreement (i : ℕ) (lower : 2320 ≤ i) (upper : i < 2322) :
    FivePackedReplay.Through2322.observe i = (Through2322Caps i).check := by
  have whereAt : i = 2320 ∨ i = 2321 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2322Segment : ObservedSegment Through2322Caps 2320 2322 FivePackedReplay.Through2322.initial FivePackedReplay.Through2322.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2322.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2322.replay Through2322Agreement

private noncomputable def Through2324Caps : ℕ → Limits
  | 2322 => FivePackedReplay.Through2324.caps2322
  | 2323 => FivePackedReplay.Through2324.caps2323
  | _ => ⟨0, 0⟩

private theorem Through2324Agreement (i : ℕ) (lower : 2322 ≤ i) (upper : i < 2324) :
    FivePackedReplay.Through2324.observe i = (Through2324Caps i).check := by
  have whereAt : i = 2322 ∨ i = 2323 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2324Segment : ObservedSegment Through2324Caps 2322 2324 FivePackedReplay.Through2324.initial FivePackedReplay.Through2324.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2324.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2324.replay Through2324Agreement

private noncomputable def Through2326Caps : ℕ → Limits
  | 2324 => FivePackedReplay.Through2326.caps2324
  | 2325 => FivePackedReplay.Through2326.caps2325
  | _ => ⟨0, 0⟩

private theorem Through2326Agreement (i : ℕ) (lower : 2324 ≤ i) (upper : i < 2326) :
    FivePackedReplay.Through2326.observe i = (Through2326Caps i).check := by
  have whereAt : i = 2324 ∨ i = 2325 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2326Segment : ObservedSegment Through2326Caps 2324 2326 FivePackedReplay.Through2326.initial FivePackedReplay.Through2326.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2326.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2326.replay Through2326Agreement

private noncomputable def Through2328Caps : ℕ → Limits
  | 2326 => FivePackedReplay.Through2328.caps2326
  | 2327 => FivePackedReplay.Through2328.caps2327
  | _ => ⟨0, 0⟩

private theorem Through2328Agreement (i : ℕ) (lower : 2326 ≤ i) (upper : i < 2328) :
    FivePackedReplay.Through2328.observe i = (Through2328Caps i).check := by
  have whereAt : i = 2326 ∨ i = 2327 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2328Segment : ObservedSegment Through2328Caps 2326 2328 FivePackedReplay.Through2328.initial FivePackedReplay.Through2328.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2328.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2328.replay Through2328Agreement

private noncomputable def Through2330Caps : ℕ → Limits
  | 2328 => FivePackedReplay.Through2330.caps2328
  | 2329 => FivePackedReplay.Through2330.caps2329
  | _ => ⟨0, 0⟩

private theorem Through2330Agreement (i : ℕ) (lower : 2328 ≤ i) (upper : i < 2330) :
    FivePackedReplay.Through2330.observe i = (Through2330Caps i).check := by
  have whereAt : i = 2328 ∨ i = 2329 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2330Segment : ObservedSegment Through2330Caps 2328 2330 FivePackedReplay.Through2330.initial FivePackedReplay.Through2330.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2330.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2330.replay Through2330Agreement

private noncomputable def Through2332Caps : ℕ → Limits
  | 2330 => FivePackedReplay.Through2332.caps2330
  | 2331 => FivePackedReplay.Through2332.caps2331
  | _ => ⟨0, 0⟩

private theorem Through2332Agreement (i : ℕ) (lower : 2330 ≤ i) (upper : i < 2332) :
    FivePackedReplay.Through2332.observe i = (Through2332Caps i).check := by
  have whereAt : i = 2330 ∨ i = 2331 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2332Segment : ObservedSegment Through2332Caps 2330 2332 FivePackedReplay.Through2332.initial FivePackedReplay.Through2332.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2332.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2332.replay Through2332Agreement

private noncomputable def Through2334Caps : ℕ → Limits
  | 2332 => FivePackedReplay.Through2334.caps2332
  | 2333 => FivePackedReplay.Through2334.caps2333
  | _ => ⟨0, 0⟩

private theorem Through2334Agreement (i : ℕ) (lower : 2332 ≤ i) (upper : i < 2334) :
    FivePackedReplay.Through2334.observe i = (Through2334Caps i).check := by
  have whereAt : i = 2332 ∨ i = 2333 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2334Segment : ObservedSegment Through2334Caps 2332 2334 FivePackedReplay.Through2334.initial FivePackedReplay.Through2334.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2334.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2334.replay Through2334Agreement

private noncomputable def Through2336Caps : ℕ → Limits
  | 2334 => FivePackedReplay.Through2336.caps2334
  | 2335 => FivePackedReplay.Through2336.caps2335
  | _ => ⟨0, 0⟩

private theorem Through2336Agreement (i : ℕ) (lower : 2334 ≤ i) (upper : i < 2336) :
    FivePackedReplay.Through2336.observe i = (Through2336Caps i).check := by
  have whereAt : i = 2334 ∨ i = 2335 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2336Segment : ObservedSegment Through2336Caps 2334 2336 FivePackedReplay.Through2336.initial FivePackedReplay.Through2336.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2336.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2336.replay Through2336Agreement

private noncomputable def Through2338Caps : ℕ → Limits
  | 2336 => FivePackedReplay.Through2338.caps2336
  | 2337 => FivePackedReplay.Through2338.caps2337
  | _ => ⟨0, 0⟩

private theorem Through2338Agreement (i : ℕ) (lower : 2336 ≤ i) (upper : i < 2338) :
    FivePackedReplay.Through2338.observe i = (Through2338Caps i).check := by
  have whereAt : i = 2336 ∨ i = 2337 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2338Segment : ObservedSegment Through2338Caps 2336 2338 FivePackedReplay.Through2338.initial FivePackedReplay.Through2338.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2338.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2338.replay Through2338Agreement

private noncomputable def Through2340Caps : ℕ → Limits
  | 2338 => FivePackedReplay.Through2340.caps2338
  | 2339 => FivePackedReplay.Through2340.caps2339
  | _ => ⟨0, 0⟩

private theorem Through2340Agreement (i : ℕ) (lower : 2338 ≤ i) (upper : i < 2340) :
    FivePackedReplay.Through2340.observe i = (Through2340Caps i).check := by
  have whereAt : i = 2338 ∨ i = 2339 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2340Segment : ObservedSegment Through2340Caps 2338 2340 FivePackedReplay.Through2340.initial FivePackedReplay.Through2340.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2340.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2340.replay Through2340Agreement

private noncomputable def Through2342Caps : ℕ → Limits
  | 2340 => FivePackedReplay.Through2342.caps2340
  | 2341 => FivePackedReplay.Through2342.caps2341
  | _ => ⟨0, 0⟩

private theorem Through2342Agreement (i : ℕ) (lower : 2340 ≤ i) (upper : i < 2342) :
    FivePackedReplay.Through2342.observe i = (Through2342Caps i).check := by
  have whereAt : i = 2340 ∨ i = 2341 := by omega
  rcases whereAt with rfl | rfl <;> rfl

private theorem Through2342Segment : ObservedSegment Through2342Caps 2340 2342 FivePackedReplay.Through2342.initial FivePackedReplay.Through2342.ending :=
  ObservedSegment.of_replay (show FivePackedReplay.Through2342.hardOrigin.hard = initialHard from startPacked_base FivePackedReplay.Through8.seed) FivePackedReplay.Through2342.replay Through2342Agreement

noncomputable def limits : ℕ → Limits := (splitLimits 2318 (splitLimits 2306 (splitLimits 2300 (splitLimits 2296 Through2296Caps (splitLimits 2298 Through2298Caps Through2300Caps)) (splitLimits 2302 Through2302Caps (splitLimits 2304 Through2304Caps Through2306Caps))) (splitLimits 2312 (splitLimits 2308 Through2308Caps (splitLimits 2310 Through2310Caps Through2312Caps)) (splitLimits 2314 Through2314Caps (splitLimits 2316 Through2316Caps Through2318Caps)))) (splitLimits 2330 (splitLimits 2324 (splitLimits 2320 Through2320Caps (splitLimits 2322 Through2322Caps Through2324Caps)) (splitLimits 2326 Through2326Caps (splitLimits 2328 Through2328Caps Through2330Caps))) (splitLimits 2336 (splitLimits 2332 Through2332Caps (splitLimits 2334 Through2334Caps Through2336Caps)) (splitLimits 2338 Through2338Caps (splitLimits 2340 Through2340Caps Through2342Caps)))))

theorem segment : ObservedSegment limits 2294 2342
    FivePackedReplay.Through2296.initial FivePackedReplay.Through2342.ending := (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2296Segment (ObservedSegment.join Through2298Segment Through2300Segment)) (ObservedSegment.join Through2302Segment (ObservedSegment.join Through2304Segment Through2306Segment))) (ObservedSegment.join (ObservedSegment.join Through2308Segment (ObservedSegment.join Through2310Segment Through2312Segment)) (ObservedSegment.join Through2314Segment (ObservedSegment.join Through2316Segment Through2318Segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join Through2320Segment (ObservedSegment.join Through2322Segment Through2324Segment)) (ObservedSegment.join Through2326Segment (ObservedSegment.join Through2328Segment Through2330Segment))) (ObservedSegment.join (ObservedSegment.join Through2332Segment (ObservedSegment.join Through2334Segment Through2336Segment)) (ObservedSegment.join Through2338Segment (ObservedSegment.join Through2340Segment Through2342Segment)))))

end FiveObservedChunk2342
