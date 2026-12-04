import OppermannP2.Analytic.ExplicitChebyshevButheChunk

namespace OppermannP2.ExplicitChebyshevButhe

open Real Chebyshev LegendreP2.CompletePrimes
open private q from OppermannP2.Analytic.ExplicitChebyshevSmall

set_option Elab.async false
set_option compiler.relaxedMetaCheck true
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000

private abbrev origin : ℕ := 65537
private abbrev finish : ℕ := 131101
private abbrev width : ℕ := finish - origin

open Lean Elab Term in
elab "buthePilotBits%" : term =>
  pure (LegendreP2.ProofNumeral.encode ((bits >>> origin) % 2 ^ (width + 1)) 4096)

private def mask : ℕ := buthePilotBits%

private theorem mask_checked : (bits >>> origin) % 2 ^ (width + 1) = mask := by decide +kernel

private theorem mask_correct (i : ℕ) (hi : i ≤ width) :
    mask.testBit i = true ↔ (origin + i).Prime := by
  have index : i < width + 1 := Nat.lt_succ_of_le hi
  have bounded : origin + i < limit := (Nat.add_le_add_left hi _).trans_lt (by decide)
  rw [← mask_checked]
  simpa only [Nat.testBit_mod_two_pow, index, decide_true, Bool.true_and, Nat.testBit_shiftRight]
    using bits_spec bounded

open Lean Elab Term in
elab "buthePilotRows%" : term => do
  let mut prev := origin
  let mut rowCount := 0
  let mut packed := 0
  for i in [1:width + 1] do
    if mask.testBit i then
      let p := origin + i
      let bin := proposeGridBin (normalized p p.log2)
      let row := (p - prev) + 256 * bin
      packed := packed ||| (row <<< (20 * rowCount))
      rowCount := rowCount + 1
      prev := p
  return LegendreP2.ProofNumeral.encode packed 4096

private def packed : ℕ := buthePilotRows%

private def start : ThetaState := ⟨origin, 2669810188147702176, 2670173011033881088⟩
private def stop : ThetaState := ⟨finish, 5352691212098172921, 5353093608692193280⟩

private theorem start_bounds : StateBounds start := by
  have h := prefix_seed_bounds
  constructor
  · calc
      _ = (333726273518462772 : ℝ) / 5120000000000 := by
        norm_num [start, logDen, gridPrecision, q]
      _ ≤ _ := h.1
  · calc
      _ ≤ (333771626379235136 : ℝ) / 5120000000000 := h.2
      _ = _ := by norm_num [start, logDen, gridPrecision, q]

private theorem computation : replayChunk origin width mask 5709 packed start = some stop := by
  decide +kernel

private theorem correctness :
    StateBounds stop ∧ ∀ x : ℝ, (origin : ℝ) ≤ x → x < finish → BothSigns x :=
  replayChunk_sound mask_correct (by decide) start_bounds computation

theorem pilot_carry : StateBounds ⟨131101, 5352691212098172921, 5353093608692193280⟩ :=
  correctness.1

theorem both_signs_grid_pilot {x : ℝ} (lo : 65537 ≤ x) (hi : x < 131101) : BothSigns x :=
  correctness.2 x (by simpa [origin] using lo) (by simpa [finish] using hi)

theorem lower_sign_through_pilot {x : ℝ} (lo : 1 ≤ x) (hi : x < 131101) :
    0.05 * sqrt x < x - theta x := by
  rcases lt_or_ge x 65537 with pre | chunk
  · exact lower_sign_prefix lo pre
  · exact (both_signs_grid_pilot chunk hi).1

theorem upper_sqrt_through_pilot {x : ℝ} (lo : 1427 ≤ x) (hi : x < 131101) :
    x - theta x ≤ 1.95 * sqrt x := by
  rcases lt_or_ge x 65537 with pre | chunk
  · exact upper_sqrt_prefix lo pre
  · exact (both_signs_grid_pilot chunk hi).2

theorem through_000 : VerifiedThrough ⟨131101, 5352691212098172921, 5353093608692193280⟩ := by
  refine ⟨pilot_carry, ?_, ?_⟩
  · intro x hx hu
    exact lower_sign_through_pilot hx (by simpa using hu)
  · intro x hx hu
    exact upper_sqrt_through_pilot hx (by simpa using hu)

#print axioms pilot_carry
#print axioms lower_sign_through_pilot
#print axioms upper_sqrt_through_pilot

end OppermannP2.ExplicitChebyshevButhe
