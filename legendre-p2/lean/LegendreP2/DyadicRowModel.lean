module

public import LegendreP2.DyadicAllPackets
public import LegendreP2.DyadicModelInduction

@[expose] public section

namespace LegendreP2.DyadicRosserSchedule
open Finset BlockSieve Rosser.Groups DyadicBlockMachine

private theorem outer_active : ∀i:Fin 138,
    0<(outerBounds (248+i.val)).1 ∧ 0<(outerPacket (248+i.val)).ell 1 := by decide +kernel

theorem wide_skip_iff (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4)
    {v : ℕ} (stop : v≤386) : (widePacket v).ell 1=0 ↔ primes v=[] := by
  by_cases small : v≤248
  · rw [widePacket,if_pos small];exact skip_iff bt small
  have live:=outer_active ⟨v-249,by omega⟩
  dsimp only at live;rw [show 248+(v-249)=v-1 by omega] at live
  rw [widePacket,if_neg small]
  apply iff_of_false live.2.ne'
  intro empty
  have e : blockPrimes v=∅ := by
    have h := block_set v
    rw [empty,bucket,if_neg (by omega : ¬v≤40)] at h
    exact h.symm
  have m:=(outer_bounds theta (k:=v-1) (by omega)).1
  rw [show v-1+1=v by omega,e,sum_empty,mul_zero] at m
  exact (Nat.cast_pos.mpr live.1 : (0:ℝ)<(outerBounds (v-1)).1).not_ge m

private theorem row_cutoff {a b k : ℕ} (row : (a,b,k)∈Certificate.dyadicRows) : Dyadic.Z a≤386 := by
  have all : Certificate.dyadicRows.all (fun entry=>decide (Dyadic.Z entry.1≤386))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ row)

/-- For every one of the 540 rows, check integer upper bounds for the
transitions to bound the actual signed Rosser model at any chosen level. -/
theorem model_for_row (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4)
    {a b k L : ℕ} (row : (a,b,k)∈Certificate.dyadicRows)
    (cut : ℕ→ℕ→Bool) (E : ℕ→NatTable)
    (step : ∀v<Dyadic.Z a,∀s j,j<L→errorFloorFor widePacket L (v+1) cut (E v) s j≤E (v+1) s j) :
    ∀v≤Dyadic.Z a,∀s j,j<L→
      Rosser.Groups.error (actualDensity cut v) (read (model (schedule cut v))) s j≤frac (E v s j) :=
  model_induction_for widePacket (fun _ h=>packets_for_row bt theta row h)
    (fun _ h=>wide_skip_iff bt theta (h.trans (row_cutoff row))) cut E step

/-- The companion support bound uses the same mask for every density
profile; lower levels made inactive by the true recurrence need no input. -/
theorem profile_for_row (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4)
    {a b k L : ℕ} (row : (a,b,k)∈Certificate.dyadicRows)
    (cut : ℕ→ℕ→Bool) (f : ℕ→ℝ) (P : ℕ→NatTable)
    (init : ∀s j,j<L→f j≤frac (P 0 s j))
    (step : ∀v<Dyadic.Z a,∀s j,j<L→(s=true ∨ v+1≤j)→
      profileFloorFor widePacket L (v+1) cut (P v) s j≤P (v+1) s j) :
    ∀v≤Dyadic.Z a,∀s j,j<L→(s=true ∨ v≤j)→
      Rosser.Groups.support CompletePrimes.score f (schedule cut v) s j≤frac (P v s j) :=
  profile_induction_for widePacket (fun _ h=>packets_for_row bt theta row h)
    (fun _ h=>wide_skip_iff bt theta (h.trans (row_cutoff row))) cut f P init step

end LegendreP2.DyadicRosserSchedule
