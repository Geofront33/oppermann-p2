import OppermannP2.Analytic.AdaptivePairSupportSound
import OppermannP2.Analytic.AdaptivePairSupportChecks
import OppermannP2.Analytic.AdaptivePairSpatialChecks

/-! All support densities used by each selected pair rectangle refer to
the actual lower adaptive sieve in the two halves. -/

namespace OppermannP2.AdaptivePairCandidateCounts

open Finset
open AdaptivePairCandidates (entry all_checked)
open AdaptivePairOrders (orders)
open AdaptivePairError (cut)
open AdaptivePairSpatialData (atBin all_spatial_words)
open AdaptiveLaneDensity (bin)
open BrunBudget (value)

theorem level_eq {i : ℕ} (fit : i < 614) : 4*((entry i).level/4) = (entry i).level := by
  have h8 := Nat.dvd_of_mod_eq_zero (all_spatial_words fit).2.1
  have h4 := dvd_trans (by decide : (4:ℕ) ∣ 8) h8
  rw [Nat.mul_comm, Nat.div_mul_cancel h4]

theorem lastBit_ge {i : ℕ} (fit : i < 614) : 48 ≤ (entry i).level/4 := by
  have p := (all_checked fit).1
  have j := (all_spatial_words fit).2.2
  have e := level_eq fit
  omega

theorem counts (root : ExplicitPrimeEstimates.ThetaRoot) {i k : ℕ} (fit : i < 614)
    (slack : k ∈ Icc 1 15) :
    let c := entry i
    let B := c.level/4
    ((bin (AdaptiveReplay.rows (orders c.penalty16) (cut c.p) false c.level) (B-k)).card:ℝ) ≤
      value (atBin i k).2 * ((2^(B-k):ℕ):ℝ) := by
  dsimp only
  obtain ⟨lo,hi,_,_,j,_,_,_,_⟩ := all_checked fit
  obtain ⟨klo,khi⟩ := mem_Icc.mp slack
  have ge := lastBit_ge fit
  exact AdaptivePairSupportReadout.count root lo hi j (by omega) (by omega)
    (level_eq fit).ge (AdaptivePairSupportReadout.all_support_words fit klo khi)

end OppermannP2.AdaptivePairCandidateCounts
