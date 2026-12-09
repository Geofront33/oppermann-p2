import PivotQuarterProfile
import OppermannP2.Analytic.ScoreSieveCofactorDensity

/-! Two designated row factors contribute a single reciprocal-mass
square divided by two. The remaining row factor consumes the smooth
quotient count measured at its own real dyadic left edge. -/

namespace OppermannP2.PivotSmoothRows

open Finset Real PivotSmoothCount SmoothReciprocalEnergy
open scoped Classical

noncomputable section

def suffixSlot (k : ℕ) : ℕ :=
  ⌊12*(58.08-((k:ℝ)+1))/(58.08+((k:ℝ)+1))⌋₊

/-- The actual suffix lower edge and smoothness scale give the same
quarter-mesh slot everywhere above the height anchor. -/
theorem frozen_suffix_slot {h loss : ℝ} {k : ℕ} (height : 1100 ≤ h)
    (slot : k < 37) (loss0 : 0 ≤ loss) (lossUpper : loss ≤ (k:ℝ)+1) :
    let T := exp (((0.0528*h+loss)/3)*log 2)
    (2:ℝ)^19 ≤ T ∧ (suffixSlot k:ℝ)/4*log T ≤ (0.0528*h-loss)*log 2 := by
  intro T
  have log2p : 0 < log (2:ℝ) := log_pos (by norm_num)
  let F : ℝ := (k:ℝ)+1
  have f0 : 0 ≤ F := by dsimp [F]; positivity
  have fl : F ≤ 37 := by dsimp [F]; exact_mod_cast (show k+1 ≤ 37 by omega)
  have hp : 0 < h := by linarith only [height]
  have far : 1100*loss ≤ h*F := by
    have a := mul_le_mul_of_nonneg_left lossUpper (by norm_num : (0:ℝ) ≤ 1100)
    have b := mul_le_mul_of_nonneg_right height f0
    dsimp [F] at b ⊢
    linarith only [a,b]
  have cross : (58.08-F)*(0.0528*h+loss) ≤ (0.0528*h-loss)*(58.08+F) := by
    nlinarith only [far]
  have scale : (58.08-F)/(58.08+F)*(0.0528*h+loss) ≤ 0.0528*h-loss := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by linarith only [f0])).mpr cross
  have index : (suffixSlot k:ℝ)/12 ≤ (58.08-F)/(58.08+F) := by
    unfold suffixSlot
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<12)).mpr
    dsimp [F] at fl ⊢
    rw [mul_comm _ 12,←mul_div_assoc]
    have remain : 0 ≤ 58.08-((k:ℝ)+1) := by linarith only [fl]
    exact Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) remain) (by positivity))
  constructor
  · dsimp [T]
    rw [←exp_log (show 0 < (2:ℝ)^19 by positivity),log_pow]
    apply exp_le_exp.mpr
    norm_num only [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith only [height,loss0]) log2p.le
  · dsimp [T]
    rw [log_exp, show (suffixSlot k:ℝ)/4*(((0.0528*h+loss)/3)*log 2) =
        ((suffixSlot k:ℝ)/12*(0.0528*h+loss))*log 2 by ring]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right index (by positivity)).trans scale) log2p.le

theorem pair_count {rows band : Finset ℕ} (pair : ℕ → Finset ℕ) (quotient : ℕ → ℕ)
    {N cap : ℝ} (np : 0 < N) (cap0 : 0 ≤ cap)
    (slot : ∀ m ∈ rows, pair m ∈ band.powersetCard 2)
    (factor : ∀ m ∈ rows, quotient m*(∏ q ∈ pair m,q) = m)
    (density : ∀ C ∈ band.powersetCard 2,
      count ((rows.filter (fun m => pair m = C)).image quotient) (N/((∏ q ∈ C,q:ℕ):ℝ)) ≤ cap)
    (positive : ∀ q ∈ band, 0 < q) :
    (rows.card:ℝ) ≤ N*(cap*(∑ q ∈ band,(q:ℝ)⁻¹)^2/2) := by
  let possible (C : Finset ℕ) := (rows.filter (fun m => pair m = C)).image quotient
  have point (C : Finset ℕ) (hc : C ∈ band.powersetCard 2) :
      (possible C).card ≤ (N*cap)/((∏ q ∈ C,q:ℕ):ℝ) := by
    have product : 0 < ∏ q ∈ C,q := prod_pos fun q hq => positive q ((mem_powersetCard.mp hc).1 hq)
    have base : 0 < N/((∏ q ∈ C,q:ℕ):ℝ) := div_pos np (by exact_mod_cast product)
    have quote := (div_le_iff₀ base).mp (density C hc)
    exact quote.trans_eq (by ring)
  have mass := ScoreSieveCofactorDensity.card_le_cofactor_mass rows (band.powersetCard 2)
    quotient pair possible (N*cap) slot factor
    (fun m hm => mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,rfl⟩,rfl⟩) point
  have sumCap := DistinctProductMass.mass_le band (fun q : ℕ => inv_nonneg.mpr (Nat.cast_nonneg q)) 2
  unfold DistinctProductMass.mass at sumCap
  rw [show ((Nat.factorial 2:ℕ):ℝ)=2 by norm_num [Nat.factorial_succ]] at sumCap
  refine (mass.trans (mul_le_mul_of_nonneg_left sumCap (mul_nonneg np.le cap0))).trans_eq ?_
  ring

theorem smooth_pair_count {rows band smoothPrimes : Finset ℕ}
    (pair : ℕ → Finset ℕ) (quotient : ℕ → ℕ) {N T : ℝ} (np : 0 < N)
    (ts : (2:ℝ)^19 ≤ T) (k : ℕ)
    (primes : ∀ p ∈ smoothPrimes,p.Prime ∧ Odd p ∧ (p:ℝ) ≤ T)
    (slot : ∀ m ∈ rows, pair m ∈ band.powersetCard 2)
    (factor : ∀ m ∈ rows, quotient m*(∏ q ∈ pair m,q) = m)
    (size : ∀ C ∈ band.powersetCard 2, (rows.filter (fun m => pair m = C)).Nonempty →
      (k:ℝ)/4*log T ≤ log (N/((∏ q ∈ C,q:ℕ):ℝ)))
    (support : ∀ C ∈ band.powersetCard 2,
      Supported smoothPrimes ((rows.filter (fun m => pair m = C)).image quotient)
        (N/((∏ q ∈ C,q:ℕ):ℝ)))
    (positive : ∀ q ∈ band, 0 < q) :
    (rows.card:ℝ) ≤ N*((PivotQuarterProfile.profile k:ℝ)*(∑ q ∈ band,(q:ℝ)⁻¹)^2/2) := by
  apply pair_count pair quotient np (by unfold PivotQuarterProfile.profile; positivity) slot factor _ positive
  intro C hc
  by_cases present : (rows.filter (fun m => pair m = C)).Nonempty
  · have pos : 0 < ∏ q ∈ C,q := prod_pos fun q hq => positive q ((mem_powersetCard.mp hc).1 hq)
    exact PivotQuarterProfile.box_count ts primes k (div_pos np (by exact_mod_cast pos))
      (size C hc present) (support C hc)
  have empty : rows.filter (fun m => pair m = C) = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp present
  simp only [empty,image_empty,count,card_empty,Nat.cast_zero,zero_div]
  unfold PivotQuarterProfile.profile
  positivity

#print axioms frozen_suffix_slot
#print axioms pair_count
#print axioms smooth_pair_count

end
end OppermannP2.PivotSmoothRows
