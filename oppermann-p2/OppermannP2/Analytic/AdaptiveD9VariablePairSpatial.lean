import OppermannP2.Analytic.AdaptivePairRestrictedSpatial

/-! The directed D6 pair spatial word with the actual sieve cutoff in its
half-volume normalization. -/

namespace OppermannP2.AdaptiveD9VariablePairSpatial

open Finset Real LegendreP2 BrunBudget AdaptivePairSpatialWord
open AdaptivePairD6Words (primeWord)
open AdaptivePairD6Prices (selectedPrice)
open AdaptivePairD6Rectangle (density)
open AdaptiveLaneDensity (bin)
open AdaptiveWindow (moduli)
open AdaptivePairRestrictedSpatial (leftPrimes rightPrimes)
open LegendreP2.DyadicPrimeMass (Theta4)
open HalfTable (halfTableVolume quarterPrefix)
open AdaptivePairHarmonic (cut)
open private nn plus densityNonneg levelBound tail_bound from OppermannP2.Analytic.AdaptivePairSpatialSound
open private restricted_box_bound from OppermannP2.Analytic.AdaptivePairRestrictedSpatial

noncomputable section

set_option Elab.async false

def spatialAt (Z a p q level : ℕ) (support : ℕ → ℕ) : Option ℕ := do
  let pre ← prefixPriceAt a p (q+level/4-15) (primeWord p) (primeWord q)
  let tail ← tailCostAt a p q level support (List.Ico 1 16)
  some (productWord (fractionWord (62*Z) 100) (scaleWord pre 7 2+tail))

private theorem sum_bound {Z a p q level w : ℕ} (hp : 0 < p) (hq : 0 < q)
    (big : 15 ≤ level/4) (support : ℕ → ℕ) (word : spatialAt Z a p q level support = some w) :
    (((62*Z:ℕ):ℝ)/100)*((7/2:ℝ)*AdaptivePairD6AggregatePrice.prefixPrice a p (q+(level/4-15)) (density q) +
      ∑ k ∈ Icc 1 15, selectedPrice a p (q+(level/4-k)) (density q*value (support k))) ≤ value w := by
  let pref := prefixPriceAt a p (q+level/4-15) (primeWord p) (primeWord q)
  let tail := tailCostAt a p q level support (List.Ico 1 16)
  change (do
    let pre ← pref
    let rest ← tail
    some (productWord (fractionWord (62*Z) 100) (scaleWord pre 7 2+rest))) = some w at word
  cases hpref : pref with
  | none => rw [hpref] at word; contradiction
  | some wp =>
    rw [hpref] at word
    change tail.bind (fun rest => some (productWord (fractionWord (62*Z) 100) (scaleWord wp 7 2+rest))) = some w at word
    cases htail : tail with
    | none => rw [htail] at word; contradiction
    | some wt =>
      rw [htail] at word
      rw [←Option.some.inj word]
      have hpre := AdaptivePairSpatialSound.prefix_sound_at hp (densityNonneg q) (AdaptivePairD6Round.density_le hq) hpref
      rw [show q+level/4-15=q+(level/4-15) by omega] at hpre
      have pre : (7/2:ℝ)*AdaptivePairD6AggregatePrice.prefixPrice a p (q+(level/4-15)) (density q) ≤
          value (scaleWord wp 7 2) :=
        (mul_le_mul_of_nonneg_left hpre (by norm_num)).trans
          (by simpa only [Nat.cast_ofNat] using scaleWord_sound wp 7 2 (by decide))
      have ht := tail_bound hp hq support (List.Ico 1 16) htail
      have list_eq : (List.Ico 1 16).toFinset = Icc 1 15 := by
        ext k
        simp only [List.mem_toFinset,List.Ico.mem,mem_Icc]
        omega
      rw [←List.sum_toFinset _ (List.Ico.nodup 1 16),list_eq] at ht
      have rest : (∑ k ∈ Icc 1 15, selectedPrice a p (q+(level/4-k)) (density q*value (support k))) ≤ value wt := by
        refine le_trans (le_of_eq (sum_congr rfl ?_)) ht
        intro k hk
        rw [show q+(level/4-k)=q+level/4-k by have := (mem_Icc.mp hk).2; omega]
      calc
        _ ≤ (((62*Z:ℕ):ℝ)/100)*(value (scaleWord wp 7 2)+value wt) :=
          mul_le_mul_of_nonneg_left (add_le_add pre rest) (by positivity)
        _ ≤ value (fractionWord (62*Z) 100)*(value (scaleWord wp 7 2)+value wt) :=
          mul_le_mul_of_nonneg_right (fractionWord_sound (62*Z) 100 (by decide)) (add_nonneg (nn _) (nn _))
        _ ≤ _ := by rw [←plus]; exact productWord_sound _ _

theorem sound (theta : Theta4) {n A a Z p q level w : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4) (zlo : 190 ≤ Z)
    (pmin : 47 ≤ p) (pq : p < q) (large : 15 ≤ level/4) (multiple : level%8=0)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix (cut p)) rows)
    {P Q : Finset ℕ} (left : P ⊆ leftPrimes p) (right : Q ⊆ rightPrimes q) (support : ℕ → ℕ)
    (counts : ∀ k ∈ Icc 1 15, ((bin (rows false level) (level/4-k)).card:ℝ) ≤
      value (support k)*(2:ℝ)^(level/4-k:ℕ)) (word : spatialAt Z a p q level support = some w) :
    |halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign| ≤
      AdaptiveWords.profileValue w*halfTableVolume n Z := by
  let X := sqrt ((n:ℝ)^2+2*n)
  let V := halfTableVolume n Z
  let K := ((62*Z:ℕ):ℝ)/100
  let price := (7/2:ℝ)*AdaptivePairD6AggregatePrice.prefixPrice a p (q+(level/4-15)) (density q) +
    ∑ k ∈ Icc 1 15, selectedPrice a p (q+(level/4-k)) (density q*value (support k))
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have xp : 0 < X := by dsimp [X]; positivity
  have vp : 0 ≤ V := by
    unfold V halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (LegendreP2.BlockSieve.V_pos
      (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have norm : X ≤ K*V := by
    have base := ExplicitPrimeEstimates.half_normalization (n:=n) (Z:=Z) theta hn (by omega)
    change sqrt (((n^2+2*n:ℕ):ℝ)) ≤ (31:ℝ)/50*Z*halfTableVolume n Z at base
    rw [show (31:ℝ)/50*Z = ((62*Z:ℕ):ℝ)/100 by push_cast; ring] at base
    simpa only [X,K,V,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using base
  have estimate := restricted_box_bound theta hn hA height pmin pq large (levelBound multiple)
    brackets left right (fun k => value (support k)) counts
  change _ / X ≤ price at estimate
  have pn := (div_nonneg (abs_nonneg _) xp.le).trans estimate
  have cost : K*price ≤ value w := sum_bound (by omega : 0 < p) (by omega : 0 < q) large support word
  have eq : AdaptiveWords.profileValue w = value w := by simp only [AdaptiveWords.profileValue,value,unit,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq]
  calc
    _ ≤ price*X := (div_le_iff₀ xp).mp estimate
    _ ≤ price*(K*V) := mul_le_mul_of_nonneg_left norm pn
    _ = (K*price)*V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cost vp

#print axioms sound

end
end OppermannP2.AdaptiveD9VariablePairSpatial
