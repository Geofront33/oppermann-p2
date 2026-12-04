import OppermannP2.Analytic.AdaptivePairFreshSpatial

/-! The same D6 words apply to further subsets of either prime axis. -/

namespace OppermannP2.AdaptivePairRestrictedSpatial

open Finset Real LegendreP2
open AdaptivePairD6Prices AdaptivePairAggregation
open AdaptivePairD6Rectangle (density)
open AdaptivePairD6AggregatePrice (prefixPrice prefix_actual)
open AdaptiveLaneDensity (bin)
open AdaptiveWindow (moduli)
open AdaptiveSupport (Brackets)
open HalfTable (quarterPrefix halfTableVolume)
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptivePairHarmonic (lower cut box)
open AdaptivePairSpatialWord (spatialAt)
open AdaptivePairSpatialSound (spatial_sum_bound_at)
open AdaptivePairCandidates (entry all_checked)
open AdaptivePairSpatialData (atBin all_spatial_words)
open BrunBudget (value unit)
open private clipped_prime_facts from OppermannP2.Analytic.AdaptivePairD6AggregatePrice
open private levelBound from OppermannP2.Analytic.AdaptivePairSpatialSound
open private AdaptiveFirstLedger.enough_height from OppermannP2.Analytic.AdaptiveFirstLedger

noncomputable section

set_option Elab.async false
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000

abbrev leftPrimes (p : ℕ) := FinePrimeMass.block (4*lower p) (4*cut p)
abbrev rightPrimes (q : ℕ) := FinePrimeMass.block (16*q) (4*cut q)

private theorem on_restricted_box {n A p q j B : ℕ} (pmin : 47 ≤ p) (pqlt : p < q)
    (big : 2 ≤ B) (level : j ≤ 4*B)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (cut p)) rows) {P Q : Finset ℕ}
    (left : P ⊆ leftPrimes p) (right : Q ⊆ rightPrimes q) :
    halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false j)) (fun _ => 1) AdaptiveWindow.sign =
      ∑ r ∈ range B, binRectangle n A P Q (rows false j) q r := by
  have facts (x : ℕ) (hx : x ∈ Q) : x.Prime ∧ boundary (cut p) ≤ (x:ℝ) := by
    have good := (FinePrimeMass.mem_block (by omega : 16 < 16*q)
      (by unfold cut; omega : 16*q ≤ 4*cut q)).mp (right hx)
    refine ⟨good.1,?_⟩
    rw [← FineD9.boundary_quarter]
    exact (FineD9.boundary_mono (show 4*cut p ≤ 16*q by unfold cut; omega)).trans good.2.1
  have noDvd (x : ℕ) (hx : x ∈ Q) (d : ℕ) (hd : d ∈ moduli (rows false j)) : ¬x ∣ d := by
    intro dv
    exact ((AdaptivePairAxis.smooth_moduli brackets false j hd).2 x (facts x hx).1 dv).not_ge (facts x hx).2
  have positive (d : ℕ) (hd : d ∈ moduli (rows false j)) :=
    (AdaptivePairAxis.smooth_moduli brackets false j hd).1
  have ordered (r : ℕ×ℕ) (hr : r ∈ P ×ˢ Q) :=
    AdaptivePairHarmonic.ordered pmin pqlt r
      (mem_product.mpr ⟨left (mem_product.mp hr).1,right (mem_product.mp hr).2⟩)
  rw [AdaptivePairAxis.regroup ordered (fun x hx => (facts x hx).1) positive noDvd]
  apply sum_bins _ _ _ (fun x hx => (facts x hx).1) noDvd
  intro d hd
  exact (Nat.log2_lt (positive d hd).ne').mpr (AdaptivePairDensity.dlt brackets false level big hd)

private theorem restricted_box_bound (theta : Theta4) {n A a p q j B : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (pmin : 47 ≤ p) (pqlt : p < q) (big : 15 ≤ B) (level : j ≤ 4*B)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows)
    {P Q : Finset ℕ} (left : P ⊆ leftPrimes p) (right : Q ⊆ rightPrimes q)
    (eta : ℕ → ℝ)
    (counts : ∀ k ∈ Icc 1 15, ((bin (rows false j) (B-k)).card:ℝ) ≤ eta k*(2:ℝ)^(B-k:ℕ)) :
    |halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false j)) (fun _ => 1) AdaptiveWindow.sign|/height n ≤
      (7/2:ℝ)*prefixPrice a p (q+(B-15)) (density q) +
        ∑ k ∈ Icc 1 15, selectedPrice a p (q+(B-k)) (density q*eta k) := by
  have qmin := pmin.trans pqlt.le
  have pp := clipped_prime_facts (k := p)
    (show 16 < 4*AdaptivePairHarmonic.lower p by unfold AdaptivePairHarmonic.lower; omega)
    (show 4*AdaptivePairHarmonic.lower p ≤ 4*AdaptivePairHarmonic.cut p by
      unfold AdaptivePairHarmonic.lower AdaptivePairHarmonic.cut; omega)
    (show 16*p ≤ 4*AdaptivePairHarmonic.lower p by unfold AdaptivePairHarmonic.lower; omega)
    (show 4*AdaptivePairHarmonic.cut p ≤ 16*(p+1) by unfold AdaptivePairHarmonic.cut; omega)
  have qq := clipped_prime_facts (k := q)
    (show 16 < 16*q by omega)
    (show 16*q ≤ 4*AdaptivePairHarmonic.cut q by unfold AdaptivePairHarmonic.cut; omega)
    le_rfl
    (show 4*AdaptivePairHarmonic.cut q ≤ 16*(q+1) by unfold AdaptivePairHarmonic.cut; omega)
  have positive (d : ℕ) (hd : d ∈ moduli (rows false j)) :=
    (AdaptivePairAxis.smooth_moduli brackets false j hd).1
  have hp : 0 < height n := by
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    unfold height
    positivity
  rw [on_restricted_box pmin pqlt (by omega : 2 ≤ B) level brackets left right]
  let cost := fun b => |binRectangle n A P Q (rows false j) q b|/height n
  refine (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hp.le).trans ?_
  change (∑ b ∈ range B, |binRectangle n A P Q (rows false j) q b|)/height n ≤ _
  rw [sum_div]
  change (∑ b ∈ range B, cost b) ≤ _
  rw [← sum_range_add_sum_Ico cost (Nat.sub_le B 15),last_fifteen_eq B big]
  have front := prefix_actual (L := B-15) theta hn hA score pmin qmin
    (left.trans pp.1) (right.trans qq.1) (fun x h => pp.2 x (left h)) (fun x h => qq.2 x (right h)) positive
  apply add_le_add front
  apply sum_le_sum
  intro k hk
  exact selected_bound theta hn hA score pmin qmin (left.trans pp.1) (right.trans qq.1) (fun x h => pp.2 x (left h)) (fun x h => qq.2 x (right h)) positive (counts k hk)

private theorem spatial_bound_of_counts (theta : Theta4) {n A a p q level w : ℕ}
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^a ≤ (n^2+2*n)^4) (pmin : 47 ≤ p) (pqlt : p < q)
    (big : 15 ≤ level/4) (lev : level % 8 = 0)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (brackets : Brackets (quarterPrefix (AdaptivePairHarmonic.cut p)) rows)
    {P Q : Finset ℕ} (left : P ⊆ leftPrimes p) (right : Q ⊆ rightPrimes q)
    (support : ℕ → ℕ)
    (counts : ∀ k ∈ Icc 1 15, ((bin (rows false level) (level/4-k)).card:ℝ) ≤
      value (support k)*(2:ℝ)^(level/4-k:ℕ))
    (word : spatialAt a p q level support = some w) :
    |halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)))
      (moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign|
      ≤ AdaptiveWords.profileValue w*halfTableVolume n 190 := by
  let X := sqrt ((n:ℝ)^2+2*n)
  let V := halfTableVolume n 190
  let K := ((62*190:ℕ):ℝ)/100
  let price := (7/2:ℝ)*AdaptivePairD6AggregatePrice.prefixPrice a p (q+(level/4-15)) (density q) +
    ∑ k ∈ Icc 1 15, selectedPrice a p (q+(level/4-k)) (density q*value (support k))
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have xp : 0 < X := by dsimp [X]; positivity
  have vp : 0 ≤ V := by
    unfold V halfTableVolume
    exact mul_nonneg (Nat.cast_nonneg _) (LegendreP2.BlockSieve.V_pos
      (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1)).le
  have norm : X ≤ K*V := by
    have base := ExplicitPrimeEstimates.half_normalization (n := n) (Z := 190) theta hn (by decide)
    change sqrt (((n^2+2*n:ℕ):ℝ)) ≤ (31:ℝ)/50*190*halfTableVolume n 190 at base
    simpa only [X,K,V,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      show (31:ℝ)/50*190 = (62*190:ℝ)/100 by norm_num] using base
  have estimate := restricted_box_bound theta hn hA score pmin pqlt big
    (levelBound lev) brackets left right (fun k => value (support k)) counts
  change _ / X ≤ price at estimate
  have pn := (div_nonneg (abs_nonneg _) xp.le).trans estimate
  have cost : K*price ≤ value w := spatial_sum_bound_at
    (by omega : 0 < p) (by omega : 0 < q) big support word
  have eq : AdaptiveWords.profileValue w = value w := by simp only [AdaptiveWords.profileValue,value,unit,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq]
  calc
    _ ≤ price*X := (div_le_iff₀ xp).mp estimate
    _ ≤ price*(K*V) := mul_le_mul_of_nonneg_left norm pn
    _ = (K*price)*V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cost vp


/-- Any successful spatial price can be used at its own height. The chosen
Rosser row and every support count have already been certified. -/
theorem candidate_sound (theta : Theta4) (root : ThetaRoot) {n A a i w : ℕ}
    (hn : 1999 ≤ n) (height : 2^a ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1)) (fit : i < 614)
    {P Q : Finset ℕ} (left : P ⊆ leftPrimes (entry i).p) (right : Q ⊆ rightPrimes (entry i).q)
    (priced : AdaptivePairFreshSpatial.candidate a i = some w) :
    let c := entry i
    |halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)))
      (moduli ((AdaptiveReplay.rows (AdaptivePairOrders.orders c.penalty16) (cut c.p)) false c.level))
      (fun _ => 1) AdaptiveWindow.sign| ≤ AdaptiveWords.profileValue w*halfTableVolume n 190 := by
  dsimp only
  let c := entry i
  obtain ⟨pmin,pmax,pq,_,_,_,_,_,_⟩ := all_checked fit
  have oldWord := all_spatial_words fit
  have big := AdaptivePairCandidateCounts.lastBit_ge fit
  have bracket := AdaptivePairError.brackets root c.penalty16 pmin pmax
  refine spatial_bound_of_counts theta hn hA height pmin pq (by omega) oldWord.2.1 bracket
    left right (fun k => (atBin i k).2) ?_ priced
  intro k hk
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using AdaptivePairCandidateCounts.counts root fit hk

/-- When only the original candidate is available, it still prices every
restricted rectangle at its certified lower height. -/
def spatialWord (a i : ℕ) : ℕ :=
  (AdaptivePairFreshSpatial.candidate a i).getD (entry i).spatial

theorem spatial_sound (theta : Theta4) (root : ThetaRoot) {n A a i : ℕ}
    (ha : 1956 ≤ a) (height : 2^a ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1)) (fit : i < 614)
    {P Q : Finset ℕ} (left : P ⊆ leftPrimes (entry i).p) (right : Q ⊆ rightPrimes (entry i).q) :
    let c := entry i
    |halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)))
      (moduli ((AdaptiveReplay.rows (AdaptivePairOrders.orders c.penalty16) (cut c.p)) false c.level)) (fun _ => 1) AdaptiveWindow.sign| ≤
      AdaptiveWords.profileValue (spatialWord a i)*halfTableVolume n 190 := by
  dsimp only
  have old : 2^1956 ≤ (n^2+2*n)^4 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans height
  let c := entry i
  obtain ⟨pmin,pmax,pq,_,_,_,_,_,_⟩ := all_checked fit
  have oldWord := all_spatial_words fit
  have big := AdaptivePairCandidateCounts.lastBit_ge fit
  have bracket := AdaptivePairError.brackets root c.penalty16 pmin pmax
  have count : ∀ k ∈ Icc 1 15, ((bin ((AdaptiveReplay.rows (AdaptivePairOrders.orders c.penalty16) (cut c.p)) false c.level)
      (c.level/4-k)).card:ℝ) ≤ value (atBin i k).2*(2:ℝ)^(c.level/4-k:ℕ) := by
    intro k hk
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using AdaptivePairCandidateCounts.counts root fit hk
  cases priced : AdaptivePairFreshSpatial.candidate a i with
  | none =>
    rw [spatialWord,priced,Option.getD_none]
    exact spatial_bound_of_counts theta (AdaptiveFirstLedger.enough_height old) hA old pmin pq
      (by omega) oldWord.2.1 bracket left right (fun k => (atBin i k).2) count oldWord.1
  | some w =>
    rw [spatialWord,priced,Option.getD_some]
    exact spatial_bound_of_counts theta (AdaptiveFirstLedger.enough_height old) hA height pmin pq
      (by omega) oldWord.2.1 bracket left right (fun k => (atBin i k).2) count priced

end
end OppermannP2.AdaptivePairRestrictedSpatial
