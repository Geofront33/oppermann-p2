import OppermannP2.Analytic.D8EnvelopedProfiles
import OppermannP2.Analytic.D8GroupedSpatial
import OppermannP2.Analytic.D8SignedBox
import OppermannP2.Analytic.D8RightMoments

/-! Apply the common unsigned support recursion to the original signed
lower Rosser row and to the real D8 box, without a per-box order tape. -/

namespace OppermannP2.D8EnvelopeBox

open Finset LegendreP2
open scoped Classical
open AdaptivePairHarmonic (cut)
open AdaptiveReplay (rows)
open AdaptiveD9VariableOrders.Pair (orders)
open BrunBudget (value)
open HalfTable (quarterPrefix halfTableVolume scale)
open D8EnvelopedProfiles (word)
open AdaptiveLaneDensity (bin)
open AdaptiveD9VariablePairScore (box fullLeft fullRight leftLo)
open AdaptivePairRestrictedSpatial (leftPrimes rightPrimes)
open AdaptivePairSliceScore (endpoint rightLo slices)
open D8GroupedSpatial (boxPrice)
open D8SignedBox (harmonicMoment signedPrice volumeRatio)
open private left_old from OppermannP2.Analytic.AdaptiveD9VariablePairRefund

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 500000

private theorem bracket (b : Bool) {p : ℕ} (lo : 48 ≤ p) (hi : p ≤ 69) :
    AdaptiveSupport.Brackets (quarterPrefix (cut p)) (rows (orders b) (cut p)) := by
  have cap : cut p ≤ 280 := by unfold cut; omega
  have out := AdaptiveD9IntegratedBrackets.verified_brackets (orders b) cap
  rwa [AdaptiveReplay.prefix_eq_primesBelow (by unfold cut; omega : 4 < cut p)] at out

/-- The actual density is bounded by the smaller of the common support
recursion and the squarefree density. -/
def laneBound (b : Bool) (exactThrough p level k : ℕ) : ℝ :=
  min 0.623 (value (word b exactThrough k (cut p) false level))

theorem laneBound_nonneg (b : Bool) (exactThrough p level k : ℕ) :
    0 ≤ laneBound b exactThrough p level k := by
  unfold laneBound value
  exact le_min (by norm_num) (by positivity)

theorem count (b : Bool) (exactThrough : ℕ) {p level k : ℕ}
    (lo : 48 ≤ p) (hi : p ≤ 69) (multiple : level%8=0)
    (big : 48 ≤ level/4) (fit : k ≤ 15) :
    ((bin (rows (orders b) (cut p) false level) (level/4-k)).card:ℝ) ≤
      laneBound b exactThrough p level k*(2:ℝ)^(level/4-k:ℕ) := by
  have B := bracket b lo hi
  have cap : cut p ≤ 280 := by unfold cut; omega
  have fromProfile := AdaptiveLaneDensity.of_profile
    (fun _ hp => (HalfTable.mem_quarterPrefix.mp hp).1) B false (by omega : k ≤ level/4)
    (by omega : level ≤ 4*(level/4)) _ (D8EnvelopedProfiles.sound b exactThrough k cap false level)
  have fromSquarefree := AdaptivePairD6Support.squarefree_count (j:=level) B false
    (r:=level/4-k) (by omega)
  unfold laneBound
  rw [min_mul_of_nonneg _ _ (by positivity)]
  exact le_min fromSquarefree (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using fromProfile)

/-- A single physical box with its original signed harmonic error but
spatial support given by the shared arithmetic profile. -/
theorem signed_profile_box (theta : DyadicPrimeMass.Theta4) (vol_ratio : FineD9.QuarterVolumeRatio)
    (b : Bool) {n A a Z J Y p q level : ℕ}
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (zlo : 190 ≤ Z) (zfit : Z ≤ cut p) (lo : 48 ≤ p) (hi : p ≤ 69) (pq : p < q)
    (gap : Y+cut p+cut q ≤ J) (multiple : level%8=0) (big : 48 ≤ level/4)
    (eta : ℕ → ℝ) (counts : ∀ k ∈ Icc 1 15,
      ((bin (rows (orders b) (cut p) false level) (level/4-k)).card:ℝ) ≤
        eta k*(2:ℝ)^(level/4-k:ℕ))
    {e l r : ℝ} (eFit : e ≤ 1) (ln : 0 ≤ l) (rn : 0 ≤ r)
    (relative : AdaptiveBracket.direction false * (AdaptiveSupport.harmonic
        (rows (orders b) (cut p) false level) - BlockSieve.V (quarterPrefix (cut p))) ≤
      BlockSieve.V (quarterPrefix (cut p))*e)
    (left : l ≤ ∑ p' ∈ fullLeft Z p, (p':ℝ)⁻¹) (right : r ≤ ∑ q' ∈ fullRight q, (q':ℝ)⁻¹)
    (L R : ℕ → ℝ)
    (sideLeft : ∀ j ∈ slices 1, 0 ≤ L j ∧ L j ≤
      ∑ p' ∈ FinePrimeMass.block (leftLo Z p) (endpoint (leftLo Z p) p 1 j), (p':ℝ)⁻¹)
    (sideRight : ∀ j ∈ slices 1, 0 ≤ R j ∧ R j ≤
      ∑ q' ∈ FinePrimeMass.block (rightLo q) (endpoint (rightLo q) q 1 j), (q':ℝ)⁻¹) :
    signedPrice (J-Y-(cut p+cut q):ℕ) l r (∑ j ∈ slices 1,L j) (∑ j ∈ slices 1,R j)
      (volumeRatio Z (cut p)) e (boxPrice Z a p q (q+level/4) eta) *
      halfTableVolume n Z ≤ ∑ r ∈ FineD9.ledgerPairs Z J Y with FineD9.primePairBit r = (p,q),
      SieveMass.pairRefundMass n A J Y r := by
  have B := bracket b lo hi
  convert D8SignedBox.signed_box vol_ratio (n:=n) (A:=A)
    (spatial:=boxPrice Z a p q (q+level/4) eta)
    zlo zfit (by omega) pq gap B eFit ln rn relative
    left right L R sideLeft sideRight ?_ using 1
  · apply sum_congr
    · ext r
      simp only [mem_filter]
    · intro _ _
      rfl
  intro P Q subset
  by_cases pl : P.Nonempty
  · by_cases ql : Q.Nonempty
    · obtain ⟨p₀,hp₀⟩ := pl
      obtain ⟨q₀,hq₀⟩ := ql
      have lp : P ⊆ leftPrimes p := fun p' hp' =>
        left_old zlo zfit (mem_product.mp (subset (x:=(p',q₀)) (mem_product.mpr ⟨hp',hq₀⟩))).1
      have rq : Q ⊆ rightPrimes q := fun q' hq' =>
        (mem_product.mp (subset (x:=(p₀,q')) (mem_product.mpr ⟨hp₀,hq'⟩))).2
      exact D8GroupedSpatial.spatial_le_boxPrice theta hn hA height zlo (by omega) pq (by omega)
        multiple rfl B lp rq eta counts
    · have eq := Finset.not_nonempty_iff_eq_empty.mp ql
      rw [eq]
      simpa using D8GroupedSpatial.spatial_le_boxPrice theta hn hA height zlo (by omega) pq (by omega)
        multiple rfl B (P:=∅) (Q:=∅) (empty_subset _) (empty_subset _) eta counts
  · have eq := Finset.not_nonempty_iff_eq_empty.mp pl
    rw [eq]
    simpa using D8GroupedSpatial.spatial_le_boxPrice theta hn hA height zlo (by omega) pq (by omega)
      multiple rfl B (P:=∅) (Q:=∅) (empty_subset _) (empty_subset _) eta counts

/-- The four harmonic inputs are determined by the physical sides. The
right input uses the single reciprocal Taylor error for the whole bit. -/
def leftPrefix (Z p d : ℕ) : ℝ :=
  (AdaptiveD9IntegratedReciprocal.mass (leftLo Z p) (endpoint (leftLo Z p) p 1 d):ℝ)/scale

def harmonicCredit (Z J Y p q : ℕ) (e : ℝ) : ℝ :=
  harmonicMoment (J-Y-(cut p+cut q):ℕ) (leftPrefix Z p 16) (D8RightMoments.rightPrefix q 16)
    (∑ j ∈ slices 1, leftPrefix Z p j) (∑ j ∈ slices 1, D8RightMoments.rightPrefix q j)*
      volumeRatio Z (cut p)*(1-e)

theorem box_sound (theta : DyadicPrimeMass.Theta4) (vol_ratio : FineD9.QuarterVolumeRatio)
    (b : Bool) {n A a Z J Y p q level : ℕ}
    (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (zlo : 190 ≤ Z) (zfit : Z ≤ cut p) (lo : 48 ≤ p) (hi : p ≤ 69) (pq : p < q)
    (gap : Y+cut p+cut q ≤ J) (multiple : level%8=0) (big : 48 ≤ level/4)
    (eta : ℕ → ℝ) (counts : ∀ k ∈ Icc 1 15,
      ((bin (rows (orders b) (cut p) false level) (level/4-k)).card:ℝ) ≤
        eta k*(2:ℝ)^(level/4-k:ℕ))
    {e : ℝ} (eFit : e ≤ 1)
    (relative : AdaptiveBracket.direction false * (AdaptiveSupport.harmonic
        (rows (orders b) (cut p) false level) - BlockSieve.V (quarterPrefix (cut p))) ≤
      BlockSieve.V (quarterPrefix (cut p))*e) :
    (harmonicCredit Z J Y p q e-((J-Y-(cut p+cut q):ℕ)+15/2)*
        boxPrice Z a p q (q+level/4) eta)*halfTableVolume n Z ≤
      ∑ r ∈ FineD9.ledgerPairs Z J Y with FineD9.primePairBit r = (p,q),
        SieveMass.pairRefundMass n A J Y r := by
  have left (d : ℕ) : 0 ≤ leftPrefix Z p d ∧ leftPrefix Z p d ≤
      ∑ p' ∈ FinePrimeMass.block (leftLo Z p) (endpoint (leftLo Z p) p 1 d), (p':ℝ)⁻¹ := by
    refine ⟨by unfold leftPrefix; positivity, AdaptiveD9IntegratedReciprocal.mass_sound ?_ ?_⟩
    · unfold leftLo
      omega
    · exact le_max_left ..
  have right (d : ℕ) (hd : d ≤ 16) : 0 ≤ D8RightMoments.rightPrefix q d ∧ D8RightMoments.rightPrefix q d ≤
      ∑ q' ∈ FinePrimeMass.block (rightLo q) (endpoint (rightLo q) q 1 d), (q':ℝ)⁻¹ := by
    have eq : endpoint (rightLo q) q 1 d = 16*q+d := by unfold rightLo endpoint; omega
    rw [eq]
    exact D8RightMoments.rightPrefix_sound (by omega) hd
  have leftUpper : endpoint (leftLo Z p) p 1 16=4*cut p := by unfold endpoint leftLo cut at *; omega
  have rightUpper : endpoint (rightLo q) q 1 16=4*cut q := by unfold endpoint rightLo cut; omega
  have fullL : leftPrefix Z p 16 ≤ ∑ p' ∈ fullLeft Z p, (p':ℝ)⁻¹ := by
    simpa only [leftUpper] using (left 16).2
  have fullR : D8RightMoments.rightPrefix q 16 ≤ ∑ q' ∈ fullRight q, (q':ℝ)⁻¹ := by
    simpa only [rightUpper] using (right 16 (by decide)).2
  exact signed_profile_box theta vol_ratio b hn hA height zlo zfit lo hi pq gap multiple big eta counts
    eFit (left 16).1 (right 16 (by decide)).1 relative fullL fullR _ _ (fun j _ => left j)
    (fun j hj => right j (by unfold slices at hj; have := (mem_Ico.mp hj).2; omega))

#print axioms count
#print axioms signed_profile_box
#print axioms box_sound

end
end OppermannP2.D8EnvelopeBox
