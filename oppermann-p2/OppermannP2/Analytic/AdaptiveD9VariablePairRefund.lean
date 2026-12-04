import OppermannP2.Analytic.AdaptiveD9VariablePairScore
import OppermannP2.Analytic.AdaptiveD9VariablePairSpatial
import OppermannP2.Analytic.AdaptiveD9VariablePhysical

/-! Convert a certified Rosser bracket and its directed support counts
into a refund in one actual prime-pair box. -/

namespace OppermannP2.AdaptiveD9VariablePairRefund

open Finset LegendreP2
open LegendreP2.DyadicPrimeMass (Theta4 boundary)
open LegendreP2.BlockSieve (V)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open AdaptiveD9VariablePairScore
open AdaptiveD9VariablePairMass (harmonicWord harmonic_sound available_sound)
open AdaptivePairHarmonic (cut lower)
open AdaptivePairRestrictedSpatial (leftPrimes rightPrimes)
open AdaptivePairSliceMass (cofactor fineMass_sound)
open AdaptivePairSliceScore (endpoint rightLo slices)
open AdaptivePairWord (massWord)
open AdaptiveWords (profileValue)
open AdaptiveLaneDensity (bin)
open HalfTable (quarterPrefix halfTableVolume scale)
open private mass_sound from OppermannP2.Analytic.AdaptiveD9SharpPairMass
open private boundary_le_pair_cap from OppermannP2.D9Ledger
open private clipped_prime_facts from OppermannP2.Analytic.AdaptivePairD6AggregatePrice
open private endpoint_le smaller_block from OppermannP2.Analytic.AdaptivePairSliceScore

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1800000

private theorem screen {Z p : ℕ} (fit : Z ≤ cut p) : leftLo Z p ≤ 4*cut p := by
  unfold leftLo cut at *
  omega

private theorem left_old {Z p : ℕ} (zlo : 190 ≤ Z) (zfit : Z ≤ cut p) : fullLeft Z p ⊆ leftPrimes p := by
  intro x hx
  have before : 4*lower p ≤ leftLo Z p := by unfold leftLo lower; omega
  have above : 16 < 4*lower p := by unfold lower; omega
  obtain ⟨prime,lo,hi⟩ := (FinePrimeMass.mem_block (by unfold leftLo; omega : 16<leftLo Z p) (screen zfit)).mp hx
  exact (FinePrimeMass.mem_block above (before.trans (screen zfit))).mpr
    ⟨prime,(FineD9.boundary_mono before).trans lo,hi⟩

private theorem old_box {Z p q : ℕ} (zlo : 190 ≤ Z) (zfit : Z ≤ cut p) :
    box Z p q ⊆ AdaptivePairHarmonic.box p q := by
  intro x hx
  obtain ⟨l,r⟩ := mem_product.mp hx
  exact mem_product.mpr ⟨left_old zlo zfit l,r⟩

private theorem in_ledger {Z p q J Y : ℕ} (zlo : 190 ≤ Z) (zfit : Z ≤ cut p)
    (hp : 47 ≤ p) (pq : p < q) (gap : Y+cut p+cut q ≤ J) :
    box Z p q ⊆ (FineD9.ledgerPairs Z J Y).filter (fun r => FineD9.primePairBit r = (p,q)) := by
  intro x hx
  obtain ⟨l,r⟩ := mem_product.mp hx
  have pLo : 16 < leftLo Z p := by unfold leftLo; omega
  have qLo : 16 < rightLo q := by unfold rightLo; omega
  have qfit : rightLo q ≤ 4*cut q := by unfold rightLo cut; omega
  have pFact := (FinePrimeMass.mem_block pLo (screen zfit)).mp l
  have qFact := (FinePrimeMass.mem_block qLo qfit).mp r
  have pBox := (clipped_prime_facts (k:=p) pLo (screen zfit) (by unfold leftLo; omega)
    (by unfold cut; omega)).1 l
  have qBox := (clipped_prime_facts (k:=q) qLo qfit le_rfl (by unfold cut; omega)).1 r
  have ord := (AdaptivePairHarmonic.ordered hp pq x (old_box zlo zfit hx)).2.2
  have lp := pFact.2.2.trans_le (boundary_le_pair_cap (J:=J) (Y:=Y) (by omega : 4*cut p ≤ 4*(J-Y)))
  have lq := qFact.2.2.trans_le (boundary_le_pair_cap (J:=J) (Y:=Y) (by omega : 4*cut q ≤ 4*(J-Y)))
  have min := (FineD9.boundary_mono (show 4*Z ≤ leftLo Z p by unfold leftLo; omega)).trans pFact.2.1
  have pBit := Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp pBox).1
    (by rw [pow_succ,Nat.mul_comm]; exact (mem_Ico.mp pBox).2)
  have qBit := Nat.log_eq_of_pow_le_of_lt_pow (mem_Ico.mp qBox).1
    (by rw [pow_succ,Nat.mul_comm]; exact (mem_Ico.mp qBox).2)
  refine mem_filter.mpr ⟨?_,Prod.ext pBit qBit⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_primesBelow.mpr ⟨by exact_mod_cast lp,pFact.1⟩,
    Nat.mem_primesBelow.mpr ⟨by exact_mod_cast lq,qFact.1⟩⟩,ord,by rwa [←FineD9.boundary_quarter]⟩

theorem of_counts (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n A a Z J Y p q lev step e s : ℕ} (hn : 1999 ≤ n) (hA : A=n^2 ∨ A=n*(n+1))
    (height : 2^a ≤ (n^2+2*n)^4) (zlo : 190 ≤ Z) (zfit : Z ≤ cut p) (pmin : 47 ≤ p) (pq : p < q)
    (gap : Y+cut p+cut q ≤ J) (large : 15 ≤ lev/4) (multiple : lev%8=0) (efit : e ≤ scale)
    {rows : Bool → ℕ → Finset (Finset ℕ)} (brackets : AdaptiveSupport.Brackets (quarterPrefix (cut p)) rows)
    (relative : AdaptiveBracket.direction false * (AdaptiveSupport.harmonic (rows false lev) - V (quarterPrefix (cut p))) ≤
      V (quarterPrefix (cut p))*profileValue e) (support : ℕ → ℕ)
    (counts : ∀ k ∈ Icc 1 15, ((bin (rows false lev) (lev/4-k)).card:ℝ) ≤
      BrunBudget.value (support k)*(2:ℝ)^(lev/4-k:ℕ))
    (spatial : AdaptiveD9VariablePairSpatial.spatialAt Z a p q lev support = some s) :
    (refundWord Z J Y p q step e s:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ FineD9.ledgerPairs Z J Y with FineD9.primePairBit r=(p,q),
        SieveMass.pairRefundMass n A J Y r := by
  have near := left_old (p:=p) zlo zfit
  have available {P Q : Finset ℕ} {m l : ℕ} (left : P ⊆ fullLeft Z p) (right : Q ⊆ fullRight q)
      (ml : (m:ℝ)/scale ≤ ∑ p ∈ P,(p:ℝ)⁻¹) (ll : (l:ℝ)/scale ≤ ∑ q ∈ Q,(q:ℝ)⁻¹) :
      ((massWord (harmonicWord Z (cut p) m l) e-s:ℕ):ℝ)*halfTableVolume n Z ≤
        (scale:ℝ)*∑ r ∈ P×ˢQ,cofactor n A r := by
    have use : P×ˢQ ⊆ AdaptivePairHarmonic.box p q := by
      intro r hr
      obtain ⟨l,r⟩ := mem_product.mp hr
      exact mem_product.mpr ⟨near (left l),right r⟩
    have ordered r hr := AdaptivePairHarmonic.ordered pmin pq r (use hr)
    exact available_sound _ ordered (fun r hr => AdaptivePairHarmonic.before_cut pmin r (use hr))
      brackets relative efit (harmonic_sound theta root zlo zfit ordered ml ll)
      (AdaptiveD9VariablePairSpatial.sound theta hn hA height zlo pmin pq large multiple brackets
        (left.trans near) right support counts spatial)
  have qmin := pmin.trans pq.le
  have basic : ((massWord (baseWord Z p q) e-s:ℕ):ℝ)*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ box Z p q,cofactor n A r :=
    available (fun _ h => h) (fun _ h => h) (mass_sound root strong (zlo.trans (le_max_left ..)) (by unfold cut at *; omega))
      (by simpa only [rightLo,show 4*(4*q)=16*q by omega] using
        mass_sound root strong (by omega : 190 ≤ 4*q) (by unfold cut; omega : 4*q ≤ cut q))
  have left (j : ℕ) (hj : j ∈ slices step) :
      ((massWord (leftWord Z p q step j) e-s:ℕ):ℝ)*halfTableVolume n Z ≤
        (scale:ℝ)*∑ r ∈ leftSlice Z p q step j,cofactor n A r := by
    refine available (fun x hx => ?_) (fun _ h => h)
      (fineMass_sound root strong (by unfold leftLo; omega) (le_max_left ..))
      (fineMass_sound root strong (by unfold rightLo; omega) (by unfold rightLo cut; omega))
    have leftLe : endpoint (leftLo Z p) p step j ≤ 4*cut p :=
      (endpoint_le (bit:=p) (by unfold leftLo cut at *; omega) hj).trans_eq (by unfold cut; omega)
    exact smaller_block (by unfold leftLo; omega) (le_max_left ..) leftLe hx
  have right (j : ℕ) (hj : j ∈ slices step) :
      ((massWord (rightWord Z p q step j) e-s:ℕ):ℝ)*halfTableVolume n Z ≤
        (scale:ℝ)*∑ r ∈ rightSlice Z p q step j,cofactor n A r := by
    exact available (fun _ h => h) (fun r hr => AdaptivePairSliceScore.right_subset qmin hj hr)
      (fineMass_sound root strong (by unfold leftLo; omega) (screen zfit))
      (fineMass_sound root strong (by unfold rightLo; omega) (le_max_left ..))
  refine (word_sound zlo zfit pmin pq gap basic left right).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (in_ledger zlo zfit pmin pq gap)
    (fun r _ _ => mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))) (Nat.cast_nonneg _)

#print axioms of_counts

end
end OppermannP2.AdaptiveD9VariablePairRefund
