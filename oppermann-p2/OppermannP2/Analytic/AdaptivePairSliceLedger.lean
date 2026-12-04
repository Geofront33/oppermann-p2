import OppermannP2.Analytic.AdaptivePairSliceScore
import OppermannP2.Analytic.AdaptiveD9PhysicalRepriced

/-! Aggregate sliced analytic refunds and the same disjoint physical boxes. -/

namespace OppermannP2.AdaptivePairSliceLedger

open Finset LegendreP2 SievePointwise FineD9
open DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)
open AdaptiveD9SharpMass (StrongTheta)
open HalfTable (halfTableVolume scale)
open AdaptiveD9RefundReuse (RefundBound)
open AdaptivePairLedger (bit analyticBoxes)
open AdaptivePairCandidates (entry rectangle)
open private P P_eq region fiber sum_fibers good from OppermannP2.Analytic.AdaptiveD9RefundByBox
open private bit_injective from OppermannP2.Analytic.AdaptivePairLedgerData
open private WeightedFirstMarked.enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

attribute [local irreducible] P Nat.primesBelow

theorem refund_of_readout {n A J Y physical result : ℕ} (positive : 1 ≤ A)
    (fee : ℕ → ℕ) (tileBoxes : Finset (ℕ×ℕ))
    (separate : Disjoint analyticBoxes tileBoxes)
    (prior : ∀ i < 614, (fee i:ℝ)*Y*halfTableVolume n 190 ≤ (scale:ℝ)*
      ∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r = ((entry i).p,(entry i).q),
        SieveMass.pairRefundMass n A J Y r)
    (physicalReadout : (physical:ℝ)*Y*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r ∈ tileBoxes,
        SieveMass.pairRefundMass n A J Y r)
    (readout : (∑ i ∈ range 614, fee i)+physical = result) :
    RefundBound J Y n A result := by
  have physicalRegion : region tileBoxes =
      (ledgerPairs 190 1957 955).filter (fun r => primePairBit r ∈ tileBoxes) := by
    rw [region, P_eq]
  rw [← physicalRegion] at physicalReadout
  have analy : ((∑ i ∈ range 614, fee i:ℕ):ℝ)*Y*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ region analyticBoxes, SieveMass.pairRefundMass n A J Y r := by
    rw [←Fin.sum_univ_eq_sum_range (fun i => fee i) 614]
    have h := sum_le_sum (s := (univ:Finset (Fin 614)))
      (fun i _ => prior i i.isLt)
    rw [←sum_mul,←sum_mul,←Nat.cast_sum,←mul_sum] at h
    rw [← P_eq] at h
    let f (b : ℕ×ℕ) := ∑ r ∈ fiber b, SieveMass.pairRefundMass n A J Y r
    have indexed : (∑ i : Fin 614, f (bit i)) = ∑ b ∈ analyticBoxes, f b := by
      unfold analyticBoxes
      exact (sum_image bit_injective.injOn).symm
    change _ ≤ (scale:ℝ)*∑ i : Fin 614, f (bit i) at h
    rw [indexed,show (∑ b ∈ analyticBoxes, f b) = _ from sum_fibers analyticBoxes _] at h
    exact h
  have disj : Disjoint (region analyticBoxes) (region tileBoxes) := by
    apply disjoint_left.mpr
    intro r ar pr
    exact disjoint_left.mp separate (mem_filter.mp (show r ∈ P.filter _ from ar)).2
      (mem_filter.mp (show r ∈ P.filter _ from pr)).2
  have actual := SieveMass.actual_refund (n := n) positive (boundary 190) J Y
    (region analyticBoxes ∪ region tileBoxes) (fun r => (r.1:ℝ)+1)
    (fun r => max 0 ((J:ℝ)-Y-(score r.1+score r.2))) (by
      intro r hr
      have old : r ∈ P := (mem_union.mp hr).elim
        (fun h => (mem_filter.mp (show r ∈ P.filter _ from h)).1)
        (fun h => (mem_filter.mp (show r ∈ P.filter _ from h)).1)
      obtain ⟨p,q,lt,lo⟩ := good old
      exact ⟨p,q,lt,lo,by linarith,le_rfl⟩)
  rw [← readout]
  unfold RefundBound
  rw [Nat.cast_add,add_mul,add_mul]
  refine (add_le_add analy physicalReadout).trans ?_
  rw [←mul_add,←sum_union disj]
  exact mul_le_mul_of_nonneg_left actual (Nat.cast_nonneg _)


open AdaptivePairHarmonic (box lower cut)
open AdaptivePairRestrictedSpatial (leftPrimes rightPrimes spatialWord spatial_sound)
open AdaptivePairSliceMass (harmonic_sound fineMass_sound cofactor)
open AdaptivePairSliceScore (endpoint slices leftLo rightLo leftBox rightBox left_subset right_subset
  leftHarmonic rightHarmonic)
open AdaptivePairWord (massWord)
open HalfTable (quarterPrefix)
open BlockSieve (V)
open AdaptiveWords (profileValue)

def price (a J Y step i : ℕ) : ℕ :=
  let c := entry i
  AdaptivePairSliceScore.refundWord J Y c.p c.q step c.error (spatialWord a i)

/-- Price any certified lower row for the specified pair box. The same fine-score
credit is valid when a higher height selects a different Rosser level. -/
theorem word_sound_of_row (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n A p q level J Y step e s : ℕ} (pmin : 47 ≤ p) (pq : p < q) (qfit : cut q ≤ 1002)
    (gap : Y+cut p+cut q ≤ J) (efit : e ≤ scale)
    {rows : Bool → ℕ → Finset (Finset ℕ)}
    (bracket : AdaptiveSupport.Brackets (quarterPrefix (cut p)) rows)
    (relative : AdaptiveBracket.direction false *
      (AdaptiveSupport.harmonic (rows false level)-V (quarterPrefix (cut p))) ≤
      V (quarterPrefix (cut p))*profileValue e)
    (spatial : ∀ {P Q : Finset ℕ}, P ⊆ leftPrimes p → Q ⊆ rightPrimes q →
      |halfTentRectangle n A ((P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)))
        (AdaptiveWindow.moduli (rows false level)) (fun _ => 1) AdaptiveWindow.sign| ≤
        profileValue s*halfTableVolume n 190) :
    (AdaptivePairSliceScore.refundWord J Y p q step e s:ℝ)*Y*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r=(p,q),
        SieveMass.pairRefundMass n A J Y r := by
  have qmin := pmin.trans pq.le
  have availability {P Q : Finset ℕ} {h : ℕ}
      (l : P ⊆ leftPrimes p) (r : Q ⊆ rightPrimes q)
      (harmonic : profileValue h*halfTableVolume n 190 ≤
        (halfRadius n:ℝ)*(∑ d ∈ (P ×ˢ Q).image (fun r => (r.1*r.2:ℕ)),(d:ℝ)⁻¹)*
          V (quarterPrefix (cut p))) :
      ((massWord h e-s:ℕ):ℝ)*halfTableVolume n 190 ≤
        (scale:ℝ)*∑ u ∈ P ×ˢ Q, cofactor n A u := by
    have sub : P ×ˢ Q ⊆ box p q := by
      intro u hu
      exact mem_product.mpr ⟨l (mem_product.mp hu).1,r (mem_product.mp hu).2⟩
    exact AdaptivePairSliceMass.available_sound _ (fun u hu => AdaptivePairHarmonic.ordered pmin pq u (sub hu))
      (fun u hu => AdaptivePairHarmonic.before_cut pmin u (sub hu)) bracket relative efit harmonic
      (spatial l r)
  have bigCut : 190 ≤ cut p := by unfold cut; omega
  have fineLeft : 760 ≤ leftLo p := by unfold leftLo lower; omega
  have fineRight : 760 ≤ rightLo q := by unfold rightLo; omega
  have leftFull : leftLo p ≤ 4*cut p := by unfold leftLo lower cut; omega
  have rightFull : rightLo q ≤ 4*cut q := by unfold rightLo cut; omega
  have base : ((massWord (AdaptiveD9SharpPairMass.word p q) e-s:ℕ):ℝ)*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ box p q, cofactor n A r :=
    availability (fun _ hr => hr) (fun _ hr => hr) (AdaptiveD9SharpPairMass.word_sound theta root strong pmin pq)
  have left (j : ℕ) (hj : j ∈ slices step) :
      ((massWord (leftHarmonic p q step j) e-s:ℕ):ℝ)*halfTableVolume n 190 ≤
        (scale:ℝ)*∑ r ∈ leftBox p q step j, cofactor n A r := by
    have sub := left_subset pmin hj
    refine availability sub (fun _ hr => hr) ?_
    apply harmonic_sound theta root bigCut
    · intro r hr
      exact AdaptivePairHarmonic.ordered pmin pq r
        (mem_product.mpr ⟨sub (mem_product.mp hr).1,(mem_product.mp hr).2⟩)
    · exact fineMass_sound root strong fineLeft (le_max_left _ _)
    · exact fineMass_sound root strong fineRight rightFull
  have right (j : ℕ) (hj : j ∈ slices step) :
      ((massWord (rightHarmonic p q step j) e-s:ℕ):ℝ)*halfTableVolume n 190 ≤
        (scale:ℝ)*∑ r ∈ rightBox p q step j, cofactor n A r := by
    have sub := right_subset qmin hj
    refine availability (fun _ hr => hr) sub ?_
    apply harmonic_sound theta root bigCut
    · intro r hr
      exact AdaptivePairHarmonic.ordered pmin pq r
        (mem_product.mpr ⟨(mem_product.mp hr).1,sub (mem_product.mp hr).2⟩)
    · exact fineMass_sound root strong fineLeft leftFull
    · exact fineMass_sound root strong fineRight (le_max_left _ _)
  have actual := AdaptivePairSliceScore.word_sound pmin pq
    gap base left right
  exact actual.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (AdaptivePairHarmonic.subset_ledger_of_fit pmin pq (le_max_left _ _) qfit)
    (fun r _ _ => mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))) (Nat.cast_nonneg _))

theorem price_sound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n A a i J Y step : ℕ} (ha : 1956 ≤ a) (height : 2^a ≤ (n^2+2*n)^4)
    (hA : A=n^2 ∨ A=n*(n+1)) (fit : i < 614) (gap : Y+700 ≤ J) :
    (price a J Y step i:ℝ)*Y*halfTableVolume n 190 ≤ (scale:ℝ)*
      ∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r = ((entry i).p,(entry i).q),
        SieveMass.pairRefundMass n A J Y r := by
  let c := entry i
  obtain ⟨pmin,pmax,pq,qmax,live,efit,_,err,_⟩ :
    AdaptivePairCandidates.checked c := AdaptivePairCandidates.all_checked fit
  have bracket := AdaptivePairError.brackets root c.penalty16 pmin pmax
  have relative := AdaptivePairError.lower_harmonic root c.penalty16 pmin pmax live
  rw [← err] at relative
  exact word_sound_of_row (p := c.p) (q := c.q) theta root strong pmin pq (by unfold cut; omega)
    (by unfold cut; omega) efit bracket relative
    (fun l r => spatial_sound theta root ha height hA fit l r)

set_option exponentiation.threshold 10000 in
theorem refund_bound_with (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n A k J Y physical result : ℕ} (ypos : 0 < Y) (gap : Y+700 ≤ J)
    (width : 2*k ≤ 3945) (height : 2^(1956+k) ≤ (n^2+2*n)^4)
    (hA : A=n^2 ∨ A=n*(n+1))
    (fee : ℕ → ℕ)
    (prior : ∀ i < 614, (fee i:ℝ)*Y*halfTableVolume n 190 ≤ (scale:ℝ)*
      ∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r = ((entry i).p,(entry i).q),
        SieveMass.pairRefundMass n A J Y r)
    (small : AdaptiveD9PhysicalRepriced.word k J Y = physical)
    (readout : (∑ i ∈ range 614, fee i)+physical = result) :
    RefundBound J Y n A result := by
  have earlier : 2^1956 ≤ (n^2+2*n)^4 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans height
  have hn := WeightedFirstMarked.enough48 earlier
  have key : (n+1)^2-1 = n^2+2*n := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring, Nat.add_sub_cancel]
  have positive : 1 ≤ A := by
    have np : 0 < n := (by decide : 0 < (2:ℕ)^48).trans_le hn
    rcases hA with rfl | rfl <;> exact Nat.succ_le_of_lt (by positivity)
  exact refund_of_readout positive fee AdaptiveD9Physical1972.boxes AdaptiveD9Physical1972.disjoint
    prior (small ▸ AdaptiveD9PhysicalRepriced.word_sound theta root strong width ypos
      (by omega) hn (key.symm ▸ height)) readout


set_option exponentiation.threshold 10000 in
theorem refund_bound (theta : Theta4) (root : ThetaRoot) (strong : StrongTheta)
    {n A k J Y step physical result : ℕ} (ypos : 0 < Y) (gap : Y+700 ≤ J)
    (width : 2*k ≤ 3945) (height : 2^(1956+k) ≤ (n^2+2*n)^4)
    (hA : A=n^2 ∨ A=n*(n+1))
    (fee : ℕ → ℕ) (shape : fee = price (1956+k) J Y step)
    (small : AdaptiveD9PhysicalRepriced.word k J Y = physical)
    (readout : (∑ i ∈ range 614, fee i)+physical = result) :
    RefundBound J Y n A result := by
  refine refund_bound_with theta root strong ypos gap width height hA fee (fun i hi => ?_) small readout
  rw [shape]
  exact price_sound theta root strong (by omega) height hA hi gap

#print axioms refund_bound

end OppermannP2.AdaptivePairSliceLedger
