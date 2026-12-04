import OppermannP2.Analytic.AdaptiveD9IntegratedReciprocal

/-! Integrated reciprocal bounds for all signed support boxes in the D9
analytic refund, including both families of score slices. -/

namespace OppermannP2.AdaptiveD9CompactPairCredit

open Finset LegendreP2
open LegendreP2.BlockSieve (V)
open AdaptivePairHarmonic (cut lower)
open AdaptivePairRestrictedSpatial (leftPrimes rightPrimes)
open AdaptivePairSliceMass (cofactor)
open AdaptivePairSliceScore (endpoint rightLo slices)
open AdaptiveD9VariablePairScore (leftLo box leftSlice rightSlice fullLeft fullRight left_subset right_subset)
open AdaptiveD9VariablePairMass (harmonicWord available_sound)
open AdaptiveD9IntegratedReciprocal (mass mass_sound harmonic_sound)
open AdaptivePairWord (massWord)
open AdaptiveWords (profileValue)
open AdaptiveLaneDensity (bin)
open HalfTable (quarterPrefix halfTableVolume scale)
open private left_old in_ledger from OppermannP2.Analytic.AdaptiveD9VariablePairRefund
open private score_bound from OppermannP2.Analytic.AdaptiveD9VariablePairScore
open private floor_charge endpoint_le smaller_block from OppermannP2.Analytic.AdaptivePairSliceScore
open private volume_nonneg' from OppermannP2.FineD9Pairs

noncomputable section

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

private def baseWord (Z p q : ℕ) : ℕ := harmonicWord Z (cut p)
  (mass (leftLo Z p) (4*cut p)) (mass (rightLo q) (4*cut q))

private def leftWord (Z p q step j : ℕ) : ℕ := harmonicWord Z (cut p)
  (mass (leftLo Z p) (endpoint (leftLo Z p) p step j)) (mass (rightLo q) (4*cut q))

private def rightWord (Z p q step j : ℕ) : ℕ := harmonicWord Z (cut p)
  (mass (leftLo Z p) (4*cut p)) (mass (rightLo q) (endpoint (rightLo q) q step j))

def refundWord (Z J Y p q step e s : ℕ) : ℕ :=
  let base := (massWord (baseWord Z p q) e-s)*(J-Y-(cut p+cut q))/Y
  let l := fun j => (massWord (leftWord Z p q step j) e-s)*step/(4*Y)
  let r := fun j => (massWord (rightWord Z p q step j) e-s)*step/(4*Y)
  base + (∑ j ∈ slices step, l j) + ∑ j ∈ slices step, r j

private theorem word_sound {n A Z p q step e s J Y : ℕ}
    (zlo : 190 ≤ Z) (zfit : Z ≤ cut p) (hp : 47 ≤ p) (pq : p < q) (gap : Y+cut p+cut q ≤ J)
    (base : ((massWord (baseWord Z p q) e-s:ℕ):ℝ)*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ box Z p q, cofactor n A r)
    (left : ∀ j ∈ slices step, ((massWord (leftWord Z p q step j) e-s:ℕ):ℝ)*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ leftSlice Z p q step j, cofactor n A r)
    (right : ∀ j ∈ slices step, ((massWord (rightWord Z p q step j) e-s:ℕ):ℝ)*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ rightSlice Z p q step j, cofactor n A r) :
    (refundWord Z J Y p q step e s:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ box Z p q, SieveMass.pairRefundMass n A J Y r := by
  let I := slices step
  let V := halfTableVolume n Z
  let g := J-Y-(cut p+cut q)
  let B := (massWord (baseWord Z p q) e-s)*g/Y
  let L (j : ℕ) := (massWord (leftWord Z p q step j) e-s)*step/(4*Y)
  let R (j : ℕ) := (massWord (rightWord Z p q step j) e-s)*step/(4*Y)
  let b := (g:ℝ)*(∑ r ∈ box Z p q, cofactor n A r)
  let l (j : ℕ) := (step:ℝ)/4*(∑ r ∈ leftSlice Z p q step j, cofactor n A r)
  let r (j : ℕ) := (step:ℝ)/4*(∑ r ∈ rightSlice Z p q step j, cofactor n A r)
  have Vn : 0 ≤ V := volume_nonneg' n Z
  have base' : (B:ℝ)*Y*V ≤ (scale:ℝ)*b := by
    have low := floor_charge (Y:=Y) (f:=1) (c:=g) (by decide) Vn base
    rw [Nat.one_mul,Nat.cast_one,div_one] at low
    exact low
  have left' (j : ℕ) (hj : j∈I) : (L j:ℝ)*Y*V ≤ (scale:ℝ)*l j :=
    floor_charge (Y:=Y) (f:=4) (c:=step) (by decide) Vn (left j hj)
  have right' (j : ℕ) (hj : j∈I) : (R j:ℝ)*Y*V ≤ (scale:ℝ)*r j :=
    floor_charge (Y:=Y) (f:=4) (c:=step) (by decide) Vn (right j hj)
  have eq (f : ℕ → ℕ) : ((∑ j ∈ I, f j:ℕ):ℝ)*Y*V = ∑ j ∈ I, (f j:ℝ)*Y*V := by
    rw [Nat.cast_sum,sum_mul,sum_mul]
  change ((B+(∑ j ∈ I,L j)+(∑ j ∈ I,R j):ℕ):ℝ)*Y*V ≤ _
  calc
    _ = (B:ℝ)*Y*V + (∑ j ∈ I,(L j:ℝ)*Y*V) + ∑ j ∈ I,(R j:ℝ)*Y*V := by
      rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul,add_mul,add_mul,eq L,eq R]
    _ ≤ (scale:ℝ)*b + (∑ j ∈ I,(scale:ℝ)*l j) + ∑ j ∈ I,(scale:ℝ)*r j :=
      add_le_add (add_le_add base' (sum_le_sum left')) (sum_le_sum right')
    _ = (scale:ℝ)*(b+(∑ j ∈ I,l j)+(∑ j ∈ I,r j)) := by rw [mul_add,mul_add,mul_sum,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (score_bound zlo zfit hp pq gap) (Nat.cast_nonneg _)


theorem of_counts {n A a Z J Y p q lev step e s : ℕ} (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (height : 2^a ≤ (n^2+2*n)^4)
    (zlo : 190 ≤ Z) (zfit : Z ≤ cut p) (pmin : 47 ≤ p) (pq : p < q)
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
      brackets relative efit (harmonic_sound zlo zfit ordered ml ll)
      (AdaptiveD9VariablePairSpatial.sound CompactThetaCount.theta4 hn hA height zlo pmin pq large multiple brackets
        (left.trans near) right support counts spatial)
  have leftLoMin : 760 ≤ leftLo Z p := by unfold leftLo; omega
  have rightLoMin : 760 ≤ rightLo q := by unfold rightLo; omega
  have leftFits : leftLo Z p ≤ 4*cut p := by unfold leftLo cut at *; omega
  have rightFits : rightLo q ≤ 4*cut q := by unfold rightLo cut; omega
  have basic : ((massWord (baseWord Z p q) e-s:ℕ):ℝ)*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ box Z p q,cofactor n A r :=
    available (fun _ h => h) (fun _ h => h) (mass_sound leftLoMin leftFits) (mass_sound rightLoMin rightFits)
  have left (j : ℕ) (hj : j ∈ slices step) :
      ((massWord (leftWord Z p q step j) e-s:ℕ):ℝ)*halfTableVolume n Z ≤
        (scale:ℝ)*∑ r ∈ leftSlice Z p q step j,cofactor n A r := by
    refine available (fun x hx => ?_) (fun _ h => h)
      (mass_sound leftLoMin (le_max_left ..)) (mass_sound rightLoMin rightFits)
    have lower : leftLo Z p ≤ 16*(p+1) := by unfold leftLo cut at *; omega
    have h := (endpoint_le lower hj).trans_eq (by unfold cut; omega : 16*(p+1)=4*cut p)
    exact smaller_block (by unfold leftLo; omega : 16<leftLo Z p) (le_max_left ..) h hx
  have right (j : ℕ) (hj : j ∈ slices step) :
      ((massWord (rightWord Z p q step j) e-s:ℕ):ℝ)*halfTableVolume n Z ≤
        (scale:ℝ)*∑ r ∈ rightSlice Z p q step j,cofactor n A r := by
    exact available (fun _ h => h) (fun r hr => AdaptivePairSliceScore.right_subset (pmin.trans pq.le) hj hr)
      (mass_sound leftLoMin leftFits) (mass_sound rightLoMin (le_max_left ..))
  refine (word_sound zlo zfit pmin pq gap basic left right).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ (fun r _ _ =>
    mul_nonneg (le_max_left _ _) (SieveMass.cofactorMass_nonneg ..))) (Nat.cast_nonneg _)
  intro r hr
  let test (x : ℕ×ℕ) := FineD9.primePairBit x=(p,q)
  let ledgerSet := FineD9.ledgerPairs Z J Y
  have member := in_ledger zlo zfit pmin pq gap hr
  have h : r ∈ @filter _ test (fun x => instDecidableEqProd (FineD9.primePairBit x) (p,q)) ledgerSet := member
  rw [filter_congr_decidable] at h
  exact h

#print axioms word_sound
#print axioms of_counts

end
end OppermannP2.AdaptiveD9CompactPairCredit
