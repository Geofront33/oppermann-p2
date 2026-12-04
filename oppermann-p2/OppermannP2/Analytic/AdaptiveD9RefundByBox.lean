import OppermannP2.Analytic.AdaptiveD9RefundGrowth

/-! Increase the old refund using the lower prime scores of each
certified analytic box and a common bound for the physical boxes. -/

namespace OppermannP2.AdaptiveD9RefundByBox

open Finset LegendreP2 SievePointwise FineD9
open DyadicPrimeMass (Theta4 boundary boundary_log)
open ExplicitPrimeEstimates (ThetaRoot)
open HalfTable (scale halfTableVolume)
open AdaptivePairCandidates (entry all_checked)
open AdaptivePairLedger (analyticBoxes physicalBoxes bit disjoint_boxes physical_sum)
open AdaptiveD9RefundReuse (pairWord RefundBound)
open FirstD9PhysicalRefund (boxWord)
open private pair_sound from OppermannP2.Analytic.AdaptiveD9RefundReuse
open private bit_injective from OppermannP2.Analytic.AdaptivePairLedgerData
open private fine_cutoff quarter_cutoff from OppermannP2.Analytic.FirstD9PhysicalRefund
open private rangePairs_subset_ledger from OppermannP2.D9Ledger
open private halfTableVolume_nonneg from OppermannP2.HalfTableD9
open private enough48 from OppermannP2.Analytic.WeightedFirstMarkedChecks

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000

noncomputable section

private def P := ledgerPairs 190 1957 955
private theorem P_eq : P = ledgerPairs 190 1957 955 := rfl

attribute [local irreducible] P Nat.primesBelow
private def fiber (b : ℕ×ℕ) := P.filter (fun r => primePairBit r = b)
private def region (B : Finset (ℕ×ℕ)) := P.filter (fun r => primePairBit r ∈ B)

private theorem good {r : ℕ×ℕ} (hr : r∈P) :
    r.1.Prime ∧ r.2.Prime ∧ r.1<r.2 ∧ boundary 190 ≤ (r.1:ℝ) := by
  classical
  rw [P_eq,ledgerPairs] at hr
  obtain ⟨prod,less,lower⟩ := mem_filter.mp hr
  obtain ⟨p,q⟩ := mem_product.mp prod
  exact ⟨(Nat.mem_primesBelow.mp p).2,(Nat.mem_primesBelow.mp q).2,less,lower⟩

private theorem score_boundary {p : ℕ} {j : ℕ} (h : boundary j ≤ (p:ℝ)) : (j:ℝ) ≤ score p := by
  have pos : 0 < boundary j := by unfold boundary; positivity
  have q := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) pos h
  unfold boundary at q
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at q
  unfold score
  linarith

private theorem score_bin {p : ℕ} (h : 0 < p) : (4:ℝ)*(Nat.log 2 p:ℝ) ≤ score p := by
  have bnd := Nat.pow_log_le_self 2 h.ne'
  have b : boundary (4*Nat.log 2 p) ≤ (p:ℝ) := by
    unfold boundary
    rw [show ((4*Nat.log 2 p:ℕ):ℝ)/4 = (Nat.log 2 p:ℝ) by push_cast; ring,Real.rpow_natCast]
    exact_mod_cast bnd
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using score_boundary b

private theorem old_pair_charge {J Y δ : ℕ} (gap : J=Y+1002+δ) {G : ℕ} (gp : 0 < G)
    {r : ℕ×ℕ} (g : (1002:ℝ) - (G:ℝ) ≤ score r.1+score r.2) (n A : ℕ) :
    ((G:ℝ)+(δ:ℝ))/G * SieveMass.pairRefundMass n A 1957 955 r ≤
      SieveMass.pairRefundMass n A J Y r := by
  have cast : (J:ℝ) = Y+1002+δ := by exact_mod_cast gap
  have pos : 0 < (G:ℝ) := by exact_mod_cast gp
  unfold SieveMass.pairRefundMass
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (SieveMass.cofactorMass_nonneg ..)
  let s := score r.1+score r.2
  change ((G:ℝ)+(δ:ℝ))/G * max 0 ((1957:ℝ)-955-s) ≤ max 0 ((J:ℝ)-Y-s)
  by_cases h : 0 ≤ (1957:ℝ)-955-s
  · rw [max_eq_right h]
    apply le_max_of_le_right
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ pos).mpr
    have cross := mul_nonneg (Nat.cast_nonneg δ : (0:ℝ) ≤ δ)
      (show 0 ≤ G-(1002-s) by dsimp [s]; linarith only [g])
    rw [cast]
    nlinarith only [cross]
  · rw [max_eq_left (le_of_not_ge h),mul_zero]
    exact le_max_left _ _

private def scaleBy (Y δ G raw : ℕ) : ℕ := raw*955*(G+δ)/(Y*G)

private theorem scale_by_sound {n A J Y δ G raw : ℕ} (gap : J=Y+1002+δ) (gp : 0 < G)
    (pairs : Finset (ℕ×ℕ))
    (cost : (raw:ℝ)*955*halfTableVolume n 190 ≤ (scale:ℝ)*∑ r ∈ pairs,
      SieveMass.pairRefundMass n A 1957 955 r)
    (g : ∀ r ∈ pairs, (1002:ℝ) - (G:ℝ) ≤ score r.1+score r.2) :
    (scaleBy Y δ G raw:ℝ)*Y*halfTableVolume n 190 ≤ (scale:ℝ)*∑ r ∈ pairs,
      SieveMass.pairRefundMass n A J Y r := by
  let c : ℝ := ((G:ℝ)+(δ:ℝ))/G
  have cp : 0 ≤ c := by dsimp [c]; positivity
  have divBound : (scaleBy Y δ G raw:ℝ)*((Y:ℝ)*G) ≤ (raw:ℝ)*955*((G:ℝ)+(δ:ℝ)) := by
    exact_mod_cast Nat.div_mul_le_self (raw*955*(G+δ)) (Y*G)
  have dg : 0 < (G:ℝ) := by exact_mod_cast gp
  have budget : (scaleBy Y δ G raw:ℝ)*Y ≤ c*((raw:ℝ)*955) := by
    dsimp [c]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ dg).mpr
    linarith only [divBound]
  calc
    _ ≤ (c*((raw:ℝ)*955))*halfTableVolume n 190 :=
      mul_le_mul_of_nonneg_right budget (halfTableVolume_nonneg n 190)
    _ = c*((raw:ℝ)*955*halfTableVolume n 190) := by ring
    _ ≤ c*((scale:ℝ)*∑ r ∈ pairs, SieveMass.pairRefundMass n A 1957 955 r) :=
      mul_le_mul_of_nonneg_left cost cp
    _ = (scale:ℝ)*∑ r ∈ pairs, c*SieveMass.pairRefundMass n A 1957 955 r := by
      rw [mul_left_comm, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum fun r hr => old_pair_charge gap gp (g r hr) n A) (Nat.cast_nonneg _)

private def upperGap (p q : ℕ) : ℕ := 1002-max 190 (4*p)-4*q

def analyticWordOf (raw : ℕ → ℕ) (Y δ i : ℕ) : ℕ :=
  scaleBy Y δ (upperGap (entry i).p (entry i).q) (raw i)

def refundWordOf (raw : ℕ → ℕ) (Y δ : ℕ) : ℕ :=
  (∑ i ∈ range 614, analyticWordOf raw Y δ i) + scaleBy Y δ 622 6969263148

def analyticWord (k Y δ i : ℕ) : ℕ := analyticWordOf (pairWord k) Y δ i

def refundWord (k Y δ : ℕ) : ℕ := refundWordOf (pairWord k) Y δ

private theorem analytic_sound {n A J Y δ i : ℕ} {raw : ℕ → ℕ} (fit : i<614)
    (gap : J=Y+1002+δ)
    (prior : (raw i:ℝ)*955*halfTableVolume n 190 ≤ (scale:ℝ)*∑ r ∈ fiber ((entry i).p,(entry i).q),
      SieveMass.pairRefundMass n A 1957 955 r) :
    (analyticWordOf raw Y δ i:ℝ)*Y*halfTableVolume n 190 ≤ (scale:ℝ)*∑ r ∈ fiber ((entry i).p,(entry i).q),
      SieveMass.pairRefundMass n A J Y r := by
  let c := entry i
  have specs := all_checked fit
  obtain ⟨pmin, pmax, pq, qmax, _⟩ := specs
  have pos : 0 < upperGap c.p c.q := by
    unfold upperGap
    change 47 ≤ c.p at pmin
    change c.p ≤ 61 at pmax
    change c.q ≤ 112 at qmax
    omega
  apply scale_by_sound gap pos _ prior
  intro r hr
  obtain ⟨inP,hb⟩ := mem_filter.mp (show r ∈ P.filter _ from hr)
  have ⟨p,q,_,lower⟩ := good inP
  have pp : Nat.log 2 r.1 = c.p := congrArg Prod.fst hb
  have qq : Nat.log 2 r.2 = c.q := congrArg Prod.snd hb
  have l := score_bin p.pos
  have u := score_bin q.pos
  rw [pp] at l
  rw [qq] at u
  have z := score_boundary lower
  have left : ((max 190 (4*c.p):ℕ):ℝ) ≤ score r.1 := by push_cast; exact max_le z l
  have zq : max 190 (4*c.p)+4*c.q ≤ 1002 := by unfold upperGap at pos; omega
  have e : (upperGap c.p c.q:ℝ)+(max 190 (4*c.p):ℕ)+4*(c.q:ℝ)=1002 := by
    exact_mod_cast (show upperGap c.p c.q + max 190 (4*c.p)+4*c.q=1002 by unfold upperGap; omega)
  linarith only [left,u,e]

private theorem sum_fibers (B : Finset (ℕ×ℕ)) (f : ℕ×ℕ → ℝ) :
    (∑ b ∈ B, ∑ r ∈ fiber b, f r) = ∑ r ∈ region B, f r := by
  have h := sum_fiberwise_of_maps_to (s := region B) (t := B) (g := primePairBit)
    (fun _ h => (mem_filter.mp (show _ ∈ P.filter _ from h)).2) f
  rw [← h]
  apply sum_congr rfl
  intro b hb
  congr 1
  ext r
  simp only [region,fiber,mem_filter]
  exact ⟨fun ⟨hp,eq⟩ => ⟨⟨hp,eq.symm ▸ hb⟩,eq⟩, fun ⟨⟨hp,_⟩,eq⟩ => ⟨hp,eq⟩⟩

private theorem physical_box_sound (theta : Theta4) (root : ThetaRoot) {n A : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1956 ≤ ((n+1)^2-1)^4) (b : ℕ×ℕ) :
    (boxWord b.1 b.2:ℝ)*955*halfTableVolume n 190 ≤ (scale:ℝ)*∑ r ∈ fiber b,
      SieveMass.pairRefundMass n A 1957 955 r := by
  let table := HalfTable.Packed.FirstD9Pairs.table
  have available {j : ℕ} (lo : 191 ≤ j) (hi : j ≤ 252) :=
    HalfTable.Packed.FirstD9Pairs.table_sound (left:=A) theta root hn height lo hi
  have np : 2 ≤ n := (by decide : 2 ≤ (2:ℕ)^48).trans hn
  have quarter := quarterBitWord_sound (width:=3945) (offset:=0) (top:=252) (z:=190) (J:=1957) (Y:=955)
    theta root np (by decide) (by decide) (by decide) b P table
    (fun _ hi => available (quarter_cutoff hi).1 (quarter_cutoff hi).2) (fun i hi => by
      obtain ⟨prod,ord,_,fit⟩ := mem_filter.mp hi
      have lo := (mem_Ico.mp (mem_product.mp prod).1).1
      rw [P_eq]
      exact rangePairs_subset_ledger (by decide) (by omega) (by omega) (by omega))
  have fine := physicalBitWord_sound (width:=3945) (offset:=0) (top:=252) (z:=190) (J:=1957) (Y:=955)
    theta root np (by decide) (by decide) (by decide) b P table
    (fun _ hi => available (fine_cutoff hi).1 (fine_cutoff hi).2) (fun i hi => by
      obtain ⟨prod,ord,_,fit⟩ := mem_filter.mp (mem_filter.mp hi).1
      rw [P_eq]
      exact rangePairs_subset_ledger (by decide) (mem_Ico.mp (mem_product.mp prod).1).1 ord fit.le)
  unfold boxWord
  rw [localFineWord_eq, Nat.cast_max, max_mul_of_nonneg _ _ (by norm_num),
    max_mul_of_nonneg _ _ (halfTableVolume_nonneg n 190)]
  have eq : (b.1,b.2) = b := Prod.eta _
  simpa only [fiber,table,eq,Nat.cast_ofNat] using max_le quarter fine

/-- Combine any physical readout on the same disjoint boxes with
the separately certified analytic contributions. -/
theorem refund_bound_of_readouts {n A J Y δ physical : ℕ} (positive : 1 ≤ A)
    (gap : J=Y+1002+δ) (raw : ℕ → ℕ)
    (prior : ∀ i < 614, (raw i:ℝ)*955*halfTableVolume n 190 ≤ (scale:ℝ)*
      ∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r = ((entry i).p,(entry i).q),
        SieveMass.pairRefundMass n A 1957 955 r)
    (physicalReadout : (physical:ℝ)*Y*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r ∈ physicalBoxes,
        SieveMass.pairRefundMass n A J Y r) :
    RefundBound J Y n A ((∑ i ∈ range 614, analyticWordOf raw Y δ i)+physical) := by
  have physicalRegion : region physicalBoxes =
      (ledgerPairs 190 1957 955).filter (fun r => primePairBit r ∈ physicalBoxes) := by
    rw [region, P_eq]
  rw [← physicalRegion] at physicalReadout
  have analy : ((∑ i ∈ range 614, analyticWordOf raw Y δ i:ℕ):ℝ)*Y*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ region analyticBoxes, SieveMass.pairRefundMass n A J Y r := by
    rw [←Fin.sum_univ_eq_sum_range (fun i => analyticWordOf raw Y δ i) 614]
    have h := sum_le_sum (s := (univ:Finset (Fin 614)))
      (fun i _ => analytic_sound i.isLt gap (by simpa only [fiber,P_eq] using prior i i.isLt))
    rw [←sum_mul,←sum_mul,←Nat.cast_sum,←mul_sum] at h
    change _ ≤ (scale:ℝ)*∑ i ∈ (univ : Finset (Fin 614)), ∑ r ∈ fiber (bit i),
      SieveMass.pairRefundMass n A J Y r at h
    let f (b : ℕ×ℕ) := ∑ r ∈ fiber b, SieveMass.pairRefundMass n A J Y r
    have indexed : (∑ i : Fin 614, f (bit i)) = ∑ b ∈ analyticBoxes, f b := by
      unfold analyticBoxes
      exact (sum_image bit_injective.injOn).symm
    change _ ≤ (scale:ℝ)*∑ i : Fin 614, f (bit i) at h
    rw [indexed,show (∑ b ∈ analyticBoxes, f b) = _ from sum_fibers analyticBoxes _] at h
    exact h
  have disj : Disjoint (region analyticBoxes) (region physicalBoxes) := by
    apply disjoint_left.mpr
    intro r ar pr
    exact disjoint_left.mp disjoint_boxes (mem_filter.mp (show r ∈ P.filter _ from ar)).2
      (mem_filter.mp (show r ∈ P.filter _ from pr)).2
  have actual := SieveMass.actual_refund (n := n) positive (boundary 190) J Y
    (region analyticBoxes ∪ region physicalBoxes) (fun r => (r.1:ℝ)+1)
    (fun r => max 0 ((J:ℝ)-Y-(score r.1+score r.2))) (by
      intro r hr
      have old : r ∈ P := (mem_union.mp hr).elim
        (fun h => (mem_filter.mp (show r ∈ P.filter _ from h)).1)
        (fun h => (mem_filter.mp (show r ∈ P.filter _ from h)).1)
      obtain ⟨p,q,lt,lo⟩ := good old
      exact ⟨p,q,lt,lo,by linarith,le_rfl⟩)
  unfold RefundBound
  rw [Nat.cast_add,add_mul,add_mul]
  refine (add_le_add analy physicalReadout).trans ?_
  rw [←mul_add,←sum_union disj]
  exact mul_le_mul_of_nonneg_left actual (Nat.cast_nonneg _)


/-- The selected boxes partition their own pairs, and each growth factor
is computed from the actual minimum prime score on its box. -/
theorem refund_bound_of (theta : Theta4) (root : ThetaRoot) {n A k J Y δ : ℕ}
    (height : 2^(1956+k) ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1))
    (gap : J=Y+1002+δ) (raw : ℕ → ℕ)
    (prior : ∀ i < 614, (raw i:ℝ)*955*halfTableVolume n 190 ≤ (scale:ℝ)*
       ∑ r ∈ ledgerPairs 190 1957 955 with primePairBit r = ((entry i).p,(entry i).q),
         SieveMass.pairRefundMass n A 1957 955 r) : RefundBound J Y n A (refundWordOf raw Y δ) := by
  have before : 2^1956 ≤ (n^2+2*n)^4 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)).trans height
  have hn := enough48 before
  have key : (n+1)^2-1 = n^2+2*n := by
    rw [show (n+1)^2 = n^2+2*n+1 by ring, Nat.add_sub_cancel]
  have oldHeight : 2^1956 ≤ ((n+1)^2-1)^4 := by simpa only [key] using before
  have positive : 1 ≤ A := by
    have np : 0 < n := (by decide : 0 < (2:ℕ)^48).trans_le hn
    rcases hA with rfl | rfl <;> exact Nat.succ_le_of_lt (by positivity)
  have phys : (6969263148:ℝ)*955*halfTableVolume n 190 ≤ (scale:ℝ)*∑ r ∈ region physicalBoxes,
      SieveMass.pairRefundMass n A 1957 955 r := by
    have h := sum_le_sum (s := physicalBoxes) (fun b _ => physical_box_sound theta root hn oldHeight b (A:=A))
    rw [←sum_mul,←sum_mul,←Nat.cast_sum,physical_sum,←mul_sum,sum_fibers] at h
    exact h
  have physNew := scale_by_sound gap (by decide : 0 < (622:ℕ)) _ phys (fun r hr => by
    obtain ⟨hp,hq,lt,lo⟩ := good (mem_filter.mp (show r ∈ P.filter _ from hr)).1
    have loQ : boundary 190 ≤ (r.2:ℝ) := lo.trans (by exact_mod_cast lt.le)
    have p := score_boundary lo
    have q := score_boundary loQ
    norm_num only [Nat.cast_ofNat] at p q ⊢
    linarith only [p,q])
  apply refund_bound_of_readouts positive gap raw prior
  simpa only [region, P_eq] using physNew


theorem refund_bound (theta : Theta4) (root : ThetaRoot) {n A k J Y δ : ℕ}
    (height : 2^(1956+k) ≤ (n^2+2*n)^4) (hA : A=n^2 ∨ A=n*(n+1))
    (gap : J=Y+1002+δ) : RefundBound J Y n A (refundWord k Y δ) :=
  refund_bound_of theta root height hA gap (pairWord k) (fun _ fit => pair_sound theta root height hA fit)

end
end OppermannP2.AdaptiveD9RefundByBox
