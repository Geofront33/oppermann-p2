import OppermannP2.Analytic.D9TerminalAnalyticRefund

/-! Combine disjoint regions of the analytic and physical D8 ledgers. -/

namespace OppermannP2.D9Terminal

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (halfTableVolume scale)
open DyadicPrimeMass (boundary)
open private halfTableVolume_nonneg from OppermannP2.HalfTableD9

noncomputable def pairRegion (Z J Y : ℕ) (keys : Finset (ℕ×ℕ)) : Finset (ℕ×ℕ) :=
  (ledgerPairs Z J Y).filter (fun r => primePairBit r∈keys)

def RefundPair (Z : ℕ) (r : ℕ×ℕ) : Prop :=
  r.1.Prime ∧ r.2.Prime ∧ r.1<r.2 ∧ boundary Z ≤ (r.1:ℝ)

theorem pairRegion_good {Z J Y : ℕ} {keys : Finset (ℕ×ℕ)} {r : ℕ×ℕ}
    (hr : r∈pairRegion Z J Y keys) : RefundPair Z r := by
  have inside : r∈ledgerPairs Z J Y := (mem_filter.mp hr).1
  unfold ledgerPairs at inside
  obtain ⟨prod,less,lower⟩ := mem_filter.mp inside
  obtain ⟨p,q⟩ := mem_product.mp prod
  exact ⟨(Nat.mem_primesBelow.mp p).2,(Nat.mem_primesBelow.mp q).2,less,lower⟩

theorem pairMass_of_boxes {n A Z J Y F : ℕ}
    (keys : Finset (ℕ×ℕ)) (credit : ℕ×ℕ → ℕ)
    (sound : ∀ b∈keys, (credit b:ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r ∈ ledgerPairs Z J Y with primePairBit r=b, SieveMass.pairRefundMass n A J Y r)
    (quoted : F ≤ ∑ b∈keys, credit b) :
    (F:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*∑ r∈pairRegion Z J Y keys,
      SieveMass.pairRefundMass n A J Y r := by
  let pairs := pairRegion Z J Y keys
  have inside (r : ℕ×ℕ) (hr : r∈pairs) : primePairBit r∈keys := (mem_filter.mp hr).2
  let f (r : ℕ×ℕ) := SieveMass.pairRefundMass n A J Y r
  have fibers : (∑ b∈keys, ∑ r ∈ ledgerPairs Z J Y with primePairBit r=b, f r) = ∑ r∈pairs, f r := by
    rw [←Finset.sum_fiberwise_of_maps_to inside]
    apply sum_congr rfl
    intro b hb
    apply congrArg (fun s : Finset (ℕ×ℕ) => s.sum f)
    ext r
    simp only [pairs,pairRegion,mem_filter, and_assoc]
    exact ⟨fun h => ⟨h.1,h.2.symm ▸ hb,h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
  have summed := sum_le_sum (s:=keys) sound
  simp only [←sum_mul,←mul_sum,←Nat.cast_sum] at summed
  rw [fibers] at summed
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr quoted)
    (Nat.cast_nonneg Y)) (halfTableVolume_nonneg n Z)).trans summed

theorem pairMass_growth {n A Z J₀ Y₀ J Y F G δ : ℕ} (gp : 0<G)
    (gap : J+Y₀=J₀+Y+δ) (pairs : Finset (ℕ×ℕ))
    (minScore : ∀ r∈pairs, (J₀:ℝ)-Y₀-G ≤ score r.1+score r.2)
    (prior : (F:ℝ)*Y₀*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r∈pairs,SieveMass.pairRefundMass n A J₀ Y₀ r) :
    ((F*Y₀*(G+δ)/(Y*G):ℕ):ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ r∈pairs,SieveMass.pairRefundMass n A J Y r := by
  let c : ℝ := ((G:ℝ)+(δ:ℝ))/G
  have cp : 0≤c := by dsimp [c]; positivity
  have dg : 0<(G:ℝ) := by exact_mod_cast gp
  have floor : ((F*Y₀*(G+δ)/(Y*G):ℕ):ℝ)*((Y:ℝ)*G) ≤ (F:ℝ)*Y₀*((G:ℝ)+(δ:ℝ)) := by
    exact_mod_cast Nat.div_mul_le_self (F*Y₀*(G+δ)) (Y*G)
  have budget : ((F*Y₀*(G+δ)/(Y*G):ℕ):ℝ)*Y ≤ c*((F:ℝ)*Y₀) := by
    dsimp [c]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ dg).mpr
    linarith only [floor]
  have growth (r : ℕ×ℕ) (hr : r∈pairs) :
      c*SieveMass.pairRefundMass n A J₀ Y₀ r ≤ SieveMass.pairRefundMass n A J Y r := by
    have castGap : (J:ℝ)+Y₀ = J₀+Y+δ := by exact_mod_cast gap
    unfold SieveMass.pairRefundMass
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (SieveMass.cofactorMass_nonneg ..)
    let s := score r.1+score r.2
    change c*max 0 ((J₀:ℝ)-Y₀-s) ≤ max 0 ((J:ℝ)-Y-s)
    by_cases h : 0≤(J₀:ℝ)-Y₀-s
    · rw [max_eq_right h]
      apply le_max_of_le_right
      dsimp [c]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ dg).mpr
      have cross := mul_nonneg (Nat.cast_nonneg δ : (0:ℝ)≤δ)
        (show 0≤G-((J₀:ℝ)-Y₀-s) by dsimp [s]; linarith only [minScore r hr])
      have step : (J:ℝ)-Y-s=(J₀:ℝ)-Y₀-s+δ := by linarith only [castGap]
      rw [step]
      nlinarith only [cross]
    · rw [max_eq_left (le_of_not_ge h),mul_zero]
      exact le_max_left _ _
  calc
    _ ≤ (c*((F:ℝ)*Y₀))*halfTableVolume n Z :=
      mul_le_mul_of_nonneg_right budget (halfTableVolume_nonneg n Z)
    _ = c*((F:ℝ)*Y₀*halfTableVolume n Z) := by ring
    _ ≤ c*((scale:ℝ)*∑ r∈pairs,SieveMass.pairRefundMass n A J₀ Y₀ r) :=
      mul_le_mul_of_nonneg_left prior cp
    _ = (scale:ℝ)*∑ r∈pairs,c*SieveMass.pairRefundMass n A J₀ Y₀ r := by rw [mul_left_comm,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum growth) (Nat.cast_nonneg _)

theorem refund_of_regions {n A Z J Y F G : ℕ} (positive : 1≤A)
    (P Q : Finset (ℕ×ℕ)) (separate : Disjoint P Q)
    (goodP : ∀ r∈P, RefundPair Z r) (goodQ : ∀ r∈Q, RefundPair Z r)
    (low : (F:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*∑ r∈P,SieveMass.pairRefundMass n A J Y r)
    (high : (G:ℝ)*Y*halfTableVolume n Z ≤ (scale:ℝ)*∑ r∈Q,SieveMass.pairRefundMass n A J Y r) :
    ((F+G:ℕ):ℝ)*Y*halfTableVolume n Z ≤
      (scale:ℝ)*∑ m∈halfSupport n A (boundary Z),halfTent n A m*refund J Y m := by
  have actual := SieveMass.actual_refund (n:=n) positive (boundary Z) J Y (P∪Q) (fun r => (r.1:ℝ)+1)
    (fun r => max 0 ((J:ℝ)-Y-(score r.1+score r.2))) (by
      intro r hr
      obtain ⟨p,q,less,lo⟩ := (mem_union.mp hr).elim (goodP r) (goodQ r)
      exact ⟨p,q,less,lo,by linarith,le_rfl⟩)
  rw [Nat.cast_add,add_mul,add_mul]
  refine (add_le_add low high).trans ?_
  rw [←mul_add,←sum_union separate]
  exact mul_le_mul_of_nonneg_left actual (Nat.cast_nonneg _)

#print axioms pairMass_of_boxes
#print axioms pairMass_growth
#print axioms refund_of_regions

end OppermannP2.D9Terminal
