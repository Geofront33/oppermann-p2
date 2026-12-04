import OppermannP2.Analytic.AdaptivePairSliceScore
import OppermannP2.Analytic.AdaptiveD9VariablePairMass

/-! Price a full pair box and its fine score increments at the actual
sieve cutoff, including the clipped first axis. -/

namespace OppermannP2.AdaptiveD9VariablePairScore

open Finset LegendreP2 SievePointwise
open AdaptivePairHarmonic (cut)
open AdaptivePairSliceScore (slices endpoint rightLo)
open AdaptivePairSliceMass (cofactor cofactor_nonneg fineMass)
open AdaptivePairWord (massWord)
open AdaptiveD9VariablePairMass (harmonicWord)
open HalfTable (scale halfTableVolume)
open private floor_charge axis_count endpoint_le smaller_block from OppermannP2.Analytic.AdaptivePairSliceScore
open private volume_nonneg' from OppermannP2.FineD9Pairs

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1500000

abbrev leftLo (Z p : ℕ) := 4*max Z (4*p)
abbrev fullLeft (Z p : ℕ) := FinePrimeMass.block (leftLo Z p) (4*cut p)
abbrev fullRight (q : ℕ) := FinePrimeMass.block (rightLo q) (4*cut q)
abbrev box (Z p q : ℕ) := fullLeft Z p ×ˢ fullRight q

def leftSlice (Z p q step j : ℕ) : Finset (ℕ×ℕ) :=
  FinePrimeMass.block (leftLo Z p) (endpoint (leftLo Z p) p step j) ×ˢ fullRight q

def rightSlice (Z p q step j : ℕ) : Finset (ℕ×ℕ) :=
  fullLeft Z p ×ˢ FinePrimeMass.block (rightLo q) (endpoint (rightLo q) q step j)

def baseWord (Z p q : ℕ) : ℕ := harmonicWord Z (cut p)
  (AdaptiveD9SharpPairMass.mass (max Z (4*p)) (cut p)) (AdaptiveD9SharpPairMass.mass (4*q) (cut q))

def leftWord (Z p q step j : ℕ) : ℕ := harmonicWord Z (cut p)
  (fineMass (leftLo Z p) (endpoint (leftLo Z p) p step j)) (fineMass (rightLo q) (4*cut q))

def rightWord (Z p q step j : ℕ) : ℕ := harmonicWord Z (cut p)
  (fineMass (leftLo Z p) (4*cut p)) (fineMass (rightLo q) (endpoint (rightLo q) q step j))

def refundWord (Z J Y p q step e s : ℕ) : ℕ :=
  let base := (massWord (baseWord Z p q) e-s)*(J-Y-(cut p+cut q))/Y
  let l := fun j => (massWord (leftWord Z p q step j) e-s)*step/(4*Y)
  let r := fun j => (massWord (rightWord Z p q step j) e-s)*step/(4*Y)
  base + (∑ j ∈ slices step, l j) + ∑ j ∈ slices step, r j

theorem left_subset {Z p q step j : ℕ} (zlo : 190 ≤ Z) (zfit : Z ≤ cut p) (hj : j ∈ slices step) :
    leftSlice Z p q step j ⊆ box Z p q := by
  intro x hx
  obtain ⟨pIn,qIn⟩ := mem_product.mp hx
  have lower : leftLo Z p ≤ 16*(p+1) := by unfold leftLo cut at *; omega
  have cutEq : 16*(p+1)=4*cut p := by unfold cut; omega
  exact mem_product.mpr ⟨smaller_block (by unfold leftLo; omega) (le_max_left ..)
    ((endpoint_le lower hj).trans_eq cutEq) pIn,qIn⟩

theorem right_subset {Z p q step j : ℕ} (qmin : 47 ≤ q) (hj : j ∈ slices step) :
    rightSlice Z p q step j ⊆ box Z p q := by
  intro x hx
  obtain ⟨pIn,qIn⟩ := mem_product.mp hx
  exact mem_product.mpr ⟨pIn,AdaptivePairSliceScore.right_subset qmin hj qIn⟩

private theorem weighted_axis {Z p q step : ℕ} (zlo : 190 ≤ Z) (zfit : Z ≤ cut p)
    (hp : 47 ≤ p) (pq : p < q) (r : ℕ×ℕ) (hr : r ∈ box Z p q) :
    ((step:ℝ)/4)*((slices step).filter (fun j => r ∈ leftSlice Z p q step j)).card +
       ((step:ℝ)/4)*((slices step).filter (fun j => r ∈ rightSlice Z p q step j)).card ≤
      ((cut p:ℕ):ℝ)+((cut q:ℕ):ℝ)-(score r.1+score r.2) := by
  obtain ⟨l,u⟩ := mem_product.mp hr
  have loL : 16 < leftLo Z p := by unfold leftLo; omega
  have loQ : 16 < rightLo q := by unfold rightLo; omega
  have fL := FineD9.block_score loL (show leftLo Z p ≤ 4*cut p by unfold leftLo cut at *; omega) l
  have fQ := FineD9.block_score loQ (show rightLo q ≤ 4*cut q by unfold rightLo cut; omega) u
  rw [show 4*cut p = 16*(p+1) by unfold cut; omega] at fL
  rw [show 4*cut q = 16*(q+1) by unfold cut; omega] at fQ
  have eqL : ((slices step).filter (fun j => r ∈ leftSlice Z p q step j)) =
      (slices step).filter (fun j => r.1 ∈ FinePrimeMass.block (leftLo Z p) (endpoint (leftLo Z p) p step j)) := by
    ext j
    simp only [mem_filter,leftSlice,mem_product,show r.2 ∈ fullRight q from u,and_true]
  have eqQ : ((slices step).filter (fun j => r ∈ rightSlice Z p q step j)) =
      (slices step).filter (fun j => r.2 ∈ FinePrimeMass.block (rightLo q) (endpoint (rightLo q) q step j)) := by
    ext j
    simp only [mem_filter,rightSlice,mem_product,show r.1 ∈ fullLeft Z p from l,true_and]
  rw [eqL,eqQ]
  exact (add_le_add (axis_count loL fL) (axis_count loQ fQ)).trans_eq (by ring)

private theorem sum_axis (n A step : ℕ) (P : Finset (ℕ×ℕ)) (boxes : ℕ → Finset (ℕ×ℕ))
    (contained : ∀ j ∈ slices step, boxes j ⊆ P) :
    (∑ j ∈ slices step, (step:ℝ)/4*(∑ r ∈ boxes j, cofactor n A r)) =
      ∑ r ∈ P, (((step:ℝ)/4)*((slices step).filter (fun j => r ∈ boxes j)).card)*cofactor n A r := by
  classical
  have sub j (hj : j ∈ slices step) : P.filter (fun r => r ∈ boxes j) = boxes j := by
    ext r
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hr => contained j hj hr
  calc
    _ = ∑ j ∈ slices step, ∑ r ∈ P, if r ∈ boxes j then ((step:ℝ)/4)*cofactor n A r else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [←sum_filter,sub j hj,mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      ring

private theorem score_bound {n A Z p q step J Y : ℕ} (zlo : 190 ≤ Z) (zfit : Z ≤ cut p)
    (hp : 47 ≤ p) (pq : p < q) (gap : Y+cut p+cut q ≤ J) :
    ((J-Y-(cut p+cut q):ℕ):ℝ)*(∑ r ∈ box Z p q, cofactor n A r) +
      (∑ j ∈ slices step, (step:ℝ)/4*(∑ r ∈ leftSlice Z p q step j, cofactor n A r)) +
      (∑ j ∈ slices step, (step:ℝ)/4*(∑ r ∈ rightSlice Z p q step j, cofactor n A r)) ≤
      ∑ r ∈ box Z p q, SieveMass.pairRefundMass n A J Y r := by
  rw [sum_axis n A step _ _ (fun _ => left_subset zlo zfit),
     sum_axis n A step _ _ (fun _ => right_subset (hp.trans pq.le)),mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro r hr
  rw [←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (cofactor_nonneg n A r)
  apply le_max_of_le_right
  have c := weighted_axis (step:=step) zlo zfit hp pq r hr
  rw [Nat.cast_sub (by omega : cut p+cut q ≤ J-Y),Nat.cast_sub (by omega : Y ≤ J),Nat.cast_add]
  linarith only [c]

theorem word_sound {n A Z p q step e s J Y : ℕ}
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

#print axioms word_sound

end
end OppermannP2.AdaptiveD9VariablePairScore
