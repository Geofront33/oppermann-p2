import OppermannP2.Analytic.AdaptivePairRestrictedSpatial
import OppermannP2.Analytic.AdaptivePairSliceMass

/-! Split a pair credit into a constant full-box credit and additional lower
bounds on prefixes of either axis. Both sets of prefixes may be nested. -/

namespace OppermannP2.AdaptivePairSliceScore

open Finset LegendreP2
open AdaptivePairHarmonic (box cut lower)
open AdaptivePairRestrictedSpatial (leftPrimes rightPrimes)
open AdaptivePairSliceMass (cofactor cofactor_nonneg fineMass harmonicWord)
open AdaptivePairWord (massWord)
open HalfTable (scale halfTableVolume)
open private volume_nonneg' from OppermannP2.FineD9Pairs

noncomputable section

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def slices (step : ℕ) : Finset ℕ := Ico 1 (16/step)

def endpoint (lo bit step j : ℕ) : ℕ := max lo (16*bit+step*j)

abbrev leftLo (p : ℕ) := 4*lower p
abbrev rightLo (q : ℕ) := 16*q

def leftBox (p q step j : ℕ) : Finset (ℕ×ℕ) :=
  FinePrimeMass.block (leftLo p) (endpoint (leftLo p) p step j) ×ˢ rightPrimes q

def rightBox (p q step j : ℕ) : Finset (ℕ×ℕ) :=
  leftPrimes p ×ˢ FinePrimeMass.block (rightLo q) (endpoint (rightLo q) q step j)

def leftHarmonic (p q step j : ℕ) : ℕ :=
  harmonicWord (cut p) (fineMass (leftLo p) (endpoint (leftLo p) p step j))
    (fineMass (rightLo q) (4*cut q))

def rightHarmonic (p q step j : ℕ) : ℕ :=
  harmonicWord (cut p) (fineMass (leftLo p) (4*cut p))
    (fineMass (rightLo q) (endpoint (rightLo q) q step j))

def refundWord (J Y p q step e s : ℕ) : ℕ :=
  let base := (massWord (AdaptiveD9SharpPairMass.word p q) e-s)*(J-Y-(cut p+cut q))/Y
  let l := fun j => (massWord (leftHarmonic p q step j) e-s)*step/(4*Y)
  let r := fun j => (massWord (rightHarmonic p q step j) e-s)*step/(4*Y)
  base + (∑ j ∈ slices step, l j) + ∑ j ∈ slices step, r j

private theorem endpoint_le {lo bit step j : ℕ} (hlo : lo ≤ 16*(bit+1))
    (hj : j ∈ slices step) : endpoint lo bit step j ≤ 16*(bit+1) := by
  have le1 : j ≤ 16/step := (mem_Ico.mp hj).2.le
  have le2 := Nat.mul_le_mul_left step le1
  have le3 := Nat.div_mul_le_self 16 step
  rw [Nat.mul_comm (16/step) step] at le3
  unfold endpoint
  omega

private theorem smaller_block {lo hi end_ : ℕ} (loBig : 16 < lo) (loHi : lo ≤ hi) (le : hi ≤ end_) :
    FinePrimeMass.block lo hi ⊆ FinePrimeMass.block lo end_ := by
  intro p hp
  obtain ⟨prime, low, high⟩ := (FinePrimeMass.mem_block loBig loHi).mp hp
  exact (FinePrimeMass.mem_block loBig (loHi.trans le)).mpr
    ⟨prime,low,high.trans_le (FineD9.boundary_mono le)⟩

theorem left_subset {p step j : ℕ} (hp : 47 ≤ p) (hj : j ∈ slices step) :
    FinePrimeMass.block (leftLo p) (endpoint (leftLo p) p step j) ⊆ leftPrimes p := by
  apply smaller_block (by unfold leftLo lower; omega) (le_max_left _ _)
  rw [show 4*cut p = 16*(p+1) by unfold cut; omega]
  exact endpoint_le (lo:=leftLo p) (bit:=p) (by unfold leftLo lower; omega) hj

theorem right_subset {q step j : ℕ} (hq : 47 ≤ q) (hj : j ∈ slices step) :
    FinePrimeMass.block (rightLo q) (endpoint (rightLo q) q step j) ⊆ rightPrimes q := by
  apply smaller_block (by unfold rightLo; omega) (le_max_left _ _)
  rw [show 4*cut q = 16*(q+1) by unfold cut; omega]
  exact endpoint_le (lo:=rightLo q) (bit:=q) (by unfold rightLo; omega) hj

private theorem slice_score {lo bit step j x : ℕ} (loBig : 16 < lo)
    (hx : x ∈ FinePrimeMass.block lo (endpoint lo bit step j)) :
    4*SievePointwise.score x ≤ (16*bit+step*j:ℕ) := by
  have loHi : lo ≤ endpoint lo bit step j := le_max_left _ _
  have live : lo ≤ 16*bit+step*j := by
    by_contra! nope
    obtain ⟨_,low,high⟩ := (FinePrimeMass.mem_block loBig loHi).mp hx
    have eq : endpoint lo bit step j = lo := max_eq_left nope.le
    rw [eq] at high
    exact high.not_ge low
  have h := FineD9.block_score loBig loHi hx
  rw [show endpoint lo bit step j = 16*bit+step*j from max_eq_right live] at h
  linarith only [h]

private theorem axis_count {lo bit step x : ℕ} (loBig : 16 < lo)
    (full : SievePointwise.score x ≤ ((16*(bit+1):ℕ):ℝ)/4) :
    ((step:ℝ)/4)*((slices step).filter (fun j =>
        x ∈ FinePrimeMass.block lo (endpoint lo bit step j))).card
      ≤ (4*(bit+1):ℕ)-SievePointwise.score x := by
  let K := (slices step).filter (fun j => x ∈ FinePrimeMass.block lo (endpoint lo bit step j))
  change ((step:ℝ)/4)*(K.card:ℝ) ≤ _
  by_cases live : K.Nonempty
  · let j := K.min' live
    have jm : j ∈ K := min'_mem _ _
    obtain ⟨js, jx⟩ := mem_filter.mp jm
    have inclusion : K ⊆ Ico j (16/step) := by
      intro k hk
      exact mem_Ico.mpr ⟨min'_le _ _ hk, (mem_Ico.mp (mem_filter.mp hk).1).2⟩
    have bound := card_le_card inclusion
    rw [Nat.card_Ico] at bound
    have jhi : j ≤ 16/step := (mem_Ico.mp js).2.le
    have h0 := Nat.mul_le_mul_left step bound
    have h1 := Nat.div_mul_le_self 16 step
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm step (16/step)] at h0
    have h2 : step*j + step*K.card ≤ 16 := by
      have hj := Nat.mul_le_mul_left step jhi
      rw [Nat.mul_comm step (16/step)] at hj
      omega
    have remaining : (step:ℝ)*(j:ℝ) + (step:ℝ)*K.card ≤ 16 := by exact_mod_cast h2
    have credit := slice_score loBig jx
    push_cast at credit ⊢
    linarith only [remaining,credit]
  · rw [not_nonempty_iff_eq_empty.mp live,card_empty,Nat.cast_zero,mul_zero]
    push_cast at full ⊢
    linarith only [full]

private theorem weighted_axis (p q step : ℕ) (hp : 47 ≤ p) (pq : p < q)
    (r : ℕ×ℕ) (hr : r ∈ box p q) :
    let w := (step:ℝ)/4
    w * ((slices step).filter (fun j => r ∈ leftBox p q step j)).card +
        w * ((slices step).filter (fun j => r ∈ rightBox p q step j)).card ≤
      ((cut p:ℕ):ℝ)+((cut q:ℕ):ℝ)-(SievePointwise.score r.1+SievePointwise.score r.2) := by
  have l := (mem_product.mp hr).1
  have u := (mem_product.mp hr).2
  have loL : 16 < leftLo p := by unfold leftLo lower; omega
  have loQ : 16 < rightLo q := by unfold rightLo; omega
  have fL := FineD9.block_score loL (show leftLo p ≤ 4*cut p by unfold leftLo lower cut; omega) l
  have fQ := FineD9.block_score loQ (show rightLo q ≤ 4*cut q by unfold rightLo cut; omega) u
  rw [show 4*cut p = 16*(p+1) by unfold cut; omega] at fL
  rw [show 4*cut q = 16*(q+1) by unfold cut; omega] at fQ
  have eqL : ((slices step).filter (fun j => r ∈ leftBox p q step j)) =
      (slices step).filter (fun j => r.1 ∈ FinePrimeMass.block (leftLo p) (endpoint (leftLo p) p step j)) := by
    ext j
    simp only [mem_filter,leftBox,mem_product,show r.2 ∈ rightPrimes q from u,and_true]
  have eqQ : ((slices step).filter (fun j => r ∈ rightBox p q step j)) =
      (slices step).filter (fun j => r.2 ∈ FinePrimeMass.block (rightLo q) (endpoint (rightLo q) q step j)) := by
    ext j
    simp only [mem_filter,rightBox,mem_product,show r.1 ∈ leftPrimes p from l,true_and]
  dsimp only
  rw [eqL,eqQ]
  exact (add_le_add (axis_count loL fL) (axis_count loQ fQ)).trans_eq (by ring)

private theorem sum_axis (n A p q step : ℕ) (boxes : ℕ → Finset (ℕ×ℕ))
    (contained : ∀ j ∈ slices step, boxes j ⊆ box p q) :
    (∑ j ∈ slices step, (step:ℝ)/4 * (∑ r ∈ boxes j, cofactor n A r)) =
      ∑ r ∈ box p q, (((step:ℝ)/4) *
        ((slices step).filter (fun j => r ∈ boxes j)).card) * cofactor n A r := by
  classical
  have sub j (hj : j ∈ slices step) : (box p q).filter (fun r => r ∈ boxes j) = boxes j := by
    ext r
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hr => contained j hj hr
  calc
    _ = ∑ j ∈ slices step, ∑ r ∈ box p q, if r ∈ boxes j then ((step:ℝ)/4)*cofactor n A r else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter, sub j hj, mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      ring

private theorem score_bound {n A p q step J Y : ℕ} (hp : 47 ≤ p) (pq : p < q)
    (gap : Y+cut p+cut q ≤ J) :
    ((J-Y-(cut p+cut q):ℕ):ℝ) * (∑ r ∈ box p q, cofactor n A r) +
      (∑ j ∈ slices step, (step:ℝ)/4 * (∑ r ∈ leftBox p q step j, cofactor n A r)) +
      (∑ j ∈ slices step, (step:ℝ)/4 * (∑ r ∈ rightBox p q step j, cofactor n A r))
      ≤ ∑ r ∈ box p q, SieveMass.pairRefundMass n A J Y r := by
  have left j (hj : j ∈ slices step) : leftBox p q step j ⊆ box p q := by
    intro r hr
    exact mem_product.mpr ⟨left_subset hp hj (mem_product.mp hr).1,(mem_product.mp hr).2⟩
  have right j (hj : j ∈ slices step) : rightBox p q step j ⊆ box p q := by
    intro r hr
    exact mem_product.mpr ⟨(mem_product.mp hr).1,right_subset (hp.trans pq.le) hj (mem_product.mp hr).2⟩
  rw [sum_axis n A p q step _ left, sum_axis n A p q step _ right,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro r hr
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (cofactor_nonneg n A r)
  apply le_max_of_le_right
  have c := weighted_axis p q step hp pq r hr
  dsimp only at c
  rw [Nat.cast_sub (by omega : cut p+cut q ≤ J-Y),Nat.cast_sub (by omega : Y ≤ J),Nat.cast_add]
  linarith only [c]

private theorem floor_charge {w c Y f : ℕ} (positive : 0 < f)
    {V M : ℝ} (Vnonneg : 0 ≤ V) (available : (w:ℝ)*V ≤ (scale:ℝ)*M) :
    ((w*c/(f*Y):ℕ):ℝ)*Y*V ≤ (scale:ℝ)*((c:ℝ)/f*M) := by
  have pf : 0 < (f:ℝ) := Nat.cast_pos.mpr positive
  have low : ((w*c/(f*Y):ℕ):ℝ)*((f:ℝ)*Y) ≤ (w:ℝ)*c := by
    exact_mod_cast Nat.div_mul_le_self (w*c) (f*Y)
  have less : ((w*c/(f*Y):ℕ):ℝ)*Y ≤ (w:ℝ)*c/f := by
    apply (le_div_iff₀ pf).mpr
    calc
      _ = ((w*c/(f*Y):ℕ):ℝ)*((f:ℝ)*Y) := by ring
      _ ≤ _ := low
  calc
    _ ≤ ((w:ℝ)*c/f)*V := mul_le_mul_of_nonneg_right less Vnonneg
    _ = ((w:ℝ)*V)*((c:ℝ)/f) := by ring
    _ ≤ ((scale:ℝ)*M)*((c:ℝ)/f) := mul_le_mul_of_nonneg_right available (by positivity)
    _ = _ := by ring

/-- Correctness of the fixed-point score increments. Each count is bounded
independently and then apportioned against the actual pointwise credit. -/
theorem word_sound {n A p q step e s J Y : ℕ}
    (hp : 47 ≤ p) (pq : p < q) (gap : Y+cut p+cut q ≤ J)
    (base : ((massWord (AdaptiveD9SharpPairMass.word p q) e-s:ℕ):ℝ)*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ box p q, cofactor n A r)
    (left : ∀ j ∈ slices step, ((massWord (leftHarmonic p q step j) e-s:ℕ):ℝ)*
      halfTableVolume n 190 ≤ (scale:ℝ)*∑ r ∈ leftBox p q step j, cofactor n A r)
    (right : ∀ j ∈ slices step, ((massWord (rightHarmonic p q step j) e-s:ℕ):ℝ)*
      halfTableVolume n 190 ≤ (scale:ℝ)*∑ r ∈ rightBox p q step j, cofactor n A r) :
    (refundWord J Y p q step e s:ℝ)*Y*halfTableVolume n 190 ≤
      (scale:ℝ)*∑ r ∈ box p q, SieveMass.pairRefundMass n A J Y r := by
  let I := slices step
  let V := halfTableVolume n 190
  let g := J-Y-(cut p+cut q)
  let B := (massWord (AdaptiveD9SharpPairMass.word p q) e-s)*g/Y
  let L (j : ℕ) := (massWord (leftHarmonic p q step j) e-s)*step/(4*Y)
  let R (j : ℕ) := (massWord (rightHarmonic p q step j) e-s)*step/(4*Y)
  let b := (g:ℝ)*(∑ r ∈ box p q, cofactor n A r)
  let l (j : ℕ) := (step:ℝ)/4*(∑ r ∈ leftBox p q step j, cofactor n A r)
  let r (j : ℕ) := (step:ℝ)/4*(∑ r ∈ rightBox p q step j, cofactor n A r)
  have Vn : 0 ≤ V := volume_nonneg' n 190
  have base' : (B:ℝ)*Y*V ≤ (scale:ℝ)*b := by
    have low := floor_charge (Y := Y) (f := 1) (c := g) (by decide) Vn base
    rw [Nat.one_mul,Nat.cast_one,div_one] at low
    exact low
  have left' (j : ℕ) (hj : j∈I) : (L j:ℝ)*Y*V ≤ (scale:ℝ)*l j :=
    floor_charge (Y := Y) (f := 4) (c := step) (by decide) Vn (left j hj)
  have right' (j : ℕ) (hj : j∈I) : (R j:ℝ)*Y*V ≤ (scale:ℝ)*r j :=
    floor_charge (Y := Y) (f := 4) (c := step) (by decide) Vn (right j hj)
  have eq (f : ℕ → ℕ) : ((∑ j ∈ I, f j : ℕ):ℝ)*Y*V =
      ∑ j ∈ I, (f j:ℝ)*Y*V := by rw [Nat.cast_sum, sum_mul, sum_mul]
  change ((B+(∑ j ∈ I, L j)+(∑ j ∈ I, R j):ℕ):ℝ)*Y*V ≤ _
  calc
    _ = (B:ℝ)*Y*V + (∑ j ∈ I, (L j:ℝ)*Y*V) + ∑ j ∈ I, (R j:ℝ)*Y*V := by
      rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul,add_mul,add_mul,eq L,eq R]
    _ ≤ (scale:ℝ)*b + (∑ j ∈ I, (scale:ℝ)*l j) + ∑ j ∈ I, (scale:ℝ)*r j :=
      add_le_add (add_le_add base' (sum_le_sum left')) (sum_le_sum right')
    _ = (scale:ℝ)*(b + (∑ j ∈ I,l j) + (∑ j ∈ I,r j)) := by rw [mul_add,mul_add,mul_sum,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (score_bound hp pq gap) (Nat.cast_nonneg _)

end
end OppermannP2.AdaptivePairSliceScore
