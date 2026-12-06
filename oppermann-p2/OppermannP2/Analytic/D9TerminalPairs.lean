import OppermannP2.D9GroupedPair

/-! Layout and soundness of the aligned terminal D9 refund grid. -/

namespace OppermannP2.D9Terminal

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Table Bounds scale halfTableVolume quarterPrefix)
open DyadicPrimeMass (Theta4 boundary)

def offset (height : ℕ) : ℕ := 2*(14432-4*height)+16

def endScore (z i : ℕ) : ℕ := 8*(z/8+1+i)

def gridBox (z step i j : ℕ) : QuarterRectangle :=
  let v := endScore z i
  let p := max z (v-8)
  ⟨p,v,if j=0 then p else v+step*(j-1),v+step*j⟩

theorem gridBox_end (z step i j : ℕ) : (gridBox z step i j).leftEnd=endScore z i := rfl

private theorem left_start_lt (z i : ℕ) : max z (endScore z i-8)<endScore z i := by
  unfold endScore
  omega

private theorem gridBox_valid (z i j : ℕ) {step : ℕ} (positive : 0<step) :
    (gridBox z step i j).Admissible z := by
  unfold QuarterRectangle.Admissible gridBox
  dsimp only
  refine ⟨le_max_left _ _,left_start_lt z i,?_⟩
  cases j with
  | zero =>
    simp only [ite_true, Nat.mul_zero,Nat.add_zero]
    exact ⟨left_start_lt z i, by simp⟩
  | succ j =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    exact ⟨Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self j) positive) _,
      Or.inr (Nat.le_add_right _ _)⟩

private theorem gridBox_apart (z step : ℕ) {i j k l : ℕ}
    (different : gridBox z step i j ≠ gridBox z step k l) :
    (gridBox z step i j).Separated (gridBox z step k l) := by
  have rows {i k : ℕ} (earlier : i<k) : endScore z i ≤ max z (endScore z k-8) := by
    unfold endScore
    omega
  have columns (i : ℕ) {j l : ℕ} (earlier : j<l) :
      (gridBox z step i j).rightEnd ≤ (gridBox z step i l).rightStart := by
    have next : j ≤ l-1 := by omega
    have pos : l≠0 := by omega
    unfold gridBox
    simp only [pos,ite_false]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left step next) _
  rcases lt_trichotomy i k with p | rfl | p
  · exact Or.inl (rows p)
  · rcases lt_trichotomy j l with q | rfl | q
    · exact Or.inr (Or.inr (Or.inl (columns i q)))
    · exact (different rfl).elim
    · exact Or.inr (Or.inr (Or.inr (columns i q)))
  · exact Or.inr (Or.inl (rows p))

theorem indexedBox_injective (z : ℕ) {step : ℕ} (positive : 0<step) :
    Function.Injective (fun ij : ℕ×ℕ => gridBox z step ij.1 ij.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have same (part : QuarterRectangle → ℕ) := congrArg part h
  have rows : endScore z i=endScore z k := same QuarterRectangle.leftEnd
  have ik : i=k := by unfold endScore at rows; omega
  subst k
  have ends : endScore z i+step*j=endScore z i+step*l := same QuarterRectangle.rightEnd
  have jl : j=l := Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel ends)
  exact Prod.ext rfl jl

def knownBox (z step height J Y : ℕ) (ij : ℕ×ℕ) : Prop :=
  let box := gridBox z step ij.1 ij.2
  box.address (offset height)<28913 ∧ Y+box.leftEnd+box.rightEnd≤J

instance (z step height J Y : ℕ) (ij : ℕ×ℕ) : Decidable (knownBox z step height J Y ij) := by
  unfold knownBox
  infer_instance

def grid (z step height J Y rows cols : ℕ) : Finset QuarterRectangle :=
  ((range rows ×ˢ range cols).filter (knownBox z step height J Y)).image
    (fun ij => gridBox z step ij.1 ij.2)

def credit (t : ℕ → Table) (z step height J Y rows cols : ℕ) : ℕ :=
  ∑ b∈grid z step height J Y rows cols,b.credit (t b.leftEnd) (offset height) z J Y

def creditAt (cut : ℕ → ℕ) (t : ℕ → Table) (z step height J Y rows cols : ℕ) : ℕ :=
  ∑ b∈grid z step height J Y rows cols,
    b.creditAt (t (cut b.leftEnd)) (cut b.leftEnd) (offset height) z J Y

private theorem grid_sum_by_rows (price : QuarterRectangle → ℕ) (z height J Y rows cols : ℕ)
    {step : ℕ} (positive : 0<step) :
    (∑ b∈grid z step height J Y rows cols, price b) = ∑ i∈range rows,
      ((List.range cols).map (fun j =>
        if knownBox z step height J Y (i,j) then price (gridBox z step i j) else 0)).sum := by
  unfold grid
  rw [Finset.sum_image (fun _ _ _ _ h => indexedBox_injective z positive h),sum_filter,sum_product]
  apply sum_congr rfl
  intro i _
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem credit_by_rows (t : ℕ → Table) (z height J Y rows cols : ℕ) {step : ℕ} (positive : 0<step) :
    credit t z step height J Y rows cols = ∑ i∈range rows,
      ((List.range cols).map (fun j =>
        if knownBox z step height J Y (i,j) then
          let b := gridBox z step i j
          b.credit (t b.leftEnd) (offset height) z J Y
        else 0)).sum :=
  grid_sum_by_rows _ z height J Y rows cols positive

theorem creditAt_by_rows (cut : ℕ → ℕ) (t : ℕ → Table) (z height J Y rows cols : ℕ)
    {step : ℕ} (positive : 0<step) :
    creditAt cut t z step height J Y rows cols = ∑ i∈range rows,
      ((List.range cols).map (fun j =>
        if knownBox z step height J Y (i,j) then
          let b := gridBox z step i j
          b.creditAt (t (cut b.leftEnd)) (cut b.leftEnd) (offset height) z J Y
        else 0)).sum :=
  grid_sum_by_rows _ z height J Y rows cols positive

private theorem credit_address_eq {z step i j height : ℕ} (positive : 0<step) :
    let b := gridBox z step i j
    rectanglePairAddress (4*(b.leftEnd-b.leftStart)) (4*(b.rightEnd-b.rightStart))
      (offset height) (4*b.leftStart) (4*b.rightStart) = b.address (offset height) := by
  let b := gridBox z step i j
  have hLeft : b.leftStart<b.leftEnd := (gridBox_valid z i j positive).2.1
  have hRight : b.rightStart<b.rightEnd := (gridBox_valid z i j positive).2.2.1
  change rectanglePairAddress (4*(b.leftEnd-b.leftStart)) (4*(b.rightEnd-b.rightStart))
    (offset height) (4*b.leftStart) (4*b.rightStart) = b.address (offset height)
  unfold rectanglePairAddress QuarterRectangle.address
  omega

theorem credit_congr (t u : ℕ → Table) {z height J Y rows cols step : ℕ} (positive : 0<step)
    (eq : ∀ i<rows, ∀ j<cols, knownBox z step height J Y (i,j) →
      let b := gridBox z step i j
      t b.leftEnd false (b.address (offset height)) = u b.leftEnd false (b.address (offset height))) :
    credit t z step height J Y rows cols = credit u z step height J Y rows cols := by
  unfold credit grid
  apply sum_congr rfl
  intro b hb
  obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hb
  obtain ⟨bounds,known⟩ := mem_filter.mp ij
  obtain ⟨ir,jr⟩ := mem_product.mp bounds
  unfold QuarterRectangle.credit rectanglePairCreditWord
  rw [credit_address_eq positive,eq i (mem_range.mp ir) j (mem_range.mp jr) known]

theorem creditAt_congr (cut : ℕ → ℕ) (t u : ℕ → Table) {z height J Y rows cols step : ℕ}
    (positive : 0<step)
    (eq : ∀ i<rows, ∀ j<cols, knownBox z step height J Y (i,j) →
      let b := gridBox z step i j
      t (cut b.leftEnd) false (b.address (offset height)) =
        u (cut b.leftEnd) false (b.address (offset height))) :
    creditAt cut t z step height J Y rows cols = creditAt cut u z step height J Y rows cols := by
  unfold creditAt
  apply sum_congr rfl
  intro b hb
  obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hb
  obtain ⟨bounds,known⟩ := mem_filter.mp ij
  obtain ⟨ir,jr⟩ := mem_product.mp bounds
  unfold QuarterRectangle.creditAt rectanglePairCreditAt
  rw [credit_address_eq positive,eq i (mem_range.mp ir) j (mem_range.mp jr) known]

private theorem refund_mono {j J : ℝ} (cap : j ≤ J) (Y : ℝ) (m : ℕ) :
    refund j Y m ≤ refund J Y m := by
  unfold refund
  cases m.primeFactorsList.dedup with
  | nil => exact le_rfl
  | cons p qs =>
    induction qs with
    | nil => exact le_rfl
    | cons q qs ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (max_le_max_left _ (by linarith only [cap])) ih

private theorem read_grid {b : QuarterRectangle} {z step height J Y rows cols : ℕ}
    (hb : b∈grid z step height J Y rows cols) :
    ∃ i<rows, ∃ j, knownBox z step height J Y (i,j) ∧ b=gridBox z step i j := by
  obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hb
  exact ⟨i, mem_range.mp (mem_product.mp (mem_filter.mp hi).1).1,j,(mem_filter.mp hi).2,rfl⟩

theorem credit_sound (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n A z step height J₀ J Y rows cols : ℕ}
    (hn : 2 ≤ n) (hA : 1 ≤ A) (hz : 160 ≤ z) (positive : 0<step)
    (yp : 0<Y) (jy : Y≤J₀) (higher : J₀≤J) (t : ℕ → Table)
    (table : ∀ i<rows, Bounds (offset height) n A 28913
      (quarterPrefix (endScore z i)) (t (endScore z i))) :
    (credit t z step height J₀ Y rows cols:ℝ)*Y*halfTableVolume n z ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary z),halfTent n A m*refund (J:ℝ) Y m := by
  let tiles := grid z step height J₀ Y rows cols
  have sound := QuarterRectangle.credit_sum_sound theta ratio hn hA hz yp jy tiles t
    (fun b hb => by
      obtain ⟨i,_,j,room,rfl⟩ := read_grid hb
      exact ⟨gridBox_valid z i j positive,room.1⟩)
    (fun b hb c hc different => by
      obtain ⟨i,_,j,_,rfl⟩ := read_grid hb
      obtain ⟨k,_,l,_,rfl⟩ := read_grid hc
      exact gridBox_apart z step different)
    (fun b hb => by
      obtain ⟨i,hi,j,_,rfl⟩ := read_grid hb
      exact table i hi)
  refine sound.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun m _ => ?_)) (by positivity))
  exact mul_le_mul_of_nonneg_left (refund_mono (Nat.cast_le.mpr higher) Y m) (le_max_left _ _)

theorem creditAt_sound (theta : Theta4) (ratio : QuarterVolumeRatio)
    {n A z step height J₀ J Y rows cols : ℕ}
    (hn : 2 ≤ n) (hA : 1 ≤ A) (hz : 160 ≤ z) (positive : 0<step)
    (yp : 0<Y) (jy : Y≤J₀) (higher : J₀≤J) (cut : ℕ → ℕ) (t : ℕ → Table)
    (enough : ∀ i<rows, endScore z i ≤ cut (endScore z i))
    (table : ∀ i<rows, Bounds (offset height) n A 28913
      (quarterPrefix (cut (endScore z i))) (t (cut (endScore z i)))) :
    (creditAt cut t z step height J₀ Y rows cols:ℝ)*Y*halfTableVolume n z ≤ (scale:ℝ)*
      ∑ m∈halfSupport n A (boundary z),halfTent n A m*refund (J:ℝ) Y m := by
  let tiles := grid z step height J₀ Y rows cols
  have sound := QuarterRectangle.creditAt_sum_sound theta ratio hn hA hz yp jy tiles t cut
    (fun b hb => by
      obtain ⟨i,hi,j,room,rfl⟩ := read_grid hb
      exact ⟨gridBox_valid z i j positive,room.1,enough i hi⟩)
    (fun b hb c hc different => by
      obtain ⟨i,_,j,_,rfl⟩ := read_grid hb
      obtain ⟨k,_,l,_,rfl⟩ := read_grid hc
      exact gridBox_apart z step different)
    (fun b hb => by
      obtain ⟨i,hi,j,_,rfl⟩ := read_grid hb
      exact table i hi)
  refine sound.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun m _ => ?_)) (by positivity))
  exact mul_le_mul_of_nonneg_left (refund_mono (Nat.cast_le.mpr higher) Y m) (le_max_left _ _)

#print axioms credit_by_rows
#print axioms credit_congr
#print axioms credit_sound
#print axioms creditAt_by_rows
#print axioms creditAt_congr
#print axioms creditAt_sound

end OppermannP2.D9Terminal
