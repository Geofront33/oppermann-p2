import OppermannP2.HalfTableQuarterStride
import LegendreP2.SimdMinGuard

/-! An endpoint read of a monotone physical table bounds every intervening address. -/

namespace OppermannP2.HalfTable

open LegendreP2

set_option maxRecDepth 100000

def AddressMonotone (capacity : ℕ) (t : Table) : Prop :=
  ∀ b i j, i ≤ j → j < capacity → t b i ≤ t b j

private theorem roundProduct_mono_left {a b : ℕ} (h : a ≤ b) (c : ℕ) :
    roundProduct a c ≤ roundProduct b c := by
  unfold roundProduct Elementary.up
  exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right c h) scale) 1)

private theorem partialWord_mono {capacity : ℕ} {t : Table} (ordered : AddressMonotone capacity t)
    {i j v : ℕ} (lo : i ≤ j) (mass : ℕ) (cap : Option ℕ) (b : Bool) (k : ℕ)
    (fits : j+k*v < capacity) :
    partialWord t mass cap i v b k ≤ partialWord t mass cap j v b k := by
  induction k with
  | zero => exact ordered b i j lo (by simpa using fits)
  | succ k ih =>
    have before : j+k*v < capacity :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right v (Nat.le_succ k)) j).trans_lt fits
    rw [partialWord.eq_2,partialWord.eq_2]
    exact Nat.add_le_add (ih before)
      (roundProduct_mono_left (ordered _ _ _ (Nat.add_le_add_right lo _) fits) _)

private theorem candidate_mono {capacity : ℕ} {t : Table} (ordered : AddressMonotone capacity t)
    {i j v : ℕ} (lo : i ≤ j) (mass : ℕ) (cap : Option ℕ) (b : Bool) (k : ℕ)
    (fits : j+k*v < capacity) :
    candidate t mass cap i v b k ≤ candidate t mass cap j v b k :=
  roundProduct_mono_left (Nat.add_le_add_right (partialWord_mono ordered lo mass cap b k fits) _) _

private theorem best_address_mono {capacity : ℕ} {t : Table} (ordered : AddressMonotone capacity t)
    {i j v : ℕ} (lo : i ≤ j) (mass : ℕ) (cap : Option ℕ) (b : Bool) (k : ℕ)
    (fits : j+k*v < capacity) :
    best t mass cap i v b k ≤ best t mass cap j v b k := by
  induction k with
  | zero =>
    cases b
    · simp only [best.eq_1,Bool.false_eq_true,ite_false,le_refl]
    · simpa only [best.eq_1,ite_true] using candidate_mono ordered lo mass cap true 0 fits
  | succ k ih =>
    have before : j+k*v < capacity :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right v (Nat.le_succ k)) j).trans_lt fits
    rw [best.eq_2,best.eq_2]
    split_ifs
    · exact min_le_min (ih before) (candidate_mono ordered lo mass cap b (k+1) fits)
    · exact ih before

private theorem best_order_antitone (t : Table) (mass : ℕ) (cap : Option ℕ) (i v : ℕ) (b : Bool) :
    Antitone (best t mass cap i v b) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [best.eq_2]
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem next_address_mono {capacity v mass : ℕ} {cap : Option ℕ} {t : Table} (v_pos : 0 < v)
    (ordered : AddressMonotone capacity t) : AddressMonotone capacity (next capacity v mass cap t) := by
  intro b i j lo live
  let k := lastOrder capacity j v cap
  have room : k ≤ lastOrder capacity i v cap := by
    unfold k lastOrder
    exact min_le_min (min_le_min le_rfl (Nat.div_le_div_right (Nat.sub_le_sub_left lo _))) le_rfl
  have budget : k ≤ (capacity-1-j)/v := (min_le_left _ _).trans (min_le_right _ _)
  have bound := (Nat.le_div_iff_mul_le v_pos).mp budget
  have fits : j+k*v < capacity := by omega
  rw [next_eq_best,next_eq_best]
  exact (best_order_antitone t mass cap i v b room).trans (best_address_mono ordered lo mass cap b k fits)

namespace Packed

open LegendreP2.FiniteSieve.SimdWords

def laneAscending (len word : ℕ) : Prop :=
  let head := mix (len-1) word 0
  min158 (len-1) head (mix (len-1) (drop word 1) 0)=some head

instance (len word : ℕ) : Decidable (laneAscending len word) := by
  unfold laneAscending
  infer_instance

theorem read_address_mono {capacity : ℕ} {words : Rows}
    (lower : laneAscending capacity (lane words false)) (upper : laneAscending capacity (lane words true)) :
    AddressMonotone capacity (read words) := by
  have adjacent (b : Bool) {i : ℕ} (fits : i+1 < capacity) : read words b i ≤ read words b (i+1) := by
    have laneOk : laneAscending capacity (lane words b) := by
      cases b
      · exact lower
      · exact upper
    simp only [laneAscending,min158_eq] at laneOk
    have comparison := guardedMin_get laneOk (i:=i) (by omega)
    have inside : i < capacity-1 := by omega
    simp only [mix_get,ite_eq_left inside,digit_drop,Nat.add_comm 1 i] at comparison
    exact min_eq_left_iff.mp comparison.symm
  intro b i j ordered live
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ordered with rfl|before
    · exact le_rfl
    · exact (ih (Nat.le_of_lt_succ before) (Nat.lt_of_succ_lt live)).trans (adjacent b live)

theorem stage_address_mono {capacity v mass : ℕ} {cap : Option ℕ} {start finish : Rows} (v_pos : 0 < v)
    (ordered : AddressMonotone capacity (read start))
    (step : stage capacity v mass cap start=some finish) : AddressMonotone capacity (read finish) := by
  intro b i j lo live
  rw [stage_digits v_pos step b (lo.trans_lt live),stage_digits v_pos step b live]
  exact next_address_mono v_pos ordered b i j lo live

theorem runQuarter4_address_mono {capacity first count : ℕ} {start finish : Rows}
    (ordered : AddressMonotone capacity (read start))
    (steps : runQuarter4 capacity first count start=some finish) : AddressMonotone capacity (read finish) := by
  induction count generalizing finish with
  | zero =>
    obtain rfl : start=finish := Option.some.inj steps
    exact ordered
  | succ count ih =>
    rw [runQuarter4.eq_2,Option.bind_eq_some_iff] at steps
    obtain ⟨middle,previous,step⟩ := steps
    unfold stepQuarter4 at step
    split at step
    · exact stage_address_mono (Nat.succ_pos _) (ih previous) step
    · cases step

theorem expand_address_mono {capacity : ℕ} {words : Rows}
    (ordered : AddressMonotone capacity (read words)) :
    AddressMonotone (4*capacity-3) (expandQuarter words) := by
  intro b i j lo live
  exact ordered b _ _ (Nat.div_le_div_right (Nat.add_le_add_right lo 3)) (by omega)

end Packed

#print axioms next_address_mono
#print axioms Packed.read_address_mono
#print axioms Packed.runQuarter4_address_mono

end OppermannP2.HalfTable
