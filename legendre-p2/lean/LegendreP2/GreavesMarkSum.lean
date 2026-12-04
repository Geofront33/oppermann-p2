module

public import LegendreP2.GreavesFee
public import LegendreP2.GreavesRows

@[expose] public section

namespace LegendreP2.Greaves
open Finset Real FiniteSieve FiniteTriangle Cutpoints MarkBuckets
noncomputable section

private theorem bucket_iff {p a b : ℕ} :
    p∈bucket a b ↔ p.Prime ∧ edge a≤p ∧ (p:ℝ)<edge b := by
  simp only [bucket,mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨And.right,fun h => ⟨Nat.le_floor h.2.2.le,h⟩⟩

private theorem edge_mono {i j : ℕ} (h : i≤j) : edge i ≤ edge j :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))

private theorem bucket_sub {a b c : ℕ} (h1 : a≤b) (h2 : b≤c) (f : ℕ→ℝ) :
    (∑ p∈bucket a b,f p)+(∑p∈bucket b c,f p)=∑p∈bucket a c,f p := by
  have union : bucket a b ∪ bucket b c = bucket a c := by
    ext p; simp only [mem_union,bucket_iff]
    constructor
    · rintro (⟨pr,ha,hb⟩|⟨pr,hb,hc⟩)
      · exact ⟨pr,ha,hb.trans_le (edge_mono h2)⟩
      · exact ⟨pr,(edge_mono h1).trans hb,hc⟩
    · rintro ⟨pr,ha,hc⟩
      by_cases m : (p:ℝ)<edge b
      · exact Or.inl ⟨pr,ha,m⟩
      · exact Or.inr ⟨pr,le_of_not_gt m,hc⟩
  have dis : Disjoint (bucket a b) (bucket b c) := Finset.disjoint_left.mpr <|
    fun _ p q => (bucket_iff.mp p).2.2.not_ge (bucket_iff.mp q).2.1
  rw [←sum_union dis,union]

private theorem partition (a k : ℕ) (f : ℕ→ℝ) :
    (∑ i∈range k, ∑ p∈bucket (a+i) (a+(i+1)),f p)=∑p∈bucket a (a+k),f p := by
  induction k with
  | zero =>
    have h : bucket a a=∅ := by ext p; simp [bucket_iff]
    simp [h]
  | succ k ih =>
    rw [sum_range_succ,ih]
    exact bucket_sub (by omega) (by omega) _

/-- The same ceilings as exact_mark_mass and mark_sum. An independently
certified prime bitmap may evaluate this first term. The high tail is the
decreasing prefix envelope in the C++ loop. -/
def cellMass (Q k : ℕ) := ∑ p∈bucket k (k+1), Elementary.up Q p
def markSum (Q Z Y : ℕ) (cost : ℕ→ℕ) :=
  (∑ j∈range (2816-Z), Elementary.up (cost (Z+j)*cellMass Q (Z+j)) Q) +
    MarkBuckets.total (Y-2816) (fun j => cost (2816+j))

def price (Q n z p : ℕ) (V Y : ℝ) := (p:ℝ)*(Q/H n)*fee n z p V Y/Y

private theorem small_cell {Q k : ℕ} (hQ : 0<Q) (f : ℕ→ℝ) (c : ℕ)
    (hc : ∀p∈bucket k (k+1), f p ≤ c) :
    (∑p∈bucket k (k+1), f p/p) ≤ Elementary.up (c*cellMass Q k) Q := by
  have qp : 0<(Q:ℝ) := by exact_mod_cast hQ
  have ceil := up_real (c*cellMass Q k) Q hQ
  push_cast only [Nat.cast_mul] at ceil
  apply le_trans _ ceil
  apply (le_div_iff₀ qp).mpr
  rw [sum_mul,cellMass,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have pr := (bucket_iff.mp hp).1
  have c1 := mul_le_mul_of_nonneg_right (hc p hp) (div_nonneg (Nat.cast_nonneg Q) (Nat.cast_nonneg p))
  have c2 := mul_le_mul_of_nonneg_left (up_real Q p pr.pos) (Nat.cast_nonneg (α:=ℝ) c)
  calc
    _ = f p * ((Q:ℝ)/p) := by ring
    _ ≤ _ := c1.trans c2

/-- Assemble all local bounds on the physical marked multiple sums, with
the exact prime mass up to 2²² and the established Dusart tail thereafter. -/
theorem markSum_sound {C V : ℝ} (hd : Dusart56 C) {Q n bits Y : ℕ} (hQ : 0<Q)
    (low : 128*bits≤2816) (high : 2816≤Y) (cost : ℕ→ℕ)
    (hc : ∀k,128*bits≤k → k<Y → ∀p∈bucket k (k+1), price Q n (2^bits) p V Y≤cost k) :
    (Q:ℝ)/H n*(∑m∈Richert.rough n (2^bits),g n m*deductions V Y m)/Y ≤ markSum Q (128*bits) Y cost := by
  let Z := 128*bits
  let z := 2^bits
  let f := fun p => price Q n z p V Y/p
  have ez : edge Z=(z:ℝ) := by
    dsimp [Z,z,edge];push_cast; rw [show 128*(bits:ℝ)/128=(bits:ℝ) by ring,Real.rpow_natCast]
  have ps : ((Nat.primesBelow ⌈edge Y⌉₊).filter (z≤·))=bucket Z Y := by
    ext p
    simp only [mem_filter,Nat.mem_primesBelow,Nat.lt_ceil,bucket_iff,ez,Nat.cast_le]
    aesop
  have ff : (Q:ℝ)/H n*(∑m∈Richert.rough n z,g n m*deductions V Y m)/Y=∑p∈bucket Z Y,f p := by
    rw [sum_fee (z:=z),ps,mul_sum,sum_div]
    apply sum_congr rfl
    intro p hp
    have pp : (p:ℝ)≠0 := by exact_mod_cast (bucket_iff.mp hp).1.ne_zero
    dsimp only [f,price]
    field_simp [pp]
  have small := sum_le_sum (s:=range (2816-Z)) (fun j hj =>
    small_cell hQ (fun p => price Q n z p V Y) (cost (Z+j))
      (hc (Z+j) (by dsimp [Z]; omega) (by have := mem_range.mp hj; omega)))
  have big := MarkBuckets.total_sound hd (Y-2816) (fun j => cost (2816+j))
    (fun _ p => price Q n z p V Y)
    (fun j hj p hp => hc (2816+j) (by omega) (by omega) p hp)
  have se := partition Z (2816-Z) f
  have be := partition 2816 (Y-2816) f
  rw [Nat.add_sub_of_le low] at se
  rw [Nat.add_sub_of_le high] at be
  rw [←bucket_sub low high f] at ff
  rw [show (2:ℝ)^bits=(z:ℝ) by simp [z]]
  rw [ff,←se,←be,markSum,Nat.cast_add,Nat.cast_sum]
  exact add_le_add small big

private def limitsOK (r : FiniteMargins.SoftRow) : Bool :=
  let (_,b,bits,milli,_) := r
  decide (128*bits≤2816 ∧ 2816≤yscore b milli)

private theorem limits_all : FiniteMargins.soft.all limitsOK = true := by decide +kernel

/-- A row readout with the actual finite prime sums and the Dusart tail.
Every marked cell can use a packet or any sharper certified upper bound. -/
theorem of_cells {C : ℝ} (hd : Dusart56 C) {a b bits milli printed n top : ℕ}
    (row : (a,b,bits,milli,printed)∈FiniteMargins.soft)
    (lo : 2^a≤(n+1)^128) (hi : (n+1)^128≤2^b) {t : Table}
    (hard : Sound Grid.Q n top (2^bits).primesBelow t) (cost : ℕ→ℕ)
    (cells : ∀k,128*bits≤k → k<yscore b milli → ∀p∈bucket k (k+1),
      price Grid.Q n (2^bits) p ((level b:ℝ)-2*yscore b milli) (yscore b milli)≤cost k)
    (checked : 0<output Grid.Q t a b bits milli (markSum Grid.Q (128*bits) (yscore b milli) cost)) :
    InSquare n := by
  have h := List.all_eq_true.mp limits_all _ row
  simp only [limitsOK,decide_eq_true_eq] at h
  exact of_output row lo hi hard (markSum_sound hd (by decide) h.1 h.2 cost cells) checked

end
end LegendreP2.Greaves
