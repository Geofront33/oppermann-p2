import OppermannP2.D9Margin

/-! Use one analytic price below a split and the physical price above it. -/

namespace OppermannP2.D9Terminal

open Finset LegendreP2 FineD9 SievePointwise
open HalfTable (Table Bounds scale halfTableVolume quarterPrefix)
open DyadicPrimeMass (Theta4 boundary)

set_option maxHeartbeats 1100000

theorem holdsAt_of_readouts (theta : Theta4) {n a J z Y width offset split F : ℕ} {t : Table}
    (hn : 1999 ≤ n) (hz : 160 ≤ z) (hzy : z < Y)
    (heightLo : 2^a ≤ (n^2+2*n)^4) (heightHi : (n^2+2*n)^4 ≤ 2^J)
    (low : 2*Y ≤ J) (high : J < 3*Y) (compat : J ≤ z+2*Y)
    (live : offset+4*Y < width) (splitLo : z/4 ≤ split) (splitHi : split ≤ (Y-1)/4+1)
    (harmonic spatial : ℕ → ℕ) {B H S T : ℕ}
    (table : ∀ A ∈ ({n^2,n*(n+1)} : Finset ℕ), Bounds offset n A width (quarterPrefix z) t)
    (marks : ∀ A ∈ ({n^2,n*(n+1)} : Finset ℕ), ∀ i∈Ico (z/4) split,
      (scale:ℝ)*∑ p∈FinePrimeMass.block (markedBitLo z i) (markedBitHi Y i),
        max 0 ((Y:ℝ)-score p)*SieveMass.cofactorMass n A p (boundary z) ≤
        ((harmonic i+spatial i:ℕ):ℝ)*Y*halfTableVolume n z)
    (pairs : ∀ A ∈ ({n^2,n*(n+1)} : Finset ℕ),
      (F:ℝ)*Y*halfTableVolume n z ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary z), halfTent n A m * refund (J:ℝ) Y m)
    (rough : B ≤ scale-t false offset)
    (harmonicSum : (∑ i∈Ico (z/4) split,harmonic i) ≤ H)
    (spatialSum : (∑ i∈Ico (z/4) split,spatial i) ≤ S)
    (topSum : (∑ i∈Ico split ((Y-1)/4+1),markedBitWords t offset z Y i) ≤ T)
    (positive : (0:ℤ) < ((B*initialWord J Y/scale:ℕ):ℤ) -
      ((H+S+T:ℕ):ℤ) - dyadicSquareDebit a z scale+F) : HoldsAt n := by
  let bill := markedBitWords t offset z Y
  let prices (i : ℕ) := if i<split then harmonic i+spatial i else bill i
  refine holdsAt_of_margin_with_upper theta hn hz hzy heightLo heightHi low high compat le_rfl
    (by omega) live prices table ?_ pairs ?_
  · intro A hA i hi
    by_cases inside : i<split
    · simpa only [prices,ite_eq_left inside] using
        marks A hA i (mem_Ico.mpr ⟨(mem_Icc.mp hi).1,inside⟩)
    · simpa only [prices,ite_eq_right inside,bill] using
        markedBitWords_sound theta (by omega) hz hzy hi live (table A hA)
  · have allMarks : Icc (z/4) ((Y-1)/4) = Ico (z/4) ((Y-1)/4+1) := by
      ext i
      simp only [mem_Icc,mem_Ico]
      omega
    have leading : (∑ i∈Ico (z/4) split,prices i) ≤ H+S := by
      calc
        _ = ∑ i∈Ico (z/4) split,(harmonic i+spatial i) :=
          sum_congr rfl (fun i hi => ite_eq_left (mem_Ico.mp hi).2)
        _ ≤ _ := by
          rw [sum_add_distrib]
          exact Nat.add_le_add harmonicSum spatialSum
    have trailing : (∑ i∈Ico split ((Y-1)/4+1),prices i) ≤ T := by
      calc
        _ = ∑ i∈Ico split ((Y-1)/4+1),bill i :=
          sum_congr rfl (fun i hi => ite_eq_right (not_lt_of_ge (mem_Ico.mp hi).1))
        _ ≤ _ := topSum
    have markCost : (∑ i∈Icc (z/4) ((Y-1)/4), min (prices i) (bill i)) ≤ H+S+T := by
      apply (sum_le_sum (fun i _ => min_le_left (prices i) (bill i))).trans
      rw [allMarks,←sum_Ico_consecutive prices splitLo splitHi]
      exact Nat.add_le_add leading trailing
    have paid : ((∑ i∈Icc (z/4) ((Y-1)/4), min (prices i) (bill i):ℕ):ℤ) ≤
        ((H+S+T:ℕ):ℤ) := by exact_mod_cast markCost
    have grossNat : B*initialWord J Y/scale ≤ (scale-t false offset)*initialWord J Y/scale :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ rough)
    have gross : ((B*initialWord J Y/scale:ℕ):ℤ) ≤
        (((scale-t false offset)*initialWord J Y/scale:ℕ):ℤ) := by exact_mod_cast grossNat
    change (0:ℤ) < _ - ((∑ i∈Icc (z/4) ((Y-1)/4), min (prices i) (bill i):ℕ):ℤ) - _ + _
    linarith only [paid,gross,positive]

theorem of_binary_height_cells {n first last : ℕ}
    (cells : ∀ h, first≤h → h<last → 2^h≤(n+1)^2-1 → (n+1)^2-1<2^(h+1) → HoldsAt n)
    (lo : 2^first≤(n+1)^2-1) (hi : (n+1)^2-1<2^last) : HoldsAt n := by
  let X := (n+1)^2-1
  let h := X.log2
  have xpos : 0<X := (Nat.two_pow_pos first).trans_le lo
  have base : 2^h≤X := Nat.log2_self_le xpos.ne'
  have cap : X<2^(h+1) := @Nat.lt_log2_self X
  have lower : first≤h := by
    by_contra! short
    exact (lo.trans_lt (cap.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).false
  have upper : h<last := by
    by_contra! long
    exact ((Nat.pow_le_pow_right (by decide) long).trans_lt (base.trans_lt hi)).false
  exact cells h lower upper base cap

#print axioms holdsAt_of_readouts

end OppermannP2.D9Terminal
