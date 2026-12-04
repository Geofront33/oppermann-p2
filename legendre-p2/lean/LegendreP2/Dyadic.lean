module

public import LegendreP2.Certificate
public import LegendreP2.WeightedCertificate
public import LegendreP2.WindowMass

@[expose] public section

namespace LegendreP2.Dyadic
open WeightedCertificate

def Q : ℕ := 2^43
def Z (a : ℕ) := (404*(a/4)+500)/1000
def Y (a : ℕ) := (1959*(a/4)+500)/1000
def L (a b : ℕ) := Q*(3*Y a-b)/Y a
def D (a : ℕ) := (6*((Q*124*Z a+399)/400)+Q-1)/Q
noncomputable def cutoff (a : ℕ) := (2:ℝ)^((Z a:ℝ)/4)

noncomputable def survivors (n a : ℕ) : Finset ℕ := by
  classical
  exact (WindowMass.interval n).filter
    (fun m => ∀ p : ℕ, p.Prime → p ∣ m → cutoff a ≤ p)

private def geometry (r : Certificate.Row) : Bool :=
  let (a,b,_) := r
  decide (2096 ≤ a ∧ 0 < Z a ∧ 0 < Y a ∧ 2*Y a ≤ b ∧ b < 3*Y a ∧ b ≤ Z a + 2*Y a)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem geometry_checked : Certificate.dyadicRows.all geometry = true := by decide +kernel

/-- The per-cell inputs not contained in the recorded three-column table.
The three sums are over the actual rough integers of the square interval. -/
def RowEstimates (n a b k : ℕ) : Prop :=
  ∃ (scale : ℝ) (B : ℕ) (M F : ℤ), 0 < scale ∧
    Real.sqrt (n^2+2*n : ℕ) ≤ (124*(Z a:ℝ)/400)*scale ∧
    (B:ℝ)*scale ≤ (Q:ℝ)*∑ m ∈ survivors n a, WindowMass.weight n m ∧
    (Q:ℝ)*(∑ m ∈ survivors n a, WindowMass.weight n m * debit (Y a) m) ≤ (M:ℝ)*(Y a)*scale ∧
    (F:ℝ)*(Y a)*scale ≤ (Q:ℝ)*(∑ m ∈ survivors n a, WindowMass.weight n m * refund b (Y a) m) ∧
    (k:ℤ) ≤ ((B*L a b/Q : ℕ):ℤ)-M-(D a:ℤ)+F

/-- For each n in the actual 540-row range, the numerical coverage,
    elementary geometry and sign tests are already discharged. -/
theorem inSquare_of_row_estimates {n : ℕ} (hn : 1 ≤ n)
    (lo : 2096 ≤ DoubleMark.score (n^2+2*n)) (hi : DoubleMark.score (n^2+2*n) < 3824)
    (est : ∀ a b k : ℕ, (a,b,k) ∈ Certificate.dyadicRows →
      (a:ℝ) ≤ DoubleMark.score (n^2+2*n) → DoubleMark.score (n^2+2*n) < b →
      RowEstimates n a b k) : InSquare n := by
  classical
  obtain ⟨a,b,k,hr,ha,hb,hk⟩ := Certificate.covers Certificate.dyadic_table _ lo hi
  obtain ⟨scale,B,M,F,hs,hnorm,hbase,hmarks,hpairs,hmargin⟩ := est a b k hr ha hb
  have hg := List.all_eq_true.mp geometry_checked (a,b,k) hr
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) = true at hg
  obtain ⟨ha0,hz,hy,h2,h3,hz'⟩ := of_decide_eq_true hg
  have hz0 : (0:ℝ) < Z a := by exact_mod_cast hz
  have hy0 : (0:ℝ) < Y a := by exact_mod_cast hy
  have hy2 : (2:ℝ)*Y a ≤ b := by exact_mod_cast h2
  have hy3 : (b:ℝ) < 3*Y a := by exact_mod_cast h3
  have hcompat : (b:ℝ) - 2*Y a ≤ 4*Real.logb 2 (cutoff a) := by
    have h' : (b:ℝ) ≤ Z a + 2*(Y a:ℝ) := by exact_mod_cast hz'
    rw [cutoff, Real.logb_rpow (by norm_num) (by norm_num)]; linarith
  have hX : (0:ℝ) < ((n^2+2*n:ℕ):ℝ) := by positivity
  have hh : (a/4:ℕ) ≤ Real.logb 2 ((n^2+2*n:ℕ):ℝ) := by
    have h' : ((a/4:ℕ):ℝ)*4 ≤ a := by exact_mod_cast Nat.div_mul_le_self a 4
    unfold DoubleMark.score at ha
    linarith
  have ht := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hX).mp hh
  rw [Real.rpow_natCast] at ht
  have hnX : (n:ℝ) ≤ Real.sqrt ((n^2+2*n:ℕ):ℝ) := by
    apply Real.le_sqrt_of_sq_le; push_cast; linarith
  have square := height_cell_square_component (h := a/4) (by omega) hnX ht
    (by linarith : 0 ≤ 3*(Y a:ℝ)-b) (by linarith : 3*(Y a:ℝ)-b ≤ Y a) hs.le hnorm
  have hround : (L a b:ℝ)*(Y a:ℝ) ≤ (Q:ℝ)*(3*(Y a:ℝ)-b) := by
    have hnat := Nat.div_mul_le_self (Q*(3*Y a-b)) (Y a)
    have hreal : (L a b:ℝ)*(Y a:ℝ) ≤ (Q:ℝ)*((3*Y a-b:ℕ):ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub h3.le, Nat.cast_mul, Nat.cast_ofNat] at hreal
  apply inSquare_of_components hn (survivors n a) (WindowMass.weight n)
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (by linarith : 0 < (Z a:ℝ)/4))
    hy0 hs hcompat (by linarith) hb.le _ _ _ (Q := Q) (B := B) (L := L a b)
    (M := M) (D := (D a:ℤ)) (F := F) (by decide) hround hbase hmarks hpairs
  · simpa only [Int.cast_natCast, D, Q, Z, cutoff] using square
  · exact lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k)) hmargin
  · intro m _
    change 0 ≤ WindowMass.rawTent n m / n ∧ WindowMass.rawTent n m / n ≤ 1
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    constructor
    · exact div_nonneg (le_max_left _ _) hn'.le
    · apply (div_le_one hn').mpr
      exact max_le hn'.le (sub_le_self _ (abs_nonneg _))
  · intro m hm
    exact Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1
  · intro m hm
    exact (Finset.mem_filter.mp hm).2

end LegendreP2.Dyadic
