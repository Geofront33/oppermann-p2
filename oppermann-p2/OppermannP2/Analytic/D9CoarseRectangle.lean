import OppermannP2.Analytic.D9CoarseProfileSpatial

/-! Directed (D5) rectangle prices that retain both support densities. -/

namespace OppermannP2.D9CoarseProfile

open Finset Real BrunBudget BrunFourier

private theorem perTerm {n A T P : ℕ} (hn : 1999 ≤ n) (hT : 0 < T) (hP : 0 < P)
    {m d : ℕ} (hm : m ∈ Ico T (2*T)) (hd : d ∈ Ico P (2*P)) {w c : ℝ}
    (wb : |w| ≤ 1) (cb : |c| ≤ 1) :
    |w*c*halfTentDivisorDiscrepancy n A (m*d)| ≤ min 1 ((T:ℝ)*P/halfRadius n) := by
  have mp := mem_Ico.mp hm
  have dp := mem_Ico.mp hd
  have pos : 0 < m*d := Nat.mul_pos (hT.trans_le mp.1) (hP.trans_le dp.1)
  have base := halfTent_discrepancy_bound (n:=n) (A:=A) (by omega) pos
  have rad : (0:ℝ) < halfRadius n := Nat.cast_pos.mpr (by unfold halfRadius; omega)
  have mulBound : (m:ℝ)*d ≤ 4*((T:ℝ)*P) := by
    have ub : m*d ≤ (2*T)*(2*P) := Nat.mul_le_mul mp.2.le dp.2.le
    have cast : (m:ℝ)*d ≤ (2*(T:ℝ))*(2*(P:ℝ)) := by exact_mod_cast ub
    linarith only [cast]
  have fraction : ((m*d:ℕ):ℝ)/(4*halfRadius n) ≤ (T:ℝ)*P/halfRadius n := by
    push_cast
    exact (div_le_div_of_nonneg_right mulBound (by positivity)).trans_eq (by field_simp)
  rw [abs_mul,abs_mul]
  have wp : |w| * |c| ≤ 1 := by simpa using mul_le_mul wb cb (abs_nonneg _) zero_le_one
  exact (mul_le_of_le_one_left (abs_nonneg _) wp).trans
    (base.trans (min_le_min le_rfl fraction))

private theorem root_le_radius {n : ℕ} (hn : 1999 ≤ n) :
    sqrt ((n:ℝ)^2+2*n) ≤ 200/99*(halfRadius n:ℝ) := by
  have root : sqrt ((n:ℝ)^2+2*n) ≤ (n:ℝ)+1 := by
    exact (sqrt_le_left (by positivity)).mpr (by nlinarith)
  have h : (999:ℝ)*(n+1) ≤ 2000*(halfRadius n:ℝ) := by exact_mod_cast halfRadius_lower hn
  have nonnegative : (0:ℝ) ≤ (halfRadius n:ℝ) := Nat.cast_nonneg _
  linarith only [root,h,nonnegative]

private theorem lower_root {n a : ℕ} (score : (2:ℕ)^a ≤ (n^2+2*n)^4) :
    binaryPower ((a:ℝ)/8) ≤ sqrt ((n:ℝ)^2+2*n) := by
  have s : (2:ℝ)^a ≤ ((n:ℝ)^2+2*n)^4 := by exact_mod_cast score
  have v := rpow_le_rpow (by positivity) s (by norm_num : (0:ℝ)≤1/8)
  rw [← rpow_natCast (2:ℝ) a, ← rpow_natCast ((n:ℝ)^2+2*n) 4,
    ← rpow_mul (by norm_num : (0:ℝ)≤2), ← rpow_mul (by positivity : (0:ℝ)≤(n:ℝ)^2+2*n)] at v
  norm_num at v
  rw [sqrt_eq_rpow]
  simpa [binaryPower,div_eq_mul_inv] using v

private theorem rectangle_count {n A T P : ℕ} (hn : 1999 ≤ n) (hT : 0 < T) (hP : 0 < P)
    (M B : Finset ℕ) (w c : ℕ → ℝ) (mbox : M ⊆ Ico T (2*T)) (bbox : B ⊆ Ico P (2*P))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1) :
    |halfTentRectangle n A M B w c| ≤ (M.card:ℝ)*B.card*min 1 ((T:ℝ)*P/halfRadius n) := by
  unfold halfTentRectangle
  calc
    _ ≤ ∑ m ∈ M, ∑ d ∈ B, |w m*c d*halfTentDivisorDiscrepancy n A (m*d)| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ ∈ M, ∑ _ ∈ B, min 1 ((T:ℝ)*P/halfRadius n) :=
      sum_le_sum fun m hm => sum_le_sum fun d hd => perTerm hn hT hP (mbox hm) (bbox hd) (mw m hm) (bc d hd)
    _ = _ := by simp [mul_assoc]

def directWord (rho tau first second : ℕ) : ℕ :=
  productWord (productWord rho tau) (min first (scaleWord second 200 99))

/-- The two unrounded D5 branches share the same two support densities. -/
theorem direct_normalized {n A p t a : ℕ} (hn : 1999 ≤ n) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    {rho tau : ℕ} (mCount : (M.card:ℝ) ≤ value tau*(2:ℝ)^t)
    (bCount : (B.card:ℝ) ≤ value rho*(2:ℝ)^p) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤ value (productWord rho tau)*
      min (binaryPower (((8*((t:ℤ)+p)-a:ℤ):ℝ)/8))
        ((200/99:ℝ)*binaryPower (((4*(2*((t:ℤ)+p))-a:ℤ):ℝ)/4)) := by
  let S := sqrt ((n:ℝ)^2+2*n)
  let U := binaryPower ((a:ℝ)/8)
  let V : ℝ := (2:ℝ)^t*2^p
  have US : U ≤ S := lower_root score
  have Up : 0 < U := binaryPower_pos _
  have Sp := Up.trans_le US
  have Rp : (0:ℝ) < halfRadius n := Nat.cast_pos.mpr (by unfold halfRadius; omega)
  have Vn : 0 ≤ V := by unfold V; positivity
  have exactCount := rectangle_count (A:=A) hn (by positivity) (by positivity) M B w c mbox bbox mw bc
  push_cast at exactCount
  have count : (M.card:ℝ)*B.card ≤ value (productWord rho tau)*V := by
    have hn' : 0 ≤ value tau*(2:ℝ)^t := by unfold value; positivity
    have b := mul_le_mul mCount bCount (Nat.cast_nonneg _) hn'
    have h := mul_le_mul_of_nonneg_right (productWord_sound rho tau) Vn
    apply le_trans b
    convert h using 1 <;> dsimp [V] <;> ring
  have point := (mul_le_mul_of_nonneg_right count (show 0 ≤ min 1 (V/halfRadius n) by positivity))
  have main := div_le_div_of_nonneg_right (exactCount.trans point) Sp.le
  have powOne : V/U = binaryPower ((((8*((t:ℤ)+p)-a):ℤ):ℝ)/8) := by
    unfold V U binaryPower
    rw [← rpow_natCast (2:ℝ) t, ← rpow_natCast (2:ℝ) p, ← rpow_add (by norm_num),
      ← rpow_sub (by norm_num)]
    congr 1
    push_cast
    ring
  have powTwo : V^2/U^2 = binaryPower ((((4*(2*((t:ℤ)+p))-a):ℤ):ℝ)/4) := by
    rw [← div_pow,powOne]
    unfold binaryPower
    rw [← rpow_mul_natCast (by norm_num)]
    congr 1
    push_cast
    ring
  have linear : V/S ≤ binaryPower ((((8*((t:ℤ)+p)-a):ℤ):ℝ)/8) :=
    (div_le_div_of_nonneg_left Vn Up US).trans_eq powOne
  have quadratic : V*(V/halfRadius n)/S ≤ (200/99:ℝ)*
      binaryPower ((((4*(2*((t:ℤ)+p))-a):ℤ):ℝ)/4) := by
    have rad := root_le_radius hn
    have factor : S/(halfRadius n:ℝ) ≤ 200/99 := (div_le_iff₀ Rp).mpr rad
    have Vstep := div_le_div_of_nonneg_left (sq_nonneg V) (by positivity : 0 < U^2)
      (pow_le_pow_left₀ Up.le US 2)
    have middle := Vstep.trans_eq powTwo
    have res := mul_le_mul factor middle (by positivity) (by norm_num : (0:ℝ)≤200/99)
    calc
      _ = (V^2/S^2)*(S/(halfRadius n:ℝ)) := by field_simp [Rp.ne',Sp.ne']
      _ = (S/(halfRadius n:ℝ))*(V^2/S^2) := by ring
      _ ≤ _ := res
  have bound : V*min 1 (V/halfRadius n)/S ≤ min
      (binaryPower ((((8*((t:ℤ)+p)-a):ℤ):ℝ)/8))
      ((200/99:ℝ)*binaryPower ((((4*(2*((t:ℤ)+p))-a):ℤ):ℝ)/4)) := by
    apply le_min
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left ..) Vn) Sp.le).trans
        (by simpa using linear)
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right ..) Vn) Sp.le).trans quadratic
  refine main.trans ?_
  rw [mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left bound (by unfold value; positivity)

/-- Evaluate the common unrounded expression using an outward D5 word. -/
theorem direct_word_bound {p t a rho tau first second : ℕ}
    (firstPower : PowerWord (8*((t:ℤ)+p)-a) 8 first)
    (secondPower : PowerWord (4*(2*((t:ℤ)+p))-a) 4 second) :
    value (productWord rho tau)*min (binaryPower (((8*((t:ℤ)+p)-a:ℤ):ℝ)/8))
      ((200/99:ℝ)*binaryPower (((4*(2*((t:ℤ)+p))-a:ℤ):ℝ)/4)) ≤ value (directWord rho tau first second) := by
  have linear := powerWord_sound (by decide : 0<8) firstPower
  have quadratic := (mul_le_mul_of_nonneg_left (powerWord_sound (by decide : 0<4) secondPower)
    (by norm_num : (0:ℝ)≤200/99)).trans (scaleWord_sound second 200 99 (by decide))
  unfold directWord
  have bound := min_le_min linear quadratic
  rcases le_total first (scaleWord second 200 99) with left | right
  · rw [min_eq_left left]
    exact (mul_le_mul_of_nonneg_left (bound.trans (min_le_left ..))
      (by unfold value; positivity)).trans (productWord_sound _ _)
  · rw [min_eq_right right]
    exact (mul_le_mul_of_nonneg_left (bound.trans (min_le_right ..))
      (by unfold value; positivity)).trans (productWord_sound _ _)

/-- Either branch of (D5) may be selected by the checked price table. -/
theorem direct_price {n A p t a : ℕ} (hn : 1999 ≤ n) (score : (2:ℕ)^a ≤ (n^2+2*n)^4)
    (M B : Finset ℕ) (w c : ℕ → ℝ)
    (mbox : M ⊆ Ico (2^t) (2*2^t)) (bbox : B ⊆ Ico (2^p) (2*2^p))
    (mw : ∀ m ∈ M, |w m| ≤ 1) (bc : ∀ d ∈ B, |c d| ≤ 1)
    {rho tau first second : ℕ} (mCount : (M.card:ℝ) ≤ value tau*(2:ℝ)^t)
    (bCount : (B.card:ℝ) ≤ value rho*(2:ℝ)^p)
    (firstPower : PowerWord (8*((t:ℤ)+p)-a) 8 first)
    (secondPower : PowerWord (4*(2*((t:ℤ)+p))-a) 4 second) :
    |halfTentRectangle n A M B w c|/sqrt ((n:ℝ)^2+2*n) ≤ value (directWord rho tau first second) :=
  (direct_normalized hn score M B w c mbox bbox mw bc mCount bCount).trans (direct_word_bound firstPower secondPower)

#print axioms direct_normalized
#print axioms direct_word_bound
#print axioms direct_price

end OppermannP2.D9CoarseProfile
