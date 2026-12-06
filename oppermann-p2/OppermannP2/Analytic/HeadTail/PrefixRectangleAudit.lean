import OppermannP2.Analytic.ScoreSieveFoldGeometry
import OppermannP2.Analytic.TentTailCount
import LegendreP2.Comparison
import OppermannP2.Analytic.HeadTail.ScoreSievePrefixFourierKernelExperiment

/-! The analytic tensor estimate supplies exactly the uniform kernel
bound required by the comparison masks, including on the divided axes. -/

namespace OppermannP2.PrefixRectangle

open Finset Real LegendreP2.Comparison
open ScoreSieveCoprime ScoreSieveOddTent ScoreSievePrefixFourierKernelExperiment

noncomputable section

theorem bounded_discrepancy {winLength center fold M N : ℕ} {X E rho : ℝ}
    (widthTwo : 2 ≤ winLength) (fp : 0 < fold) (mp : 0 < M) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (long : I ⊆ Ico M (2*M))
    (short : ∀ n ∈ J, N ≤ n ∧ n < 2*N ∧ Odd n)
    (recip : (∑ m ∈ I, 1/(m:ℝ)^2) ≤ E) (density : (J.card:ℝ) ≤ rho*N) (rho0 : 0 ≤ rho)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ center)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius winLength)/(2*fold) ≤ X) :
    let r := (halfRadius winLength:ℝ)/((2*fold:ℕ):ℝ)
    let Q := (M:ℝ)*N/(2*r)
    Bounded I J (fun m n => (discrepancy winLength center (fold*(m*n)) : ℂ))
      (r*min (uniformPrice M N X E rho Q) (smallPrice M N X E rho Q)) := by
  intro r Q a b ha hb
  exact prices widthTwo fp mp np xp I J a b long short recip density rho0 ha hb fits tl tu

/-- On every Möbius quotient, the phase support comes from the original
odd arguments. The quotient rectangle uses the same tensor theorem. -/
theorem bounded_fold {winLength center e M N : ℕ} {X E rho : ℝ}
    (widthTwo : 2 ≤ winLength) (ep : 0 < e) (mp : 0 < M) (np : 0 < N) (xp : 0 < X)
    (I J : Finset ℕ) (long : I ⊆ Ico M (2*M)) (short : J ⊆ Ico N (2*N))
    (longOdd : ∀ m ∈ I, Odd m) (shortOdd : ∀ n ∈ J, Odd n)
    (area : 4*M*N ≤ center)
    (recip : (∑ m ∈ dividedAxis I e, 1/(m:ℝ)^2) ≤ E)
    (density : ((dividedAxis J e).card:ℝ) ≤ rho*quotientBase N e) (rho0 : 0 ≤ rho)
    (tl : X/2 ≤ (center:ℝ)/(2*(e^2:ℕ)))
    (tu : ((center:ℝ)+2*halfRadius winLength)/(2*(e^2:ℕ)) ≤ X) :
    let r := (halfRadius winLength:ℝ)/((2*e^2:ℕ):ℝ)
    let Q := (quotientBase M e:ℝ)*quotientBase N e/(2*r)
    Bounded (dividedAxis I e) (dividedAxis J e)
      (fun m n => (discrepancy winLength center (e^2*(m*n)) : ℂ))
      (r * min (uniformPrice (quotientBase M e) (quotientBase N e) X E rho Q)
        (smallPrice (quotientBase M e) (quotientBase N e) X E rho Q)) := by
  have foldedShort (n : ℕ) (hn : n ∈ dividedAxis J e) := (mem_Ico.mp (dividedAxis_box ep short hn))
  have bounds (n : ℕ) (hn : n ∈ dividedAxis J e) :
      quotientBase N e ≤ n ∧ n < 2*quotientBase N e ∧ Odd n :=
    ⟨(foldedShort n hn).1, (foldedShort n hn).2, (Nat.odd_mul.mp
      (shortOdd _ ((mem_dividedAxis ep).mp hn))).2⟩
  have fits (m : ℕ) (hm : m ∈ dividedAxis I e) (n : ℕ) (hn : n ∈ dividedAxis J e) :
      0 < e^2*(m*n) ∧ Odd (e^2*(m*n)) ∧ e^2*(m*n) ≤ center := by
    have hi := (mem_dividedAxis ep).mp hm
    have hj := (mem_dividedAxis ep).mp hn
    rcases mem_Ico.mp (long hi) with ⟨ml, mu⟩
    rcases mem_Ico.mp (short hj) with ⟨nl, nu⟩
    rw [show e^2*(m*n) = (e*m)*(e*n) by ring]
    refine ⟨Nat.mul_pos (mp.trans_le ml) (np.trans_le nl), Nat.odd_mul.mpr ⟨longOdd _ hi, shortOdd _ hj⟩, ?_⟩
    exact (Nat.mul_le_mul mu.le nu.le).trans (by
      calc
        (2*M)*(2*N) = 4*M*N := by ring
        _ ≤ center := area)
  exact bounded_discrepancy widthTwo (pow_pos ep _) (quotientBase_pos mp ep) (quotientBase_pos np ep) xp
    _ _ (dividedAxis_box ep long) bounds recip density rho0 fits tl tu

theorem moduli_below_center {X : ℝ} {M N A : ℕ} (xp : 0 < X)
    (height : 1000 ≤ log X) (mp : 0 < M) (np : 0 < N)
    (area : log (M:ℝ) + log (N:ℝ) ≤ (11/20:ℝ)*log X)
    (center : X/2 ≤ A) : 4*M*N ≤ A := by
  have mr : (0 : ℝ) < M := by exact_mod_cast mp
  have nr : (0 : ℝ) < N := by exact_mod_cast np
  have base : log (2:ℝ) ≤ 1 := by
    have bound := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at bound
    exact bound
  have four : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  have cap : (4:ℝ)*M*N ≤ X/2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity : (4:ℝ)*M ≠ 0) nr.ne', log_mul (by norm_num : (4:ℝ) ≠ 0) mr.ne',
      log_div xp.ne' (by norm_num : (2:ℝ) ≠ 0), four]
    linarith only [base, area, height]
  exact_mod_cast cap.trans center

/-- All phases produced by the odd tent, including after a divisor fold,
lie in the same scaled half of the reference range. -/
theorem actual_window_scale {n A B fold : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A)
    (hab : A ≤ B) (hb : B ≤ n^2+2*n) (fp : 0 < fold) :
    let X := (TentTailCount.reference n)/(2*fold:ℕ)
    X/2 ≤ (A:ℝ)/(2*fold:ℕ) ∧
      ((A:ℝ)+2*halfRadius (B-A))/(2*fold:ℕ) ≤ X := by
  intro X
  have fpR : (0:ℝ) < ((2*fold:ℕ):ℝ) := by exact_mod_cast (by positivity : 0 < 2*fold)
  have nSquare : 2*n ≤ n^2 := by
    calc
      2*n ≤ n*n := Nat.mul_le_mul_right _ hn
      _ = n^2 := by ring
  have low : TentTailCount.reference n / 2 ≤ (A:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast (show n^2+2*n ≤ A*2 by omega)
  have widthCap : 2*halfRadius (B-A) ≤ B-A := by
    unfold halfRadius
    omega
  have natHigh : A + 2*halfRadius (B-A) ≤ n^2+2*n := by omega
  refine ⟨?_, ?_⟩
  · dsimp only [X]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right low fpR.le
  · have high : (A:ℝ) + 2*halfRadius (B-A) ≤ TentTailCount.reference n := by
      exact_mod_cast natHigh
    exact div_le_div_of_nonneg_right high fpR.le

#print axioms bounded_discrepancy
#print axioms bounded_fold
#print axioms moduli_below_center
#print axioms actual_window_scale

end
end OppermannP2.PrefixRectangle
