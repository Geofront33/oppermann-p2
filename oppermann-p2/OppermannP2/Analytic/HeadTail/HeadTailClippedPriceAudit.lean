import OppermannP2.Analytic.HeadTail.HeadTailDiagonalAudit
import OppermannP2.Analytic.HeadTail.ScoreSievePrefixPointwiseMomentsExperiment

/-! The two available Fourier prices can be mixed without charging the
inverse and positive terms at their small-area constants. -/
namespace OppermannP2.HeadTailDiagonal

open Real
open ScoreSieveFrequencyBoxExperiment (diagonal inverse positive)
open ScoreSievePrefixFourierKernelExperiment (uniformPrice smallPrice)
open ScoreSievePrefixPointwiseMomentsExperiment (diagonal_moment)
open PrefixCrossedMomentsAudit (dyad)
open private dyad_pos dyad_add from OppermannP2.Analytic.HeadTail.PrefixCrossedMomentsAudit

theorem mixed_price {D U P Q : ℝ} (d0 : 0 ≤ D) (u0 : 0 ≤ U) (p0 : 0 ≤ P) (qp : 0 < Q) :
    min (6.27*D*Q^(1/2:ℝ)+15.2*U*Q+24.6*P*Q^(5/4:ℝ))
        (Q^2*(20.1*D+26*U+34*P)) ≤
      6.27*D*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))+
        15.2*U*Q+24.6*P*Q^(5/4:ℝ) := by
  by_cases small : Q ≤ 5/11
  · have cq : (11/5:ℝ)*Q ≤ 1 := by linarith only [small]
    have q1 : Q ≤ 1 := small.trans (by norm_num)
    have cqr : ((11/5:ℝ)*Q)^(3/2:ℝ) ≤ 1 :=
      (rpow_le_rpow (by positivity) cq (by norm_num)).trans_eq (one_rpow _)
    rw [min_eq_right cqr]
    apply (min_le_right _ _).trans
    have qadd (x y : ℝ) (h : x+y=(2:ℝ)) : Q^x*Q^y=Q^2 := by
      rw [←rpow_add qp,h]
      exact rpow_natCast Q (2:ℕ)
    have constant : 20.1 ≤ 6.27*((11/5:ℝ)^(3/2:ℝ)) := by
      have root : (37/25:ℝ) ≤ sqrt (11/5) := (le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
      rw [sqrt_eq_rpow] at root
      rw [show (3/2:ℝ)=1+1/2 by norm_num,rpow_add (by norm_num : 0 < (11/5:ℝ)),rpow_one]
      linarith only [root]
    have diagonalBound : Q^2*(20.1*D) ≤ 6.27*D*Q^(1/2:ℝ)*(((11/5:ℝ)*Q)^(3/2:ℝ)) := by
      rw [mul_rpow (by norm_num : 0 ≤ (11/5:ℝ)) qp.le]
      calc
        _ ≤ Q^2*(6.27*((11/5:ℝ)^(3/2:ℝ))*D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right constant d0) (sq_nonneg _)
        _ = _ := by rw [←qadd (1/2) (3/2) (by norm_num)]; ring
    have inverseCoeff : 26*Q ≤ 15.2 := by linarith only [small]
    have inverseBound : Q^2*(26*U) ≤ 15.2*U*Q := by
      calc
        _ = (26*Q)*(U*Q) := by ring
        _ ≤ 15.2*(U*Q) := mul_le_mul_of_nonneg_right inverseCoeff (by positivity)
        _ = _ := by ring
    have rootUpper : Q^(3/4:ℝ) ≤ 7/10 := by
      calc
        _ ≤ Q^(1/2:ℝ) := rpow_le_rpow_of_exponent_ge qp q1 (by norm_num)
        _ = sqrt Q := (sqrt_eq_rpow _).symm
        _ ≤ sqrt (5/11:ℝ) := sqrt_le_sqrt small
        _ ≤ _ := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have posCoeff : 34*Q^(3/4:ℝ) ≤ 24.6 := by linarith only [rootUpper]
    have posBound : Q^2*(34*P) ≤ 24.6*P*Q^(5/4:ℝ) := by
      calc
        _ = (34*Q^(3/4:ℝ))*(P*Q^(5/4:ℝ)) := by rw [←qadd (5/4) (3/4) (by norm_num)]; ring
        _ ≤ 24.6*(P*Q^(5/4:ℝ)) := mul_le_mul_of_nonneg_right posCoeff (by positivity)
        _ = _ := by ring
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add diagonalBound inverseBound) posBound
  · have cq : 1 ≤ (11/5:ℝ)*Q := by linarith only [le_of_not_ge small]
    rw [min_eq_left (one_le_rpow cq (by norm_num))]
    simp

/-- Uses the actual kernel prices and the same value of Q on every term. -/
theorem kernel_mixed_price (M N : ℕ) (X E rho Q : ℝ) (rho0 : 0 ≤ rho) (qp : 0 < Q) :
    min (uniformPrice M N X E rho Q) (smallPrice M N X E rho Q) ≤
      6.27*diagonal M N E*Q^(1/2:ℝ)*min 1 (((11/5:ℝ)*Q)^(3/2:ℝ))+
        15.2*inverse M N X E rho*Q+24.6*positive M N X E rho*Q^(5/4:ℝ) := by
  unfold uniformPrice smallPrice
  exact mixed_price (sqrt_nonneg _) (mul_nonneg rho0 (sqrt_nonneg _))
    (mul_nonneg rho0 (sqrt_nonneg _)) qp


/-- The normalized dyadic Fourier prices use physical radius `r`, so
their frequency ratio is `M*N/r`. Their external factor is `r/2`. -/
theorem dyadic_kernel_mixed_price_exact (k : ℕ×ℕ) {X eta rho r : ℝ}
    (eta0 : 0 ≤ eta) (rho0 : 0 ≤ rho) (rp : 0 < r) :
    let M : ℕ := 2^k.1
    let N : ℕ := 2^k.2
    let Q := (M:ℝ)*N/r
    min (uniformPrice M N X (eta^2/M) rho Q) (smallPrice M N X (eta^2/M) rho Q) ≤
      6.27*eta*sqrt (8+(k.2:ℝ)*log 2)*sqrt (dyad (k.1:ℝ)/r)*clip (3/2) (11/5) r k +
        15.2*inverse M N X (eta^2/M) rho*Q+
        24.6*positive M N X (eta^2/M) rho*Q^(5/4:ℝ) := by
  let M : ℕ := 2^k.1
  let N : ℕ := 2^k.2
  let Q := (M:ℝ)*N/r
  change min (uniformPrice M N X (eta^2/M) rho Q) (smallPrice M N X (eta^2/M) rho Q) ≤ _
  have mp : 0 < M := by unfold M; positivity
  have np : 0 < N := by unfold N; positivity
  have qp : 0 < Q := by unfold Q; positivity
  have cast_axis (i : ℕ) : ((2^i:ℕ):ℝ) = dyad (i:ℝ) := by
    push_cast
    unfold dyad
    exact (rpow_natCast _ _).symm
  have mx : (M:ℝ) = dyad (k.1:ℝ) := cast_axis k.1
  have lx : log (N:ℝ) = (k.2:ℝ)*log 2 := by unfold N; push_cast; rw [log_pow]
  have cq : min 1 (((11/5:ℝ)*Q)^(3/2:ℝ)) = clip (3/2) (11/5) r k := by
    unfold Q clip
    rw [mx,cast_axis k.2,dyad_add]
    congr 2
    ring
  have weight : 2*(4+log (N:ℝ)/2) = 8+(k.2:ℝ)*log 2 := by rw [lx]; ring
  have cm := kernel_mixed_price M N X (eta^2/M) rho Q rho0 qp
  have cm_eq : diagonal M N (eta^2/M)*Q^(1/2:ℝ) =
      eta*sqrt (2*(4+log (N:ℝ)/2))*sqrt ((M:ℝ)/r) :=
    diagonal_moment mp np eta0 rp
  rw [mul_assoc (6.27:ℝ),cm_eq,cq,weight] at cm
  have eq : (6.27:ℝ)*(eta*sqrt (8+(k.2:ℝ)*log 2)*sqrt ((M:ℝ)/r))*clip (3/2) (11/5) r k =
      6.27*eta*sqrt (8+(k.2:ℝ)*log 2)*sqrt (dyad (k.1:ℝ)/r)*clip (3/2) (11/5) r k := by
    rw [mx]
    ring
  rw [eq] at cm
  exact cm

/-- Compatibility bound with the one-cell cushion in `clippedDiagonal`. -/
theorem dyadic_kernel_mixed_price (k : ℕ×ℕ) {X eta rho r : ℝ}
    (eta0 : 0 ≤ eta) (rho0 : 0 ≤ rho) (rp : 0 < r) :
    let M : ℕ := 2^k.1
    let N : ℕ := 2^k.2
    let Q := (M:ℝ)*N/r
    min (uniformPrice M N X (eta^2/M) rho Q) (smallPrice M N X (eta^2/M) rho Q) ≤
      clippedDiagonal (11/5) eta r k +
        15.2*inverse M N X (eta^2/M) rho*Q+
        24.6*positive M N X (eta^2/M) rho*Q^(5/4:ℝ) := by
  have cm := dyadic_kernel_mixed_price_exact (X:=X) k eta0 rho0 rp
  apply cm.trans
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  unfold clippedDiagonal
  have log0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have weight : sqrt (8+(k.2:ℝ)*log 2) ≤ sqrt (8+((k.2:ℝ)+1)*log 2) :=
    sqrt_le_sqrt (by linarith only [log0])
  have c0 : 0 ≤ clip (3/2) (11/5) r k := by
    unfold clip
    exact le_min zero_le_one
      (rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) (dyad_pos _).le) rp.le) _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left weight (by positivity)) (sqrt_nonneg _)) c0

end OppermannP2.HeadTailDiagonal

#print axioms OppermannP2.HeadTailDiagonal.dyadic_kernel_mixed_price_exact
#print axioms OppermannP2.HeadTailDiagonal.dyadic_kernel_mixed_price
