import OppermannP2.Analytic.HeadTail.PrefixFoldPriceAudit
import OppermannP2.Analytic.HeadTail.HeadTailClippedPriceAudit
import OppermannP2.Analytic.HeadTail.HeadTailBoxKernelAudit

/-! Physical rescaling of the clipped Fourier price after a
nonidentity Möbius fold. The density occurs only on P and U. -/
namespace OppermannP2.HeadTailTailFoldKernel

open Real Finset
open ScoreSievePrefixFourierKernelExperiment (uniformPrice smallPrice)
open ScoreSieveFrequencyBoxExperiment (diagonal inverse positive)
open ScoreSievePrefixPointwiseMomentsExperiment (positive_moment inverse_moment)
open PrefixFoldPrice (mono folded_monomial folded_diagonal)
open HeadTailDiagonal (kernel_mixed_price)
open ScoreSieveCoprime (quotientBase quotientBase_pos quotientBase_major)

noncomputable section

def diagTerm (e r M N : ℝ) : ℝ :=
  6.27*sqrt 3*e^(-(3/2):ℝ)*sqrt (2*(4+log N/2))*sqrt (M/r)*
    min 1 ((45*M*N/r)^(3/2:ℝ))

def posTerm (e X r M N rho : ℝ) : ℝ :=
  24.6*sqrt (32*sqrt 2)*3^(3/2:ℝ)*e^(-(3/2):ℝ)*rho*
    mono X r M N (1/4) (5/4) (1/2) 1

def invTerm (e X r M N rho : ℝ) : ℝ :=
  15.2*sqrt (16*sqrt 8)*3^(11/4:ℝ)*e^(-(9/4):ℝ)*rho*
    mono X r M N (-1/4) 1 (5/4) (3/2)

theorem folded_kernel_price {M N M' N' : ℕ} (mp' : 0 < M') (np' : 0 < N') (np : 0 < N)
    {e X r rho : ℝ} (ep : 0 < e) (xp : 0 < X) (rp : 0 < r) (rho0 : 0 ≤ rho)
    (mcap : (M':ℝ) ≤ 3*(M:ℝ)/e) (ncap : (N':ℝ) ≤ 3*(N:ℝ)/e) (ns : N' ≤ N) :
    let X' := X/e^2
    let y' := r/e^2
    let Q' := (M':ℝ)*N'/y'
    e^(-2:ℝ)*min (uniformPrice M' N' X' (1/M') rho Q') (smallPrice M' N' X' (1/M') rho Q') ≤
      diagTerm e r M N + invTerm e X r M N rho + posTerm e X r M N rho := by
  intro X' y' Q'
  have xp' : 0 < X' := by unfold X'; positivity
  have yp' : 0 < y' := by unfold y'; positivity
  have qm : (0:ℝ) < M' := Nat.cast_pos.mpr mp'
  have qn : (0:ℝ) < N' := Nat.cast_pos.mpr np'
  have qp : 0 < Q' := div_pos (mul_pos qm qn) yp'
  have qB : Q' ≤ 9*(M:ℝ)*N/r := by
    have prod := mul_le_mul mcap ncap qn.le (by positivity : 0 ≤ 3*(M:ℝ)/e)
    calc
      _ ≤ ((3*(M:ℝ)/e)*(3*(N:ℝ)/e))/y' := div_le_div_of_nonneg_right prod yp'.le
      _ = _ := by unfold y'; field_simp [ep.ne',rp.ne']; ring
  have clipB : min 1 (((11/5:ℝ)*Q')^(3/2:ℝ)) ≤ min 1 ((45*(M:ℝ)*N/r)^(3/2:ℝ)) := by
    apply min_le_min_left
    apply rpow_le_rpow (by positivity) _ (by norm_num)
    have n0 : 0 ≤ (M:ℝ)*N/r := by positivity
    calc
      _ ≤ (11/5:ℝ)*(9*(M:ℝ)*N/r) := mul_le_mul_of_nonneg_left qB (by norm_num)
      _ = (99/5:ℝ)*((M:ℝ)*N/r) := by ring
      _ ≤ 45*((M:ℝ)*N/r) := mul_le_mul_of_nonneg_right (by norm_num) n0
      _ = _ := by ring
  have cd := folded_diagonal mp' np' np ep rp mcap ns
  have ci := folded_monomial ep xp.le rp.le (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    qm.le qn.le (a:=5/4) (b:=3/2) (c:=-1/4) (d:=1)
    (by norm_num) (by norm_num) mcap ncap
  have cp := folded_monomial ep xp.le rp.le (Nat.cast_nonneg M) (Nat.cast_nonneg N)
    qm.le qn.le (a:=1/2) (b:=1) (c:=1/4) (d:=5/4)
    (by norm_num) (by norm_num) mcap ncap
  have invEq : inverse M' N' X' (1/M') rho*Q' =
      (rho*sqrt (16*sqrt 8))*mono X' y' M' N' (-1/4) 1 (5/4) (3/2) := by
    have q := inverse_moment mp' np' xp' (eta:=1) zero_le_one yp' (rho:=rho)
    simp only [one_pow,one_mul] at q
    change inverse M' N' X' (1/M') rho*Q' = _
    rw [q]
    unfold mono
    rw [show (-1/4:ℝ)=-(1/4) by ring,rpow_neg xp'.le,rpow_neg yp'.le,rpow_one]
    field_simp [yp'.ne',(rpow_pos_of_pos xp' (1/4:ℝ)).ne']
  have posEq : positive M' N' X' (1/M') rho*Q'^(5/4:ℝ) =
      (rho*sqrt (32*sqrt 2))*mono X' y' M' N' (1/4) (5/4) (1/2) 1 := by
    have q := positive_moment mp' np' xp' (eta:=1) zero_le_one yp' (rho:=rho)
    simp only [one_pow,one_mul] at q
    rw [q]
    unfold mono
    rw [rpow_one,rpow_neg yp'.le]
    ring
  have dd : e^(-2:ℝ)*(6.27*diagonal M' N' (1/M')*Q'^(1/2:ℝ)*
      min 1 (((11/5:ℝ)*Q')^(3/2:ℝ))) ≤ diagTerm e r M N := by
    have z : 0 ≤ min 1 (((11/5:ℝ)*Q')^(3/2:ℝ)) := by positivity
    have ze : 0 ≤ sqrt 3*e^(-(3/2):ℝ)*
        (sqrt (2*(4+log (N:ℝ)/2))*sqrt ((M:ℝ)/r)) := by positivity
    have c := mul_le_mul cd clipB z ze
    have v := mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ 6.27 by norm_num)
    convert v using 1 <;> simp only [diagTerm,Q',y'] <;> ring
  have ii : e^(-2:ℝ)*(15.2*inverse M' N' X' (1/M') rho*Q') ≤ invTerm e X r M N rho := by
    rw [mul_assoc (15.2:ℝ),invEq]
    have v := mul_le_mul_of_nonneg_left ci (show 0 ≤ 15.2*(rho*sqrt (16*sqrt 8)) by positivity)
    norm_num only [show (5/4:ℝ)+3/2=11/4 by norm_num,
      show (-2:ℝ)-2*(-1/4)-5/4-3/2+2*1=-(9/4) by norm_num] at v
    convert v using 1 <;> simp only [invTerm,X',y',neg_div] <;> ring
  have pp : e^(-2:ℝ)*(24.6*positive M' N' X' (1/M') rho*Q'^(5/4:ℝ)) ≤ posTerm e X r M N rho := by
    rw [mul_assoc (24.6:ℝ),posEq]
    have v := mul_le_mul_of_nonneg_left cp (show 0 ≤ 24.6*(rho*sqrt (32*sqrt 2)) by positivity)
    norm_num only [show (1/2:ℝ)+1=3/2 by norm_num,
      show (-2:ℝ)-2*(1/4)-1/2-1+2*(5/4)=-(3/2) by norm_num] at v
    convert v using 1 <;> simp only [posTerm,X',y'] <;> ring
  have clip := kernel_mixed_price M' N' X' (1/M') rho Q' rho0 qp
  exact (mul_le_mul_of_nonneg_left clip (rpow_nonneg ep.le _)).trans
    (by rw [mul_add,mul_add]; exact add_le_add (add_le_add dd ii) pp)

theorem quotient_price_bound (n A B e M N : ℕ) {rho : ℝ} (rho0 : 0 ≤ rho)
    (ep : 0 < e) (mp : 0 < M) (np : 0 < N) (er : e ≤ 2*M) (es : e ≤ 2*N)
    (xr : 0 < TentTailCount.reference n)
    (rp : 0 < halfRadius (B-A)) :
    let r : ℝ := halfRadius (B-A)
    let X := TentTailCount.reference n/2
    HeadTailBoxKernel.quotientPrice n A B e M N (1/quotientBase M e) rho ≤
      r/2*(diagTerm e r M N + invTerm e X r M N rho + posTerm e X r M N rho) := by
  intro r X
  have ep' : (0:ℝ) < e := Nat.cast_pos.mpr ep
  have xp : 0 < X := by unfold X; positivity
  have rp' : 0 < r := Nat.cast_pos.mpr rp
  have mm : (quotientBase M e:ℝ) ≤ 3*(M:ℝ)/e := by
    refine (quotientBase_major ep er).trans ?_
    have r : 0 ≤ (M:ℝ)/e := by positivity
    linarith only [r,show (3:ℝ)*M/e=3*((M:ℝ)/e) by ring]
  have nn : (quotientBase N e:ℝ) ≤ 3*(N:ℝ)/e := by
    refine (quotientBase_major ep es).trans ?_
    have r : 0 ≤ (N:ℝ)/e := by positivity
    linarith only [r,show (3:ℝ)*N/e=3*((N:ℝ)/e) by ring]
  have ns : quotientBase N e ≤ N := Nat.ceil_le.mpr
    (div_le_self (Nat.cast_nonneg N) (by exact_mod_cast Nat.succ_le_of_lt ep))
  have b := folded_kernel_price (quotientBase_pos mp ep) (quotientBase_pos np ep) np
    ep' xp rp' rho0 mm nn ns
  dsimp only at b
  have z : r/((2*e^2:ℕ):ℝ) = r/2*(e:ℝ)^(-2:ℝ) := by
    push_cast
    rw [rpow_neg ep'.le,show (e:ℝ)^(2:ℝ)=(e:ℝ)^2 by norm_num]
    ring
  have yy : 2*(r/2*(e:ℝ)^(-2:ℝ))=r/(e:ℝ)^2 := by
    rw [rpow_neg ep'.le,show (e:ℝ)^(2:ℝ)=(e:ℝ)^2 by norm_num]
    ring
  have xx : TentTailCount.reference n/((2*e^2:ℕ):ℝ)=X/(e:ℝ)^2 := by unfold X; push_cast; ring
  unfold HeadTailBoxKernel.quotientPrice
  change (r/((2*e^2:ℕ):ℝ))*_ ≤ _
  simp only [xx]
  rw [z,mul_assoc,yy]
  exact mul_le_mul_of_nonneg_left b (by positivity)

end

end OppermannP2.HeadTailTailFoldKernel

#print axioms OppermannP2.HeadTailTailFoldKernel.quotient_price_bound
