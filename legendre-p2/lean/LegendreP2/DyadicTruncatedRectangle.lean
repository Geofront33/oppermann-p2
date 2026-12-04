module

public import LegendreP2.DyadicTruncatedPowers
public import LegendreP2.DyadicTruncatedModes
public import LegendreP2.DyadicPrimeSpacing

@[expose] public section

namespace LegendreP2.TentFourier
open Finset Real TruncatedDifference
noncomputable section

private theorem strength {N T P R F a b : ℝ} (nn : 0≤N) (t0 : 0<T)
    (p0 : 0<P) (r0 : 0<R) (f0 : 0<F) (aa : 0≤a) (bb : 0≤b) :
    N*(1/R+8*a*√F/T*√(R/P)+(128/3:ℝ)*b/√F*√(P/R))≤
      N/R+(N*(3*2.794)*a*√(R/P)/T)*√F+(N*(16*2.794)*b*√(P/R))/√F := by
  have x:=mul_le_mul_of_nonneg_right (show (8:ℝ)≤3*2.794 by norm_num)
    (show 0≤N*a*√F/T*√(R/P) by positivity)
  have y:=mul_le_mul_of_nonneg_right (show (128/3:ℝ)≤16*2.794 by norm_num)
    (show 0≤N*b/√F*√(P/R) by positivity)
  ring_nf at x y ⊢
  linarith only [x,y]

/-- Real square-window bound for the dyadic cell of either orientation.
The short-axis moment hypotheses concern the actual supported gaps. -/
theorem truncated_rectangle {n p t j : ℕ} (big : 200≤n) (jr : j≤p)
    (A B : Finset ℕ) (u v : ℕ→ℝ) (asub : A⊆Ico (2^t) (2*2^t))
    (bsub : B⊆Ico (2^p) (2*2^p)) (ab : ∀m∈A,|u m|≤1) (bb : ∀l∈B,|v l|≤1)
    {a b ρ σ h : ℝ} (aa : 0≤a) (b0 : 0≤b) (rho : 0≤ρ) (sigma : 0≤σ)
    (ac : (A.card:ℝ)≤σ*(2:ℝ)^t) (bc : (B.card:ℝ)≤ρ*(2:ℝ)^p)
    (height : pow2 (h/2)≤windowScale n)
    (moments : ∀l∈B,(∑v∈DyadicSpacing.gaps B l (2^j),DyadicSpacing.positive (2^j) v)≤(2:ℝ)^j*a ∧
      (∑v∈DyadicSpacing.gaps B l (2^j),DyadicSpacing.negative (2^j) v)≤√((2:ℝ)^j)*b) :
    |DyadicBlockMachine.rectangle n A B u v|≤windowScale n*
      √(((1+(2:ℝ)^j/(2:ℝ)^p)*σ*ρ)*truncatedPrice p t j h a b) := by
  let T:=(2:ℝ)^t
  let P:=(2:ℝ)^p
  let R:=(2:ℝ)^j
  let q:=(1+R/P)*σ*ρ
  let N:=q*(P*T)^2
  have tp : 0<T:=by dsimp [T];positivity
  have pp : 0<P:=by dsimp [P];positivity
  have rp : 0<R:=by dsimp [R];positivity
  have q0 : 0≤q:=by dsimp [q];positivity
  have nn : 0≤N:=mul_nonneg q0 (sq_nonneg _)
  have dom : (1+R/P)*A.card*B.card*P*T≤N := by
    calc
      _ ≤ (1+R/P)*(σ*T)*(ρ*P)*P*T := by gcongr
      _ = _ := by dsimp only [N,q];ring
  have axes (e : ℕ) (X : Finset ℕ) (range : X⊆Ico (2^e) (2*2^e)) (x : ℕ) (hx : x∈X) :
      (2:ℝ)^e≤x ∧ (x:ℝ)≤2*(2:ℝ)^e := by
    obtain ⟨lo,hi⟩:=mem_Ico.mp (range hx)
    exact ⟨by exact_mod_cast lo,by exact_mod_cast hi.le⟩
  have g:=from_correlation big A B u v tp pp (axes _ _ asub) (axes _ _ bsub) ab bb
    (A:=N/R) (B:=N*(3*2.794)*a*√(R/P)/T) (C:=N*(16*2.794)*b*√(P/R))
    (by positivity) (by positivity) (by positivity) (fun f g af bg k hk y hy=>by
      have yp : 0<y := by have :=hy.1;have hn : (0:ℝ)<n:=Nat.cast_pos.mpr (by omega);nlinarith only [this,sq_pos_of_pos hn]
      have nz:=mul_ne_zero (Int.cast_ne_zero (α:=ℝ).mpr hk) yp.ne'
      have mode:=mode_of_moments (T:=2^t) (P:=2^p) (R:=2^j) (by positivity) (by positivity)
        (Nat.pow_le_pow_right (by decide) jr) A B f g asub bsub af bg nz (by simpa using moments)
      let F:=|(k:ℝ)| *y/(T*P)
      have fp : 0<F:=div_pos (mul_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hk)) yp) (mul_pos tp pp)
      have fe : modeSize (2^t) (2^p) ((k:ℝ)*y)=F := by simp [modeSize,F,T,P,abs_mul,abs_of_pos yp]
      unfold modeBudget at mode
      rw [fe] at mode
      push_cast at mode
      let cost:=1/R+8*a*√F/T*√(R/P)+(128/3:ℝ)*b/√F*√(P/R)
      have cp : 0≤cost:=by dsimp [cost];positivity
      have hmode : ‖rectPhase A B f g k y‖^2≤((1+R/P)*A.card*B.card*P*T)*cost:=mode
      exact hmode.trans ((mul_le_mul_of_nonneg_right dom cp).trans (strength nn tp pp rp fp aa b0)))
  have endBound:=truncated_budget (p:ℝ) (t:ℝ) (j:ℝ) h q0 aa b0 height
  have den : pow2 ((p:ℝ)+t)=P*T := by simp [pow2,Real.rpow_add (by norm_num : (0:ℝ)<2),P,T]
  dsimp only at endBound
  rw [den] at endBound
  simp only [pow2,Real.rpow_natCast] at endBound
  exact g.trans endBound

theorem truncated_ordinary {n p t j : ℕ} (big : 200≤n) (jr : j≤p)
    (A B : Finset ℕ) (u v : ℕ→ℝ) (asub : A⊆Ico (2^t) (2*2^t))
    (bsub : B⊆Ico (2^p) (2*2^p)) (ab : ∀m∈A,|u m|≤1) (bb : ∀l∈B,|v l|≤1)
    {ρ σ h : ℝ} (rho : 0≤ρ) (sigma : 0≤σ)
    (ac : (A.card:ℝ)≤σ*(2:ℝ)^t) (bc : (B.card:ℝ)≤ρ*(2:ℝ)^p)
    (height : pow2 (h/2)≤windowScale n) :
    |DyadicBlockMachine.rectangle n A B u v|≤windowScale n*
      √(((1+(2:ℝ)^j/(2:ℝ)^p)*σ*ρ)*truncatedPrice p t j h (4/15) (4/3)) :=
  truncated_rectangle big jr A B u v asub bsub ab bb (by norm_num) (by norm_num) rho sigma ac bc height
    (fun l _=>by simpa using DyadicSpacing.ordinary (R:=2^j) (Nat.one_le_pow _ _ (by decide)) B l)

end
end LegendreP2.TentFourier
