module

public import LegendreP2.DyadicFullBudget
public import LegendreP2.DyadicRankDistance
public import LegendreP2.DyadicInverseRank

@[expose] public section

namespace LegendreP2.TruncatedDifference
open Finset TentFourier Real
noncomputable section

theorem full_mode {T P : ℕ} (tp : 0<T) (pp : 0<P)
    (A B : Finset ℕ) (a b : ℕ→ℂ) (asub : A⊆Ico T (2*T)) (bsub : B⊆Ico P (2*P))
    (ab : ∀m∈A,‖a m‖≤1) (bb : ∀u∈B,‖b u‖≤1) {k : ℤ} {x : ℝ} (nz : (k:ℝ)*x≠0) :
    let F:=modeSize T P ((k:ℝ)*x)
    ‖rectPhase A B a b k x‖^2≤(A.card:ℝ)*(B.card*T+4*sqrt F*B.card^2+
      ((512/9:ℝ)*T*sqrt P/sqrt F)*B.card*sqrt B.card) := by
  have high:=DyadicSpacing.full_positive B pp bsub
  have gt : 1≤sqrt (2:ℝ):=by rw [Real.one_le_sqrt];norm_num
  have half : (B.card:ℝ)^2/(2*sqrt 2)≤(B.card:ℝ)^2/2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  exact full_of_pairs tp pp A B a b asub bsub ab bb nz (high.trans half) (DyadicSpacing.full_negative B)

theorem full_mode_normalized {T P : ℕ} (tp : 0<T) (pp : 0<P)
    (A B : Finset ℕ) (a b : ℕ→ℂ) (asub : A⊆Ico T (2*T)) (bsub : B⊆Ico P (2*P))
    (ab : ∀m∈A,‖a m‖≤1) (bb : ∀u∈B,‖b u‖≤1) {k : ℤ} {x ρ σ : ℝ} (nz : (k:ℝ)*x≠0)
    (rho : 0≤ρ) (sigma : 0≤σ) (capA : (A.card:ℝ)≤σ*T) (capB : (B.card:ℝ)≤ρ*P) :
    let F:=modeSize T P ((k:ℝ)*x)
    ‖rectPhase A B a b k x‖≤sqrt (ρ*σ)*((P:ℝ)*T/sqrt P+2*sqrt ρ*P*sqrt T*F^(1/4:ℝ)+
      sqrt (512/9:ℝ)*ρ^(1/4:ℝ)*P*T/F^(1/4:ℝ)) := by
  have t : (0:ℝ)<T:=by exact_mod_cast tp
  have p : (0:ℝ)<P:=by exact_mod_cast pp
  exact full_density p t (div_pos (abs_pos.mpr nz) (mul_pos t p)) rho sigma (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) capA capB (full_mode tp pp A B a b asub bsub ab bb nz)

end
end LegendreP2.TruncatedDifference
