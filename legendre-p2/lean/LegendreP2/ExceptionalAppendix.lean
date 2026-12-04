module

public import LegendreP2.ExceptionalLocal
public import LegendreP2.ExceptionalTangent
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace LegendreP2.ExceptionalMean
open Real Set
noncomputable section

/-- Montgomery–Vaughan, Theorem 2, Eq. (1.12), for real M>0 and N>1.
The ordinary prime-counting function includes the right endpoint. -/
def MontgomeryVaughan112 : Prop := ∀ M N : ℝ, 0<M → 1<N →
  (Nat.primeCounting ⌊M+N⌋₊:ℝ)-Nat.primeCounting ⌊M⌋₊ < 2*N/log N

/-- Chirre–Hagen, Theorem 2 and Eq. (1.2), with the ordinary mathlib RH.
The underlying Chebyshev function is ψ, and the measure is Lebesgue measure. -/
def ChirreHagen2 : Prop := RiemannHypothesis → ∀ x δ : ℝ, 10^13≤x → 0<δ → δ≤1/10^13 →
  (∫ t in 1..x, (Chebyshev.psi ((1+δ)*t)-Chebyshev.psi t-δ*t)^2) ≤
    2.2258*δ*(log (2.0001/δ))^2*x^2

theorem interval_count_of_montgomery_vaughan (mv : MontgomeryVaughan112) : BrunTitchmarsh := by
  intro M N hM hN
  have sub := Nat.primesLE_mono (Nat.floor_mono (by linarith : M≤M+N))
  have sum := Finset.card_sdiff_add_card_eq_card sub
  change (intervalPrimes M (M+N)).card+(Nat.primesLE ⌊M⌋₊).card=(Nat.primesLE ⌊M+N⌋₊).card at sum
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at sum
  have eqn : ((intervalPrimes M (M+N)).card:ℝ)+Nat.primeCounting ⌊M⌋₊=Nat.primeCounting ⌊M+N⌋₊ := by
    exact_mod_cast sum
  linarith only [eqn,mv M N hM hN]

set_option exponentiation.threshold 2048 in
/-- The scales of the square-window count lie in the published domain on
both variables, including the lower scale U=2^220. -/
theorem mean_at_scale_of_chirre_hagen (ch : ChirreHagen2) (rh : RiemannHypothesis)
    (U : ℝ) (hU : 2^220≤U) :
    (∫ t in 1..(U+1)^2, energy (delta U) t) ≤
      2.2258*delta U*((U+1)^2)^2*log (2.0001/delta U)^2 := by
  have huge : (2*10^13:ℝ)≤U := (by norm_num : (2*10^13:ℝ)≤2^220).trans hU
  have up : 0<U := by linarith only [huge]
  have xmin : (10:ℝ)^13≤(U+1)^2 := by nlinarith only [huge,sq_nonneg U]
  have dpos : 0<delta U := div_pos (by norm_num) up
  have dmax : delta U≤1/10^13 := (div_le_iff₀ up).mpr (by linarith only [huge])
  have e (t : ℝ) : energy (delta U) t=(Chebyshev.psi ((1+delta U)*t)-Chebyshev.psi t-delta U*t)^2 := by
    unfold energy defect; ring
  simp_rw [e]
  apply (ch rh _ _ xmin dpos dmax).trans_eq
  ring

set_option exponentiation.threshold 2048 in
/-- The appendix count under RH, from the two named external estimates. -/
theorem count_of_chirre_hagen_and_montgomery_vaughan (ch : ChirreHagen2) (mv : MontgomeryVaughan112)
    (rh : RiemannHypothesis) : (exceptions (2^220) (2^537)).card≤126313457 :=
  count_from_exterior_and_mean
    (fun _ hU _ hn => exterior_of_bruntitchmarsh (interval_count_of_montgomery_vaughan mv)
      (fun _ _ _ => exterior_tangent) hU.1 hn)
    (fun U hU => mean_at_scale_of_chirre_hagen ch rh U hU.1)

end
end LegendreP2.ExceptionalMean
