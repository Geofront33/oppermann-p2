import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyBoxExperiment
import OppermannP2.Analytic.HeadTail.ScoreSieveFrequencyCutoffExperiment
import OppermannP2.Analytic.HeadTail.ScoreSievePrefixFrequencyFeesExperiment

/-! The full one-tensor bound for an odd box, before summing occupied
boxes or applying score masks. The same theorem handles quotients and
a naturally empty low Fourier band. -/

namespace OppermannP2.ScoreSievePrefixFourierKernelExperiment

open Finset Real
open ScoreSieveFrequencyRectangleExperiment ScoreSieveFrequencyCutoffExperiment
open ScoreSieveFrequencyBoxExperiment ScoreSievePrefixFrequencyFeesExperiment

noncomputable section

private theorem rates (s : ℝ) (hs : s∈powers) : 0<s ∧ s<2 := by
  norm_num [powers] at hs
  rcases hs with rfl|rfl|rfl <;> norm_num

private theorem positivity_coeff (M N : ℕ) (X E rho : ℝ) (r0 : 0≤rho) (s : ℝ) :
    0≤coeff M N X E rho s := by
  unfold coeff diagonal inverse positive
  split_ifs <;> positivity

/-- A high-cutoff Fourier expenditure, uniform in the box. The exponent
3/2 improvement of the diagonal at small Q is supplied separately. -/
def uniformPrice (M N : ℕ) (X E rho Q : ℝ) : ℝ :=
  (6.27:ℝ)*diagonal M N E*Q^(1/2:ℝ) +
    15.2*inverse M N X E rho*Q + 24.6*positive M N X E rho*Q^(5/4:ℝ)

def smallPrice (M N : ℕ) (X E rho Q : ℝ) : ℝ :=
  Q^2*(20.1*diagonal M N E+26*inverse M N X E rho+34*positive M N X E rho)

private theorem fee_normalize (M N : ℕ) (X E rho Q : ℝ) (Q0 : 0≤Q) (r0 : 0≤rho) :
    (∑ s∈powers, coeff M N X E rho s*Q^s*fee s) ≤ uniformPrice M N X E rho Q := by
  unfold powers coeff uniformPrice
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  have b1 := mul_le_mul_of_nonneg_left high_half (by unfold diagonal; positivity : 0 ≤ diagonal M N E*Q^(1/2:ℝ))
  have b2 := mul_le_mul_of_nonneg_left high_one (by unfold inverse; positivity : 0 ≤ inverse M N X E rho*Q)
  have b3 := mul_le_mul_of_nonneg_left high_fiveQuarters (by unfold positive; positivity : 0 ≤ positive M N X E rho*Q^(5/4:ℝ))
  norm_num [fee,diagonal] at b1 b2 b3 ⊢
  linarith only [b1,b2,b3]

private theorem low_fee_normalize (M N : ℕ) (X E rho Q : ℝ) (r0 : 0≤rho) :
    (∑ s∈powers, coeff M N X E rho s*Q^2*emptyLowFee s) ≤ smallPrice M N X E rho Q := by
  unfold powers coeff smallPrice
  rw [sum_insert (by norm_num),sum_insert (by norm_num),sum_singleton]
  have b1 := mul_le_mul_of_nonneg_left low_half (by unfold diagonal; positivity : 0 ≤ diagonal M N E*Q^2)
  have b2 := mul_le_mul_of_nonneg_left low_one (by unfold inverse; positivity : 0 ≤ inverse M N X E rho*Q^2)
  have b3 := mul_le_mul_of_nonneg_left low_fiveQuarters (by unfold positive; positivity : 0 ≤ positive M N X E rho*Q^2)
  norm_num [emptyLowFee,diagonal] at b1 b2 b3 ⊢
  linarith only [b1,b2,b3]

private theorem doubleQ (P : Finset ℝ) (A : ℝ→ℝ) (H : ℕ) (r a Q : ℝ) (h : a=2*Q) :
    (32*r/π^2)*∑ s∈P,A s*(a^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) =
    (128*r/π^2)*∑ s∈P,A s*(Q^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) := by
  rw [h,mul_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  ring

/-- For each actual dyadic box, the global tent price is the smaller of
its two available analytic estimates. The complete signed Fourier
series and the oscillatory bound are shared across both cases. -/
theorem prices {width center fold M N : ℕ} {X E rho : ℝ}
    (widthTwo : 2 ≤ width) (fp : 0<fold) (mp : 0<M) (np : 0<N) (xp : 0<X)
    (I J : Finset ℕ) (a b : ℕ→ℂ)
    (long : I⊆Ico M (2*M)) (short : ∀ n∈J,N≤n ∧ n<2*N ∧ Odd n)
    (recip : (∑ m∈I,1/(m:ℝ)^2)≤E) (density : (J.card:ℝ)≤rho*N) (rho0 : 0≤rho)
    (au : ∀ m∈I,‖a m‖≤1) (bu : ∀ n∈J,‖b n‖≤1)
    (fits : ∀ m ∈ I,∀ n ∈ J,0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n)≤center)
    (tl : X/2 ≤ (center:ℝ)/(2*fold)) (tu : ((center:ℝ)+2*halfRadius width)/(2*fold) ≤ X) :
    let r := (halfRadius width:ℝ)/((2*fold:ℕ):ℝ)
    let Q := (M:ℝ)*N/(2*r)
    ‖ScoreSieveOddTent.rectangle width center fold I J a b‖ ≤
      r*min (uniformPrice M N X E rho Q) (smallPrice M N X E rho Q) := by
  intro r Q
  have rp : 0<r := by
    have wd : 0<halfRadius width := by unfold halfRadius; omega
    dsimp [r]
    positivity
  have qp : 0<Q := by dsimp [Q]; positivity
  let A := coeff M N X E rho
  have A0 : ∀ s∈powers,0≤A s := fun s _ => positivity_coeff _ _ _ _ _ rho0 s
  have rr : ∀ s∈powers,0<s ∧ s<2 := rates
  let H := ⌈5*Q⌉₊
  have hp : 0<H := Nat.ceil_pos.mpr (by positivity)
  have raw (K : ℕ) (kp : 0<K) := rectangle_bound_at_cutoff (M:=(M:ℝ)) (N:=(N:ℝ)) widthTwo fp kp powers A A0 rr
    I J a b (fun m hm=>mp.trans_le (mem_Ico.mp (long hm)).1) (fun n hn=>np.trans_le (short n hn).1)
    au bu fits (by exact_mod_cast mp) (by exact_mod_cast np)
    (fun m hm=>by exact_mod_cast (mem_Ico.mp (long hm)).2.le)
    (fun n hn=>by exact_mod_cast (short n hn).2.1.le) tl tu
    (block_test mp np xp I J long recip short density rho0)
  have qEq : (M:ℝ)*N/r=2*Q := by unfold Q; ring
  rw [mul_min_of_nonneg _ _ rp.le]
  apply le_min
  · have estimate := raw H hp
    change _ ≤ 2*r*frequencyPrice powers A (H-1:ℕ)+(32*r/π^2)*
      ∑ s∈powers,A s*(((M:ℝ)*N/r)^2*(H:ℝ)^s/(H:ℝ)^2)/(1-(2:ℝ)^(s-2)) at estimate
    rw [doubleQ _ _ _ _ _ _ qEq] at estimate
    exact estimate.trans ((cutoff_fee qp rp.le powers A A0 rr).trans
      (mul_le_mul_of_nonneg_left (fee_normalize M N X E rho Q qp.le rho0) rp.le))
  · have estimate := raw 1 (by decide)
    simp only [Nat.sub_self,Nat.cast_zero,Nat.cast_one] at estimate
    change _ ≤ 2*r*frequencyPrice powers A 0+(32*r/π^2)*
      ∑ s∈powers,A s*(((M:ℝ)*N/r)^2*(1:ℝ)^s/(1:ℝ)^2)/(1-(2:ℝ)^(s-2)) at estimate
    have norm := doubleQ powers A 1 r _ Q qEq
    simp only [Nat.cast_one] at norm
    rw [norm,empty_low_fee powers A (fun s hs=>(rr s hs).1)] at estimate
    exact estimate.trans (mul_le_mul_of_nonneg_left (low_fee_normalize M N X E rho Q rho0) rp.le)

#print axioms prices

end
end OppermannP2.ScoreSievePrefixFourierKernelExperiment
