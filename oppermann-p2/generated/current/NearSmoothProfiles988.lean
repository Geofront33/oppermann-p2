import NearActualEnergy1000
import SquarefreeHarmonicProfile
import CompactDiagonalProfileWords1077

/-! The width of the quotient interval changes by shell. The same
squarefree reciprocal profile applies to every such width. -/
namespace OppermannP2.NearSmoothProfiles988

open Finset Real
open SmoothProfileRecurrence (profile profile_nonneg profile_antitone recurrence)
open SmoothReciprocalEnergy (PrimeTailBound)
open private power initial_bound from SmoothProfileRecurrence

noncomputable section

def harmonic43 : SmoothProfileRecurrence.Parameters := ⟨43, 1, 1227910299342, 100000000000000⟩
def square43 : SmoothProfileRecurrence.Parameters := ⟨43, 4, 1227910299342, 100000000000000⟩

theorem prime_tail {T : ℝ} (floor : 0.044*(988*0.6931471803 : ℝ) ≤ log T)
    (tp : 1 < T) (P : Finset ℕ) (primes : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) :
    PrimeTailBound P T (SmoothProfileRecurrence.error harmonic43) := by
  have eps : 0.37/log T ≤ SmoothProfileRecurrence.error harmonic43 := by
    apply (div_le_iff₀ (log_pos tp)).mpr
    have nonneg : 0 ≤ SmoothProfileRecurrence.error harmonic43 := by
      norm_num [SmoothProfileRecurrence.error,harmonic43]
    have paid := mul_le_mul_of_nonneg_left floor nonneg
    norm_num [SmoothProfileRecurrence.error,harmonic43] at paid ⊢
    linarith only [paid]
  exact fun u hu => (SmoothPrimeTail.prime_tail_bound tp P primes u hu).trans
    (add_le_add le_rfl eps)

theorem smooth_floor {T : ℝ} (tp : 0 < T)
    (floor : 0.044*(988*0.6931471803 : ℝ) ≤ log T) : (2 : ℝ)^43 ≤ T := by
  apply (log_le_log_iff (by positivity) tp).mp
  rw [log_pow]
  norm_num
  linarith only [floor,log_two_lt_d9]

theorem square_bound {T : ℝ} (tp : 0 < T)
    (floor : 0.044*(988*0.6931471803 : ℝ) ≤ log T)
    (P : Finset ℕ) (primes : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) (j : ℕ) :
    SmoothReciprocalEnergy.BoxBound P T 32 j (profile square43 j) := by
  have ht := smooth_floor tp floor
  have t1 := (by norm_num : (1:ℝ)<2^43).trans_le ht
  intro M A mp mesh support
  exact SmoothProfileRecurrence.square_bound square43 (by decide) (by decide) t1 ht
    (fun q hq => ⟨(primes q hq).1,(primes q hq).2.2⟩) (prime_tail floor t1 P primes) j mp mesh support

/-- Mixing the odd and odd-squarefree seed bounds allows a common
shape proportional to the logarithmic interval width. -/
theorem seed_mix {Δ q : ℝ} (widthFloor : 15.75 ≤ Δ) (q0 : 0 ≤ q) :
    min (Δ/2+q) ((512/1225:ℝ)*Δ+8*q) ≤ 0.433*Δ*(1+q) := by
  let m := min (Δ/2+q) ((512/1225:ℝ)*Δ+8*q)
  have left := min_le_left (Δ/2+q) ((512/1225:ℝ)*Δ+8*q)
  have right := min_le_right (Δ/2+q) ((512/1225:ℝ)*Δ+8*q)
  have mixture : m ≤ (9/50:ℝ)*(Δ/2+q)+(41/50:ℝ)*((512/1225:ℝ)*Δ+8*q) := by
    change m ≤ _ at left right
    linarith only [left,right]
  have Δq := mul_nonneg (sub_nonneg.mpr widthFloor) q0
  exact mixture.trans (by nlinarith only [widthFloor,Δq,q0])

theorem harmonic_bound {T Δ : ℝ} {P A : Finset ℕ} {a b : ℝ} (j : ℕ)
    (tp : 0 < T) (floor : 0.044*(988*0.6931471803 : ℝ) ≤ log T)
    (primes : ∀ q ∈ P, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ T) (widthFloor : 15.75 ≤ Δ)
    (ha : 0 < a) (hab : a ≤ b) (wide : log b-log a ≤ Δ) (lower : (j:ℝ)/32*log T ≤ log a)
    (supported : SmoothHarmonicProfile.Supported P A a b) :
    (∑ m∈A,1/(m:ℝ)) ≤ (0.433*Δ)*profile harmonic43 j := by
  let k := (0.433:ℝ)*Δ
  have Δ0 : 0 ≤ Δ := (by norm_num : (0:ℝ) ≤ 15.75).trans widthFloor
  have k0 : 0 ≤ k := by unfold k; positivity
  have ht := smooth_floor tp floor
  have t1 := (by norm_num : (1:ℝ)<2^43).trans_le ht
  refine SquarefreeHarmonicProfile.interval_bound_profile
    (T₀:=(2:ℝ)^43) (by norm_num) ht t1 (by decide)
    (fun q hq => ⟨(primes q hq).1,(primes q hq).2.2⟩) (prime_tail floor t1 P primes)
    (fun i => k*profile harmonic43 i) (fun i => mul_nonneg k0 (profile_nonneg _ i))
    (fun i j order => mul_le_mul_of_nonneg_left (profile_antitone _ order) k0) ?_ ?_
    j ha hab wide lower supported
  · intro i small
    let q := ((2:ℝ)^43)^(-((i:ℝ)/32))
    unfold SquarefreeHarmonicProfile.firstBound
    change min (Δ/2+q) ((512/1225:ℝ)*Δ+8*q) ≤ _
    have floorNat : ((43*i/32:ℕ):ℝ) ≤ (43:ℝ)*((i:ℝ)/32) := by
      have f : ((43*i/32:ℕ):ℝ)*32 ≤ (43:ℝ)*i := by exact_mod_cast Nat.div_mul_le_self (43*i) 32
      linarith only [f]
    have qfall : q ≤ 1/(power harmonic43 i:ℝ) := by
      unfold q
      rw [rpow_neg (by positivity : (0:ℝ) ≤ 2^43),one_div]
      apply inv_anti₀ (by exact_mod_cast Nat.pow_pos (by decide : 0 < (2:ℕ)))
      rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      simp only [power,harmonic43,Nat.cast_pow,Nat.cast_ofNat]
      rw [← rpow_natCast]
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [floorNat]
    have step := initial_bound harmonic43 small
    rw [show harmonic43.extra=1 by rfl, Nat.cast_one] at step
    exact (seed_mix widthFloor (by unfold q; positivity)).trans
      (mul_le_mul_of_nonneg_left ((add_le_add (le_refl (1:ℝ)) qfall).trans step) k0)
  · intro i big
    have term := mul_le_mul_of_nonneg_left (recurrence harmonic43 (by decide) big) k0
    refine le_trans (le_of_eq ?_) term
    rw [mul_min_of_nonneg _ _ k0,←mul_sum]
    congr 1
    ring

#print axioms harmonic_bound
#print axioms square_bound

end
end OppermannP2.NearSmoothProfiles988
