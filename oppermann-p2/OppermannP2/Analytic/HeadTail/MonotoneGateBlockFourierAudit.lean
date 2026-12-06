import OppermannP2.Analytic.HeadTail.ScoreSieveBlockFourierExperiment
import Batteries.Tactic.OpenPrivate

/-! One triangular Fourier block is separated before applying Cauchy.
Low frequencies share an integral; high frequencies share three endpoints. -/

namespace OppermannP2.MonotoneGateBlockFourierAudit

open Finset LegendreP2.Bilinear Real ScoreSieveBlockFourierExperiment
open scoped BigOperators ComplexConjugate
open private avg avg_sum avg_norm avg_mul from OppermannP2.Analytic.HalfTentRectangle

noncomputable section

/-- The gate depends on the long coordinate and the short-coordinate cutoff,
independently of the Fourier mode and the physical integration variable. -/
def gatedCoeff (stop : ℕ → ℕ) (b : ℕ → ℂ) (m n : ℕ) : ℂ :=
  if m < stop n then b n else 0

def scaledMode (scale radius : ℕ) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (stop : ℕ → ℕ) (center : ℝ) (k : ℤ) : ℂ :=
  ∑ m ∈ I, ∑ n ∈ J,
    a m * gatedCoeff stop b m n * halfTentHighMode radius (scale*(m*n)) center k

/-- Exact odd-tent discrepancy sum with one long-axis cutoff per short divisor. -/
def rectangle (width center fold : ℕ) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (stop : ℕ → ℕ) : ℂ :=
  ∑ m ∈ I, ∑ n ∈ J,
    a m * gatedCoeff stop b m n * (ScoreSieveOddTent.discrepancy width center (fold*(m*n)):ℂ)

theorem rectangle_series {width A fold : ℕ} (widthTwo : 2 ≤ width)
    (I J : Finset ℕ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (fits : ∀ m ∈ I, ∀ n ∈ J, 0 < fold*(m*n) ∧ Odd (fold*(m*n)) ∧ fold*(m*n) ≤ A) :
    HasSum (fun k : ℤ => conj (phase ((k:ℝ)/2)) *
      scaledMode (2*fold) (halfRadius width) I J a b stop ((A:ℝ) + halfRadius width) k)
      (rectangle width A fold I J a b stop) := by
  have series : HasSum (fun k : ℤ => ∑ m ∈ I, ∑ n ∈ J,
      conj (phase ((k:ℝ)/2)) *
        (a m * gatedCoeff stop b m n * halfTentHighMode (halfRadius width) ((2*fold)*(m*n))
          ((A:ℝ) + halfRadius width) k)) (rectangle width A fold I J a b stop) := by
    unfold rectangle
    apply hasSum_sum
    intro m hm
    apply hasSum_sum
    intro n hn
    obtain ⟨pos, odd, inrange⟩ := fits m hm n hn
    simpa only [mul_left_comm, mul_comm, mul_assoc] using
      (ScoreSieveOddTent.discrepancy_series widthTwo odd pos inrange).mul_left
        (a m * gatedCoeff stop b m n)
  simpa only [scaledMode, mul_sum] using series

def blockPhase (I J : Finset ℕ) (K : Finset ℤ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) (w : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ I, ∑ n ∈ J, ∑ k ∈ K, a m/(m:ℂ)*(gatedCoeff stop b m n/(n:ℂ))*w k*phase ((k:ℝ)*(x/((m*n:ℕ):ℝ)))

def blockMode (scale radius : ℕ) (I J : Finset ℕ) (K : Finset ℤ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (w : ℤ → ℂ) (c : ℝ) : ℂ :=
  ∑ k ∈ K, w k * scaledMode scale radius I J a b stop c k

private theorem mode_reindex (scale radius : ℕ) (I J : Finset ℕ) (K : Finset ℤ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (w : ℤ → ℂ) (c : ℝ) :
    blockMode scale radius I J K a b stop w c = ∑ m ∈ I, ∑ n ∈ J, ∑ k ∈ K,
      a m*gatedCoeff stop b m n*w k*halfTentHighMode radius (scale*(m*n)) c k := by
  unfold blockMode scaledMode
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  exact sum_congr rfl fun _ _ => by ring

private theorem phase_cont (q x : ℝ) : Continuous (fun u : ℝ => phase (q*u+x)) := by
  unfold phase
  fun_prop

/-- A low block uses the same two integration variables for every
frequency, instead of paying the norm at each frequency separately. -/
theorem low_block_identity {scale radius : ℕ} (sp : 0 < scale) (rp : 0 < radius)
    (I J : Finset ℕ) (K : Finset ℤ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) (w : ℤ → ℂ)
    (ip : ∀ m ∈ I, 0 < m) (jp : ∀ n ∈ J, 0 < n) (kp : ∀ k ∈ K, k ≠ 0) (c : ℝ) :
    blockMode scale radius I J K a b stop w c = (radius:ℂ)/scale *
      avg (fun u v => blockPhase I J K a b stop w ((c+radius*(u-v))/scale)) := by
  let f (m n : ℕ) (k : ℤ) (u v : ℝ) :=
    a m/(m:ℂ)*(gatedCoeff stop b m n/(n:ℂ))*w k*phase ((k:ℝ)*(((c+radius*(u-v))/scale)/((m*n:ℕ):ℝ)))
  have cont (m n : ℕ) (k : ℤ) : Continuous (f m n k).uncurry := by
    unfold f Function.uncurry phase
    fun_prop
  have swap : avg (fun u v=>blockPhase I J K a b stop w ((c+radius*(u-v))/scale)) =
      ∑ m∈I,∑ n∈J,∑ k∈K, avg (f m n k) := by
    unfold blockPhase
    change avg (fun u v=>∑ m∈I,∑ n∈J,∑ k∈K,f m n k u v) = _
    rw [avg_sum I (fun m u v=>∑ n∈J,∑ k∈K,f m n k u v) (fun m _=>
        continuous_finsetSum J (fun n _=>continuous_finsetSum K (fun k _=>cont m n k)))]
    apply sum_congr rfl
    intro m _
    rw [avg_sum J (fun n u v=>∑ k∈K,f m n k u v) (fun n _=>
        continuous_finsetSum K (fun k _=>cont m n k))]
    apply sum_congr rfl
    intro n _
    exact avg_sum K (f m n) (fun k _=>cont m n k)
  rw [mode_reindex,swap]
  simp only [mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro k hk
  rw [←halfTent_low_eq_high rp (Nat.mul_pos sp (Nat.mul_pos (ip m hm) (jp n hn))) c (kp k hk)]
  unfold f halfTentLowMode
  rw [avg_mul]
  have ident (u v : ℝ) : (k:ℝ)*(((c+radius*(u-v))/scale)/((m*n:ℕ):ℝ)) =
      (k:ℝ)*((c+radius*(u-v))/((scale*(m*n):ℕ):ℝ)) := by push_cast; ring
  simp only [avg,Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr sp.ne',Nat.cast_ne_zero.mpr (ip m hm).ne',
    Nat.cast_ne_zero.mpr (jp n hn).ne']

/-- In the low block the estimate is for the complete weighted
oscillatory sum, at every integration point in the physical window. -/
theorem low_block_bound {scale radius : ℕ} (sp : 0 < scale) (rp : 0 < radius)
    (I J : Finset ℕ) (K : Finset ℤ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) (w : ℤ → ℂ)
    (ip : ∀ m ∈ I, 0 < m) (jp : ∀ n ∈ J, 0 < n) (kp : ∀ k ∈ K, k ≠ 0) (c : ℝ)
    {B : ℝ} (test : ∀ t ∈ Set.Icc (c-radius) (c+radius),
      ‖blockPhase I J K a b stop w (t/scale)‖ ≤ B) :
    ‖blockMode scale radius I J K a b stop w c‖ ≤ (radius:ℝ)/scale*B := by
  rw [low_block_identity sp rp I J K a b stop w ip jp kp,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply avg_norm
  intro u hu v hv
  apply test
  constructor
  · nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) radius) hu.1,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) radius) (sub_nonneg.mpr hv.2)]
  · nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) radius) hv.1,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) radius) (sub_nonneg.mpr hu.2)]

/-- Exact three-endpoint identity for a complete high block; the factor
`scale` covers lattice spacing two and any common divisor fold. -/
theorem high_block_identity {scale radius : ℕ} (rp : 0 < radius)
    (I J : Finset ℕ) (K : Finset ℤ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) (w : ℤ → ℂ)
    (ip : ∀ m ∈ I, 0 < m) (jp : ∀ n ∈ J, 0 < n) (kp : ∀ k ∈ K, k ≠ 0)
    {M N R : ℝ} (mp : M ≠ 0) (np : N ≠ 0) (gp : R ≠ 0) (c : ℝ) :
    let F := blockPhase I J K (axisSquare M a) (axisSquare N b) stop (frequencySquare R w)
    blockMode scale radius I J K a b stop w c =
      (4*(scale:ℂ)*(M:ℂ)^2*(N:ℂ)^2/((Real.pi:ℂ)^2*(radius:ℂ)*(R:ℂ)^2)) *
        (2*F (c/scale)-F ((c+radius)/scale)-F ((c-radius)/scale)) := by
  intro F
  rw [mode_reindex]
  unfold F blockPhase
  simp only [mul_sub,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro k hk
  have ident (x : ℝ) : (k:ℝ)*((x/scale)/((m*n:ℕ):ℝ)) =
      (k:ℝ)*(x/((scale*(m*n):ℕ):ℝ)) := by push_cast; ring
  by_cases passed : m < stop n
  · simp only [gatedCoeff, if_pos passed, halfTentHighMode, axisSquare, frequencySquare, ident, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr mp,
    Complex.ofReal_ne_zero.mpr np,Complex.ofReal_ne_zero.mpr gp,
    Nat.cast_ne_zero.mpr (ip m hm).ne',Nat.cast_ne_zero.mpr (jp n hn).ne',
    Int.cast_ne_zero.mpr (kp k hk),Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
    ring
  · simp [gatedCoeff, passed]

/-- The high-block transport uses only three simultaneous-frequency
queries and a common dyadic inverse-square factor. -/
theorem high_block_bound {scale radius : ℕ} (rp : 0 < radius)
    (I J : Finset ℕ) (K : Finset ℤ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) (w : ℤ → ℂ)
    (ip : ∀ m ∈ I, 0 < m) (jp : ∀ n ∈ J, 0 < n) (kp : ∀ k ∈ K, k ≠ 0)
    {M N R : ℝ} (mp : 0 < M) (np : 0 < N) (gp : 0 < R) (c : ℝ) {B : ℝ}
    (test : ∀ t ∈ Set.Icc (c-radius) (c+radius),
      ‖blockPhase I J K (axisSquare M a) (axisSquare N b) stop (frequencySquare R w) (t/scale)‖ ≤ B) :
    ‖blockMode scale radius I J K a b stop w c‖ ≤ 16*scale*M^2*N^2/(π^2*radius*R^2)*B := by
  rw [high_block_identity rp I J K a b stop w ip jp kp mp.ne' np.ne' gp.ne',norm_mul]
  let F := blockPhase I J K (axisSquare M a) (axisSquare N b) stop (frequencySquare R w)
  have rr : (0:ℝ) ≤ radius := Nat.cast_nonneg _
  have lo := test (c-radius) ⟨le_rfl,by linarith only [rr]⟩
  have hi := test (c+radius) ⟨by linarith only [rr],le_rfl⟩
  have ce := test c ⟨by linarith only [rr],by linarith only [rr]⟩
  have one := norm_sub_le (2*F (c/scale)) (F ((c+radius)/scale))
  rw [norm_mul,Complex.norm_ofNat] at one
  have two := norm_sub_le (2*F (c/scale)-F ((c+radius)/scale)) (F ((c-radius)/scale))
  have bound : ‖2*F (c/scale)-F ((c+radius)/scale)-F ((c-radius)/scale)‖ ≤ 4*B := by
    change ‖F _‖ ≤ B at lo hi ce
    linarith only [one,two,lo,hi,ce]
  apply (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_eq
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos mp,abs_of_pos np,abs_of_pos gp]
  ring

#print axioms rectangle_series
#print axioms low_block_identity
#print axioms low_block_bound
#print axioms high_block_identity
#print axioms high_block_bound

end
end OppermannP2.MonotoneGateBlockFourierAudit
