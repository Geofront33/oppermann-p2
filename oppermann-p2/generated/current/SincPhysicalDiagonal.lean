import SincDiagonalComparison
import SincFourthSigned
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OppermannP2.SincPhysicalDiagonal

open Finset Real

noncomputable section

def shortCutoff (M : ℕ) (r : ℝ) : ℝ := (30 : ℝ)^(1/3 : ℝ)*r/(4*(M : ℝ))

def aspect (M N : ℕ) (r : ℝ) : ℝ := (M : ℝ)*N/r

def moment (N : ℕ) (Q : ℝ) : ℝ :=
  min (2.8*Q^3) (0.55+0.061*min (log (N : ℝ)) (max 0 (log Q)))

structure Inputs (M N : ℕ) (r : ℝ) : Prop where
  long_pos : 0 < M
  long_even : Even M
  short_size : 16 ≤ N
  short_even : Even N
  radius_pos : 0 < r
  radius_ratio : 1024 ≤ r/(M : ℝ)
  cutoff_large : 512 ≤ shortCutoff M r
  cutoff_cube : (4*(M : ℝ)/r*shortCutoff M r)^3 = 30
  cutoff_scale : (N : ℝ)/shortCutoff M r = 4/(30 : ℝ)^(1/3 : ℝ)*aspect M N r

/-- The length ratio in the long direction gives the cutoff required
by the signed kernel even for small occupied area. -/
theorem of_height {h r : ℝ} {i j : ℕ} (height : 1077 ≤ h) (ipos : 0 < i)
    (long : (i : ℝ) ≤ 0.4444*h) (jlarge : 4 ≤ j)
    (radius : 0.4949*(2 : ℝ)^(h/2) ≤ r) :
    Inputs (2^i) (2^j) r := by
  let M : ℕ := 2^i
  let N : ℕ := 2^j
  have mp : 0 < M := by unfold M; positivity
  have mr : (0 : ℝ) < M := by exact_mod_cast mp
  have nj : 16 ≤ N := by
    have bound := Nat.pow_le_pow_right (by norm_num : 0 < (2 : ℕ)) jlarge
    simpa [N] using bound
  have even_pow (k : ℕ) (kp : 0 < k) : Even (2^k : ℕ) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
    refine ⟨2^a, ?_⟩
    rw [pow_succ]
    omega
  have rp : 0 < r := (by positivity : 0 < 0.4949*(2 : ℝ)^(h/2)).trans_le radius
  have exp_gap : ((i+12 : ℕ) : ℝ) ≤ h/2 := by
    push_cast
    linarith only [height, long]
  have grow : (2 : ℝ)^(i+12 : ℕ) ≤ (2 : ℝ)^(h/2) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) exp_gap
  have grow' : (M : ℝ)*4096 ≤ (2 : ℝ)^(h/2) := by
    rw [pow_add, show (2 : ℝ)^12 = 4096 by norm_num] at grow
    simpa [M] using grow
  have relative : 1024 ≤ r/(M : ℝ) := by
    apply (le_div_iff₀ mr).2
    have scaled := mul_le_mul_of_nonneg_left grow' (by norm_num : 0 ≤ (0.4949 : ℝ))
    linarith only [scaled, radius, mr]
  let c := (30 : ℝ)^(1/3 : ℝ)
  have cp : 0 < c := by unfold c; positivity
  have cube : c^3 = 30 := by
    unfold c
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 30) (1/3 : ℝ) 3]
    norm_num
  refine ⟨mp, even_pow i ipos, nj, even_pow j (by omega), rp, relative, ?_, ?_, ?_⟩
  · have c2 : (2:ℝ) ≤ c := le_of_pow_le_pow_left₀
        (by decide : (3:ℕ) ≠ 0) cp.le (by rw [cube]; norm_num)
    calc
      512 = 2*1024/4 := by norm_num
      _ ≤ c*(r/(M : ℝ))/4 := div_le_div_of_nonneg_right
        (mul_le_mul c2 relative (by norm_num) cp.le) (by norm_num)
      _ = _ := by unfold shortCutoff c; ring
  · rw [show 4*(M : ℝ)/r*shortCutoff M r = c by
      unfold shortCutoff c
      field_simp]
    exact cube
  · unfold shortCutoff aspect
    change (N : ℝ)/(c*r/(4*(M : ℝ))) = 4/c*((M : ℝ)*N/r)
    field_simp

theorem Inputs.aspect_pos {M N : ℕ} {r : ℝ} (g : Inputs M N r) : 0 < aspect M N r := by
  have mp : (0 : ℝ) < M := by exact_mod_cast g.long_pos
  have np : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by have := g.short_size; omega)
  exact div_pos (mul_pos mp np) g.radius_pos

theorem Inputs.odd_cutoff_cube {M N P : ℕ} {r : ℝ} (g : Inputs M N r) (odd_index : M = 2*P) :
    (8*(P : ℝ)/r*shortCutoff M r)^3 ≤ 30 := by
  have eq : 4*(M : ℝ) = 8*(P : ℝ) := by rw [odd_index]; push_cast; ring
  simpa only [eq] using g.cutoff_cube.le

private theorem log_five : (1.6 : ℝ) ≤ log 5 := by
  have pow : (2 : ℝ)^37 ≤ (5 : ℝ)^16 := by norm_num
  have monotone := log_le_log (by positivity) pow
  rw [log_pow, log_pow] at monotone
  norm_num at monotone
  linarith only [monotone, log_two_gt_d9]

private theorem log_thirty_six_elevens : (1.18 : ℝ) ≤ log (36/11) := by
  have pow : (2 : ℝ)^29 ≤ (36/11 : ℝ)^17 := by norm_num
  have monotone := log_le_log (by positivity) pow
  rw [log_pow, log_pow] at monotone
  norm_num at monotone
  linarith only [monotone, log_two_gt_d9]

private theorem log_eight : (2 : ℝ) ≤ log 8 := by
  rw [show (8 : ℝ) = (2 : ℝ)^3 by norm_num, log_pow]
  norm_num
  linarith only [log_two_gt_d9]

/-- All logarithmic branches of the ratio follow from the geometry;
the proof applies to any tighter diagonal moment with the same caps. -/
theorem ratio {M N : ℕ} {r S : ℝ} (g : Inputs M N r)
    (s0 : 0 ≤ S) (cube : S ≤ 2.8*(aspect M N r)^3)
    (logMoment : S ≤ 0.55+0.061*max 0 (log (aspect M N r))) :
    let Q := aspect M N r
    sqrt S / 2 ≤ 0.161*(6.27/(4*sqrt 2))*
      sqrt (3.8+0.481*min (log N) (log (1+5*Q)+0.4))*sqrt (min 1 ((2.2*Q)^3)) := by
  intro Q
  have q0 : 0 < Q := g.aspect_pos
  have N8 : (8 : ℝ) ≤ N := by exact_mod_cast (show 8 ≤ N by have := g.short_size; omega)
  have N1 : (1 : ℝ) ≤ N := by linarith only [N8]
  have Mp : (0 : ℝ) < M := by exact_mod_cast g.long_pos
  have logN : 2 ≤ log (N : ℝ) := log_eight.trans (log_le_log (by norm_num) N8)
  have relative : (9 : ℝ) ≤ r/(M : ℝ) := (by norm_num : (9 : ℝ) ≤ 1024).trans g.radius_ratio
  have logRatio : (2 : ℝ) ≤ log (r/(M : ℝ)) :=
    log_eight.trans (log_le_log (by norm_num) (by linarith only [relative]))
  have posRatio : 0 < r/(M : ℝ) := div_pos g.radius_pos Mp
  have relation : log (N : ℝ) = log Q + log (r/(M : ℝ)) := by
    rw [← log_mul q0.ne' posRatio.ne']
    congr 1
    unfold Q aspect
    field_simp [g.radius_pos.ne', Mp.ne']
  apply SincDiagonalComparison.ratio q0 N1 s0 cube logMoment
  · intro qmid
    have logCut := log_le_log (show (0 : ℝ) < 36/11 by norm_num)
      (show (36/11 : ℝ) ≤ 1+5*Q by linarith only [qmid])
    exact le_min (by linarith only [logN]) (by linarith only [log_thirty_six_elevens, logCut])
  · intro _
    have logCut := log_le_log (show 0 < 5*Q by positivity)
      (show 5*Q ≤ 1+5*Q by linarith)
    rw [log_mul (by norm_num : (5 : ℝ) ≠ 0) q0.ne'] at logCut
    exact le_min (by linarith only [relation, logRatio]) (by linarith only [logCut, log_five])

theorem moment_ratio {M N : ℕ} {r : ℝ} (g : Inputs M N r) :
    let Q := aspect M N r
    sqrt (moment N Q) / 2 ≤ 0.161*(6.27/(4*sqrt 2))*
      sqrt (3.8+0.481*min (log N) (log (1+5*Q)+0.4))*sqrt (min 1 ((2.2*Q)^3)) := by
  intro Q
  have q0 : 0 < Q := g.aspect_pos
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := g.short_size; omega)
  have log_nonneg' : 0 ≤ min (log (N : ℝ)) (max 0 (log Q)) :=
    le_min (log_nonneg N1) (le_max_left _ _)
  refine ratio g (S := moment N Q) ?_ (min_le_left _ _) ?_
  · exact le_min (by positivity) (by linarith only [log_nonneg'])
  · exact (min_le_right _ _).trans (by linarith only [min_le_right (log (N : ℝ)) (max 0 (log Q))])

/-- The same physical input supplies every parameter of the exact
two-sign diagonal sum on the actual odd long mask. -/
theorem signed_columns (J : Finset ℕ) (S : ℕ → Finset ℕ) (F G : ℕ → Finset ℤ)
    {M N P : ℕ} {r : ℝ} (g : Inputs M N r) (odd_index : M = 2*P)
    (long : J ⊆ Ico P (2*P))
    (short : ∀ j ∈ J, ∀ d ∈ S j, N ≤ d ∧ d < 2*N ∧ Odd d)
    (nonzero : ∀ j ∈ J, ∀ k ∈ F j, k ≠ 0) :
    (∑ j ∈ J, SincFourthDiagonal.signedWeightedCollision (S j) (F j) (G j)
      (2*(2*(j : ℝ)+1)/r)) ≤ (M : ℝ)^2/r*moment N (aspect M N r) := by
  have price := SincFourthDiagonal.signed_weighted_odd_columns J S F G g.radius_pos
    (by have := g.short_size; omega) g.short_even g.cutoff_large g.aspect_pos (g.odd_cutoff_cube odd_index)
    g.cutoff_scale long short nonzero
  simpa only [moment, odd_index, Nat.cast_mul, Nat.cast_ofNat] using price

/-- Apply the old-box comparison directly to a physical diagonal sum
after taking out the factor `M²/r`. The input can be any actual diagonal
sum controlled by the signed mask bound. -/
theorem normalized_ratio {M N : ℕ} {r D : ℝ} (g : Inputs M N r)
    (bound : D ≤ (M : ℝ)^2/r*moment N (aspect M N r)) :
    let Q := aspect M N r
    sqrt (r/(M : ℝ)^2*D) / 2 ≤ 0.161*(6.27/(4*sqrt 2))*
      sqrt (3.8+0.481*min (log N) (log (1+5*Q)+0.4))*sqrt (min 1 ((2.2*Q)^3)) := by
  intro Q
  have mp : (0 : ℝ) < M := by exact_mod_cast g.long_pos
  have rp := g.radius_pos
  have scaled := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ r/(M : ℝ)^2)
  have cancel : r/(M : ℝ)^2*((M : ℝ)^2/r*moment N Q) = moment N Q := by
    field_simp [mp.ne', rp.ne']
  change _ ≤ r/(M : ℝ)^2*((M : ℝ)^2/r*moment N Q) at scaled
  rw [cancel] at scaled
  exact (div_le_div_of_nonneg_right (sqrt_le_sqrt scaled) (by norm_num)).trans (moment_ratio g)

end

end OppermannP2.SincPhysicalDiagonal
