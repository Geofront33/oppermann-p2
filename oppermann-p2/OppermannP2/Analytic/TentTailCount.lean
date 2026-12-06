import OppermannP2.Analytic.TailModel
import OppermannP2.Analytic.ExplicitPrimeEstimates

/-! Convert a signed triangular-sieve mass into a count in any integer
window between consecutive squares. The analytic mass estimate is supplied
separately, with the same width, cutoff, and Richert weight. -/

namespace OppermannP2.TentTailCount

open Real Finset LegendreP2
open scoped Classical

noncomputable section

abbrev reference (n : ℕ) : ℝ := ((n^2 + 2*n : ℕ) : ℝ)
abbrev logReference (n : ℕ) : ℝ := log (reference n)
abbrev cutoff (n : ℕ) : ℝ := exp ((31/250 : ℝ) * logReference n)

def comparisonCost (L : ℝ) : ℝ :=
  let rank := 3/2 + log (4*L)/2
  24*55*(0.064*L)^2*rank^3 + 2*(44+2.4*L)*rank

def lengthThreshold (n : ℕ) : ℝ :=
  400 * logReference n * comparisonCost (logReference n) * reference n^(14/29 : ℝ)

def signedMass (n A B : ℕ) : ℝ :=
  ∑ m ∈ SievePointwise.halfSupport (B-A) A (cutoff n),
    halfTent (B-A) A m * TailModel.hardWeight (reference n) m

private theorem members {n A B m : ℕ}
    (hm : m ∈ SievePointwise.halfSupport (B-A) A (cutoff n)) (hab : A ≤ B) :
    m ∈ Ioc A B := by
  obtain ⟨⟨left,right⟩,_⟩ := SievePointwise.mem_halfSupport.mp hm
  exact mem_Ioc.mpr ⟨left, by unfold halfRadius at right; omega⟩

private theorem signedMass_le_counts {n A B : ℕ} (hn : 2 ≤ n)
    (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2 + 2*n) {window : Finset ℕ}
    (cover : SievePointwise.halfSupport (B-A) A (cutoff n) ⊆ window) :
    signedMass n A B ≤ (112/125 : ℝ) *
      (((window.filter IsP2).card : ℝ) +
        (((SievePointwise.halfSupport (B-A) A (cutoff n)).filter
          fun m => ¬ Squarefree m).card : ℝ)) := by
  let S := SievePointwise.halfSupport (B-A) A (cutoff n)
  let c : ℝ := 112/125
  have cp : 0 ≤ c := by norm_num [c]
  have pointwise (m : ℕ) (hm : m ∈ S) :
      halfTent (B-A) A m * TailModel.hardWeight (reference n) m ≤
        (if IsP2 m then c else 0) + (if ¬ Squarefree m then c else 0) := by
    let w := halfTent (B-A) A m
    have w0 : 0 ≤ w := le_max_left ..
    have w1 : w ≤ 1 := by
      unfold w halfTent
      exact max_le (by norm_num) (sub_le_self _ (by positivity))
    have cap : TailModel.hardWeight (reference n) m ≤ c := by
      change 3-(263/125 : ℝ) - ∑ p ∈ m.primeFactors,
        max 0 (1 - (263/125 : ℝ)*log (p : ℝ)/log (reference n)) ≤ 112/125
      have debit : (0:ℝ) ≤ ∑ p ∈ m.primeFactors,
          max 0 (1 - (263/125 : ℝ)*log (p : ℝ)/log (reference n)) :=
        sum_nonneg fun _ _ => le_max_left _ _
      linarith only [debit]
    have weightedCap : w * TailModel.hardWeight (reference n) m ≤ c :=
      (mul_le_mul_of_nonneg_left cap w0).trans (mul_le_of_le_one_left cp w1)
    by_cases good : IsP2 m
    · exact weightedCap.trans (by simp only [good, ite_true]; split <;> linarith only [cp])
    by_cases square : Squarefree m
    · have inside := mem_Ioc.mp (members hm hab)
      have hmin : 1 < m := (by decide : (1:ℕ) < 2^2).trans
        ((Nat.pow_le_pow_left hn 2).trans_lt (ha.trans_lt inside.1))
      have hmax : (m:ℝ) ≤ reference n := by exact_mod_cast inside.2.trans hb
      have weight : TailModel.hardWeight (reference n) m ≤ 0 :=
        le_of_not_gt fun positive => good (TailModel.isP2_of_hardWeight_pos hmin hmax square positive)
      simpa [good, square, w] using mul_nonpos_of_nonneg_of_nonpos w0 weight
    · simpa [good, square, w] using weightedCap
  have sub : S.filter IsP2 ⊆ window.filter IsP2 := by
    intro m hm
    exact mem_filter.mpr ⟨cover (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
  calc
    signedMass n A B ≤ ∑ m ∈ S, ((if IsP2 m then c else 0) + (if ¬Squarefree m then c else 0)) :=
      sum_le_sum pointwise
    _ = c * (((S.filter IsP2).card : ℝ) + ((S.filter fun m => ¬Squarefree m).card : ℝ)) := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter]
      simp only [sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr (card_le_card sub)) le_rfl) cp

private theorem squareCount {n A B : ℕ} (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (hz : 1 < cutoff n) :
    (((SievePointwise.halfSupport (B-A) A (cutoff n)).filter fun m => ¬Squarefree m).card : ℝ) ≤
      2 * (halfRadius (B-A) : ℝ) / (cutoff n - 1) + 2 * reference n ^ (1/3 : ℝ) := by
  let bad := (SievePointwise.halfSupport (B-A) A (cutoff n)).filter fun m => ¬Squarefree m
  have info (m : ℕ) (hm : m ∈ bad) :
      ((A < m ∧ m < A + 2*halfRadius (B-A)) ∧
        (∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)) ∧ ¬Squarefree m :=
    ⟨SievePointwise.mem_halfSupport.mp (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
  have right : B < (n+1)^2 := by nlinarith only [hb]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    (SieveSquareLoss.rough_nonsquarefree_card (n := n) (a := A) (H := 2*halfRadius (B-A)) hz bad
      (fun m hm => ⟨ha.trans_lt (info m hm).1.1.1,
        (mem_Ioc.mp (members (mem_filter.mp hm).1 hab)).2.trans_lt right⟩)
      (fun m hm => ⟨(info m hm).1.1.1, (info m hm).1.1.2.le⟩)
      (fun m hm => (info m hm).1.2) (fun m hm => (info m hm).2))

/-- The density used in the count is the open Euler product at the actual cutoff. -/
theorem volume_lower_at_1000 {n : ℕ} (theta : DyadicPrimeMass.Theta4) (height : 1000 ≤ logReference n) :
    (14/25 : ℝ) < Volume.sieveVolume (cutoff n) * ((31/250 : ℝ) * logReference n) := by
  have large : (2:ℝ)^22 ≤ cutoff n := by
    rw [← exp_log (by positivity : (0:ℝ)<(2:ℝ)^22), log_pow]
    apply exp_le_exp.mpr
    norm_num
    linarith only [log_two_lt_d9, height]
  have bound := ExplicitPrimeEstimates.density theta large
  rwa [show log (cutoff n) = (31/250 : ℝ) * logReference n from log_exp _] at bound

theorem volume_lower_at {n : ℕ} (theta : DyadicPrimeMass.Theta4) (height : 1430 ≤ logReference n) :
    (14/25 : ℝ) < Volume.sieveVolume (cutoff n) * ((31/250 : ℝ) * logReference n) :=
  volume_lower_at_1000 theta (by linarith only [height])

theorem volume_lower {n : ℕ} (theta : DyadicPrimeMass.Theta4) (height : 2090 ≤ logReference n) :
    (14/25 : ℝ) < Volume.sieveVolume (cutoff n) * ((31/250 : ℝ) * logReference n) :=
  volume_lower_at theta (by linarith only [height])

private theorem scaledExpDecay {L : ℝ} (hl : 1000 ≤ L) :
    L * exp (-L/9) ≤ 720 * 9^6 / (1000 : ℝ)^5 := by
  have lp : 0 < L := by linarith only [hl]
  have growth := pow_div_factorial_le_exp (L/9) (by positivity) 6
  norm_num [Nat.factorial_succ] at growth
  have inverse : exp (-L/9) ≤ ((L/9)^6/720)⁻¹ := by
    rw [show -L/9 = -(L/9) by ring, exp_neg]
    exact inv_anti₀ (by positivity) growth
  calc
    _ ≤ L * ((L/9)^6/720)⁻¹ := mul_le_mul_of_nonneg_left inverse lp.le
    _ = 720 * 9^6 / L^5 := by field_simp [lp.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hl 5)

/-- The square-factor deduction on the actual triangular support. -/
theorem square_count_small_at_1000 {n A B : ℕ} (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (theta : DyadicPrimeMass.Theta4) (height : 1000 ≤ logReference n)
    (radius : reference n^(14/29 : ℝ) ≤ (halfRadius (B-A) : ℝ)) :
    (((SievePointwise.halfSupport (B-A) A (cutoff n)).filter fun m => ¬Squarefree m).card : ℝ) <
      0.000001 * ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) := by
  let L := logReference n
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume (cutoff n)
  let t := exp (L/9)
  have lp : 0 < L := by dsimp [L]; linarith only [height]
  have xp : 0 < reference n := by
    have nonneg : 0 ≤ reference n := Nat.cast_nonneg _
    by_contra! zero
    have hz : reference n = 0 := le_antisymm zero nonneg
    have pos := lp
    rw [show L = log (reference n) from rfl,hz,log_zero] at pos
    exact (lt_irrefl _ pos)
  have rp : 0 < r := lt_of_lt_of_le (rpow_pos_of_pos xp _) radius
  have tp : 0 < t := exp_pos _
  have two : (2:ℝ) ≤ t := (by linarith only [lp,height] : (2:ℝ) ≤ L/9+1).trans (add_one_le_exp _)
  have cutoff_ge : t ≤ cutoff n := exp_le_exp.mpr (by
    change L/9 ≤ (31/250 : ℝ)*L
    linarith only [lp])
  have zp : 1 < cutoff n := by linarith only [two,cutoff_ge]
  have reciprocal : 1 / (cutoff n - 1) ≤ 2 * exp (-L/9) := by
    rw [show -L/9 = -(L/9) by ring, exp_neg]
    change 1 / (cutoff n - 1) ≤ 2 / t
    apply (div_le_div_iff₀ (sub_pos.mpr zp) tp).mpr
    linarith only [two,cutoff_ge]
  have cube : reference n^(1/3 : ℝ) ≤ r * exp (-L/9) := by
    have ratio : reference n^(1/3 : ℝ) ≤ reference n^(14/29 : ℝ) * exp (-L/9) := by
      rw [rpow_def_of_pos xp, rpow_def_of_pos xp, ← exp_add]
      apply exp_le_exp.mpr
      change L*(1/3:ℝ) ≤ L*(14/29:ℝ) + -L/9
      linarith only [lp]
    exact ratio.trans (mul_le_mul_of_nonneg_right radius (exp_pos _).le)
  have damp : 6 * exp (-L/9) < 0.000001 * V := by
    have volume := volume_lower_at_1000 theta height
    have decay := scaledExpDecay height
    apply lt_of_mul_lt_mul_right (a := (31/250 : ℝ) * L) _ (by positivity)
    calc
      _ = (6 * (31/250 : ℝ)) * (L * exp (-L/9)) := by ring
      _ ≤ (6 * (31/250 : ℝ)) * (720*9^6/(1000 : ℝ)^5) :=
        mul_le_mul_of_nonneg_left decay (by norm_num)
      _ < (0.000001 : ℝ) * (14/25) := by norm_num
      _ < _ := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left volume (by norm_num)
  calc
    _ ≤ 2 * r / (cutoff n-1) + 2 * reference n^(1/3 : ℝ) := squareCount ha hab hb zp
    _ ≤ 6 * exp (-L/9) * r := by
      have small := mul_le_mul_of_nonneg_left reciprocal (show 0 ≤ 2*r by positivity)
      rw [mul_one_div] at small
      linarith only [small, cube]
    _ < _ := by
      have bound := mul_lt_mul_of_pos_right damp rp
      linarith only [bound]

theorem square_count_small_at {n A B : ℕ} (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (theta : DyadicPrimeMass.Theta4) (height : 1430 ≤ logReference n)
    (radius : reference n^(14/29 : ℝ) ≤ (halfRadius (B-A) : ℝ)) :
    (((SievePointwise.halfSupport (B-A) A (cutoff n)).filter fun m => ¬Squarefree m).card : ℝ) <
      0.000001 * ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) :=
  square_count_small_at_1000 ha hab hb theta (by linarith only [height]) radius

theorem square_count_small {n A B : ℕ} (ha : n^2 ≤ A) (hab : A ≤ B) (hb : B ≤ n^2+2*n)
    (theta : DyadicPrimeMass.Theta4) (height : 2090 ≤ logReference n)
    (radius : reference n^(14/29 : ℝ) ≤ (halfRadius (B-A) : ℝ)) :
    (((SievePointwise.halfSupport (B-A) A (cutoff n)).filter fun m => ¬Squarefree m).card : ℝ) <
      0.000001 * ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) :=
  square_count_small_at ha hab hb theta (by linarith only [height]) radius

/-- Convert a normalized mass estimate to a count on the open window. -/
theorem count_open_of_mass_at_1000 {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B)
    (hb : B ≤ n^2+2*n) (theta : DyadicPrimeMass.Theta4) (height : 1000 ≤ logReference n)
    (radius : reference n^(14/29 : ℝ) ≤ (halfRadius (B-A) : ℝ)) {margin : ℝ}
    (mass : margin * ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) ≤ signedMass n A B) :
    (margin - (112/125 : ℝ)*0.000001) * ((halfRadius (B-A) : ℝ) *
        Volume.sieveVolume (cutoff n)) <
      (112/125 : ℝ)*(((Ioo A B).filter IsP2).card : ℝ) := by
  have cover : SievePointwise.halfSupport (B-A) A (cutoff n) ⊆ Ioo A B := by
    intro m hm
    obtain ⟨⟨lo,hi⟩,_⟩ := SievePointwise.mem_halfSupport.mp hm
    exact mem_Ioo.mpr ⟨lo, hi.trans_le (by unfold halfRadius; omega)⟩
  have upper := signedMass_le_counts hn ha hab hb cover
  have squares := mul_lt_mul_of_pos_left (square_count_small_at_1000 ha hab hb theta height radius)
    (by norm_num : (0:ℝ) < 112/125)
  linarith only [mass,upper,squares]

theorem count_open_of_mass {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B)
    (hb : B ≤ n^2+2*n) (theta : DyadicPrimeMass.Theta4) (height : 1430 ≤ logReference n)
    (radius : reference n^(14/29 : ℝ) ≤ (halfRadius (B-A) : ℝ)) {margin : ℝ}
    (mass : margin * ((halfRadius (B-A):ℝ) * Volume.sieveVolume (cutoff n)) ≤ signedMass n A B) :
    (margin - (112/125 : ℝ)*0.000001) * ((halfRadius (B-A) : ℝ) *
        Volume.sieveVolume (cutoff n)) <
      (112/125 : ℝ)*(((Ioo A B).filter IsP2).card : ℝ) :=
  count_open_of_mass_at_1000 hn ha hab hb theta (by linarith only [height]) radius mass

#print axioms count_open_of_mass_at_1000

private theorem comparisonCost_large {L : ℝ} (height : 2090 ≤ L) : 10^7 ≤ comparisonCost L := by
  let rank := 3/2 + log (4*L)/2
  have hlog := log_nonneg (show 1 ≤ 4*L by linarith only [height])
  have hrank : (3/2 : ℝ) ≤ rank := by dsimp [rank]; linarith only [hlog]
  have hterm : 0.064*(2090 : ℝ) ≤ 0.064*L := by linarith only [height]
  have power := mul_le_mul (pow_le_pow_left₀ (by norm_num) hterm 2)
    (pow_le_pow_left₀ (by norm_num) hrank 3) (by norm_num) (sq_nonneg _)
  have leading := mul_le_mul_of_nonneg_left power (by norm_num : (0:ℝ) ≤ 24*55)
  have hL : 0 ≤ L := by linarith only [height]
  have r0 : 0 ≤ rank := by linarith only [hrank]
  have tail : 0 ≤ 2*(44+2.4*L)*rank := by positivity
  change 10^7 ≤ 24*55*(0.064*L)^2*rank^3 + 2*(44+2.4*L)*rank
  linarith only [leading,tail]

/-- The trial length gives ample room for the fourth-root term of the
Fourier bound, including the loss from taking the integer radius. -/
theorem radius_of_length {n H : ℕ} (height : 2090 ≤ logReference n)
    (length : lengthThreshold n ≤ (H : ℝ)) :
    (0.49 : ℝ)*H ≤ (halfRadius H : ℝ) ∧
      (10^12 : ℝ)*reference n^(14/29 : ℝ) ≤ (halfRadius H : ℝ) := by
  let Xβ := reference n^(14/29 : ℝ)
  have x1 : 1 ≤ reference n := by
    by_contra! h
    have hn : reference n = 0 := by
      have small : n^2+2*n < 1 := by exact_mod_cast h
      have zero : n^2+2*n = 0 := by omega
      exact_mod_cast zero
    rw [show logReference n = log (reference n) from rfl, hn, log_zero] at height
    norm_num at height
  have betaOne : 1 ≤ Xβ := one_le_rpow x1 (by norm_num)
  have large : (3*10^12 : ℝ)*Xβ ≤ (H : ℝ) := by
    have term := mul_le_mul height (comparisonCost_large height)
      (by norm_num : (0:ℝ) ≤ 10^7) (by linarith only [height])
    have coeff : (3*10^12 : ℝ) ≤ 400*logReference n*comparisonCost (logReference n) := by
      linarith only [term]
    exact (mul_le_mul_of_nonneg_right coeff (zero_le_one.trans betaOne)).trans length
  have h50 : 50 ≤ H := by
    have lower := mul_le_mul_of_nonneg_left betaOne (by norm_num : (0:ℝ) ≤ 3*10^12)
    exact_mod_cast (show (50:ℝ) ≤ (H:ℝ) by linarith only [lower,large])
  have rounded : (0.49 : ℝ)*H ≤ (halfRadius H : ℝ) := by
    have cap : 49*H ≤ 100*halfRadius H := by unfold halfRadius; omega
    have cast : (49:ℝ)*H ≤ 100*(halfRadius H : ℝ) := by exact_mod_cast cap
    linarith only [cast]
  have scaled := mul_le_mul_of_nonneg_left large (by norm_num : (0:ℝ) ≤ 0.49)
  exact ⟨rounded, by linarith only [scaled,rounded,betaOne]⟩

/-- A general subwindow bound that keeps the error term visible. The
weighted count, square loss and Richert coefficient come from the actual
triangular support between the two squares. -/
theorem count_of_mass {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A ≤ B)
    (hb : B ≤ n^2+2*n) (theta : DyadicPrimeMass.Theta4) (height : 2090 ≤ logReference n)
    (radius : reference n^(14/29 : ℝ) ≤ (halfRadius (B-A) : ℝ)) {error : ℝ}
    (mass : 0.00844 * ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) - error ≤
      signedMass n A B) :
    (0.00844 - (112/125 : ℝ)*0.000001) *
        ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) - error <
      (112/125 : ℝ) * (((Ioc A B).filter IsP2).card : ℝ) := by
  have upper := signedMass_le_counts hn ha hab hb (fun _ hm => members hm hab)
  have squares := mul_lt_mul_of_pos_left (square_count_small ha hab hb theta height radius)
    (by norm_num : (0:ℝ) < 112/125)
  linarith only [mass,upper,squares]

/-- The conclusion with the length threshold in the article, once the
sieve gives the signed mass with its stated uniform error. -/
theorem count_of_length {n A B : ℕ} (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B)
    (hb : B ≤ n^2+2*n) (theta : DyadicPrimeMass.Theta4) (height : 2090 ≤ logReference n)
    (length : lengthThreshold n ≤ ((B-A : ℕ) : ℝ))
    (mass : 0.00844 * ((halfRadius (B-A) : ℝ) * Volume.sieveVolume (cutoff n)) -
        6*comparisonCost (logReference n)*reference n^(14/29 : ℝ) ≤ signedMass n A B) :
    ((B-A : ℕ) : ℝ) / (250*logReference n) < (((Ioc A B).filter IsP2).card : ℝ) := by
  let L := logReference n
  let H : ℝ := (B-A : ℕ)
  let r : ℝ := halfRadius (B-A)
  let V := Volume.sieveVolume (cutoff n)
  have lp : 0 < L := by dsimp [L]; linarith only [height]
  have hp : 0 < H := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
  obtain ⟨fraction,wide⟩ := radius_of_length height length
  have beta0 : 0 ≤ reference n^(14/29 : ℝ) := rpow_nonneg (Nat.cast_nonneg _) _
  have radius : reference n^(14/29 : ℝ) ≤ r := by linarith only [wide,beta0]
  have lower := count_of_mass hn ha hab.le hb theta height radius mass
  have density : (14/25 : ℝ) / ((31/250 : ℝ)*L) ≤ V :=
    (div_le_iff₀ (by positivity)).mpr (volume_lower theta height).le
  have scale : ((0.49 : ℝ)*(14/25)/(31/250)) * (H/L) ≤ r*V := by
    have price := mul_le_mul fraction density (by positivity) (by linarith only [fraction,hp])
    convert price using 1
    ring
  have loss : 6*comparisonCost L*reference n^(14/29 : ℝ) ≤ (6/400)*(H/L) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ lp).mpr
    have mul := mul_le_mul_of_nonneg_left length (by norm_num : (0:ℝ) ≤ 6/400)
    change 6*comparisonCost L*reference n^(14/29 : ℝ)*L ≤ (6/400)*H
    unfold lengthThreshold at mul
    linarith only [mul]
  have margin := mul_le_mul_of_nonneg_left scale (by norm_num : (0:ℝ) ≤ 0.00844-(112/125)*0.000001)
  have pos : 0 < H/L := div_pos hp lp
  apply lt_of_mul_lt_mul_left (a := (112/125 : ℝ)) _ (by norm_num)
  change (112/125 : ℝ)*(H/(250*L)) < _
  rw [show H/(250*L) = (H/L)/250 by ring]
  linarith only [lower,loss,margin,pos]

#print axioms square_count_small
#print axioms radius_of_length
#print axioms count_of_length

end

end OppermannP2.TentTailCount
