import OppermannP2.HalfTerminalSharedWheel

/-! Transfer a clipped, rational phase envelope to the actual half tents. -/

namespace OppermannP2.HalfTerminalSharedWheel

open Finset LegendreP2 FiniteSieve Greaves.Wheel
open HalfTerminalQuadratic (TerminalCell)
open HalfJoint (hardMass width signed)
open HalfGreaves.Recurrence (actual_mass hardWeight softMass)
open FiniteSieve.SimdWords (digit radix)
open private edge_pow from LegendreP2.FiniteGroups

noncomputable section

/-- The packed wave checker certifies precisely the clipped corner table.
Its state carries the local count and triangle height at all half-period centers. -/
theorem corners_of_wave {W limit origin bits : ℕ} {result : Wave} {low high : ℕ → ℕ}
    (zero : low 0=0) (fits : limit ≤ origin)
    (digits : ∀ i, digit bits i=hit (tile W (classes W)) (-(origin:ℤ)+i))
    (space : (origin+2)*((tile W (classes W)).card+2)<radix)
    (sizes : ∀ j ≤ origin,low j<radix ∧ high j<radix)
    (checked : waveRun bits origin (W+1) low high 0 limit (initial bits origin (W+1))=some result) :
    ∀ v ≤ limit, ∀ i ≤ W,
      (low v:ℤ) ≤ cornersAt (tile W (classes W)) i v ∧
        cornersAt (tile W (classes W)) i v ≤ (high v:ℤ) := by
  have restored := (checked_radii (tile W (classes W)) digits space (by omega) sizes
    (initial_spec (tile W (classes W)) (W+1) origin digits) checked).2
  intro v vr i ir
  rw [←height_corners]
  by_cases first : v=0
  · subst v
    simp [height_zero,zero]
  exact_mod_cast restored v (by omega) (by omega) i (by omega)

/-- A lower bound for an affine numerator over a squared radius only needs
the two radius endpoints. -/
theorem lower_normalized_line {a b t L m v : ℝ} (nonneg : 0 ≤ L) (first : a ≤ t) (last : t ≤ b)
    (atLeft : L*a^2 ≤ m*a+v) (atRight : L*b^2 ≤ m*b+v) :
    L*t^2 ≤ m*t+v := by
  by_cases single : a=b
  · have eq : t=a := by linarith
    simpa [eq] using atLeft
  have wide : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (first.trans last) single)
  have step := add_le_add (mul_le_mul_of_nonneg_left atLeft (sub_nonneg.mpr last))
    (mul_le_mul_of_nonneg_left atRight (sub_nonneg.mpr first))
  apply (le_of_mul_le_mul_left _ wide)
  have gap := mul_nonneg nonneg (mul_nonneg (sub_nonneg.mpr first) (sub_nonneg.mpr last))
  have gain := mul_nonneg wide.le gap
  nlinarith only [step,gain]

/-- An upper bound for an affine numerator over a squared radius has one
quadratic minimum to check, clipped to the radius band. -/
theorem upper_normalized_line {a b t U m v : ℝ} (positive : 0<U) (first : a ≤ t) (last : t ≤ b)
    (atMin : let x := max a (min b (m/(2*U)))
      m*x+v ≤ U*x^2) : m*t+v ≤ U*t^2 := by
  let x := max a (min b (m/(2*U)))
  have ab : a ≤ b := first.trans last
  have key : 0 ≤ (t-x)*(U*(t+x)-m) := by
    by_cases left : m/(2*U) ≤ a
    · have h : x=a := by dsimp [x]; rw [min_eq_right (left.trans ab),max_eq_left left]
      rw [h]
      have d := (div_le_iff₀ (by positivity : 0<2*U)).mp left
      exact mul_nonneg (sub_nonneg.mpr first)
        (by nlinarith only [d,mul_nonneg positive.le (sub_nonneg.mpr first)])
    by_cases right : b ≤ m/(2*U)
    · have h : x=b := by dsimp [x]; rw [min_eq_left right,max_eq_right ab]
      rw [h]
      have d := (le_div_iff₀ (by positivity : 0<2*U)).mp right
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr last)
        (by nlinarith only [d,mul_nonneg positive.le (sub_nonneg.mpr last)])
    have h : x=m/(2*U) := by
      dsimp [x]
      rw [min_eq_right (le_of_lt (lt_of_not_ge right)),max_eq_right (le_of_lt (lt_of_not_ge left))]
    have across : U*x*2=m := by rw [h]; field_simp
    have eq : U*(t+x)-m=U*(t-x) := by linarith
    rw [eq]
    nlinarith only [mul_nonneg positive.le (sq_nonneg (t-x))]
  change m*x+v ≤ U*x^2 at atMin
  nlinarith only [key,atMin]

/-- The seed address can be bounded using the candidate's exact integer
root test, without the coarser uniform dyadic grid. -/
theorem absolute_grid_ratio {s x : ℕ} (positive : 0<x)
    (root : s<28032 ∨ (2:ℕ)^(s-28032) ≤ x^128) :
    (Grid.Q:ℝ)*Cutpoints.edge ((s:ℝ)-33536) ≤ (x:ℝ) := by
  have rewritten :
      (Grid.Q:ℝ)*Cutpoints.edge ((s:ℝ)-33536) = Cutpoints.edge ((s:ℝ)-28032) := by
    unfold Cutpoints.edge
    have q : (Grid.Q:ℝ)=(2:ℝ)^(43:ℝ) := by norm_num [Grid.Q,←Real.rpow_natCast]
    rw [q,←Real.rpow_add (by norm_num : 0<(2:ℝ))]
    congr 1
    ring
  rw [rewritten]
  by_cases below : s<28032
  · have close : Cutpoints.edge ((s:ℝ)-28032) ≤ 1 := by
      unfold Cutpoints.edge
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      have cast : (s:ℝ) ≤ 28032 := by exact_mod_cast below.le
      linarith
    exact close.trans (by exact_mod_cast positive)
  have hs : 28032 ≤ s := by omega
  rw [show (28032:ℝ)=((28032:ℕ):ℝ) by norm_num,←Nat.cast_sub hs]
  apply (pow_le_pow_iff_left₀ (by unfold Cutpoints.edge; positivity) (Nat.cast_nonneg x)
    (by decide : 128 ≠ 0)).mp
  rw [edge_pow]
  exact_mod_cast root.resolve_left below

theorem physical_seed {W : ℕ} (wp : 0<W) (P : Finset ℕ)
    (primes : ∀ p∈P, p.Prime) (product : ∏ p ∈ P, p = W)
    {n A lower : ℕ} (fit : lower ≤ 33536) (length : (2:ℕ)^lower ≤ (width n)^128)
    (ratio : ℕ → ℕ) (ratioChecked : ∀ s ≤ HalfTerminalQuadratic.terminalHigh, 0<ratio s ∧
      (s<28032 ∨ (2:ℕ)^(s-28032) ≤ (ratio s)^128))
    (U N : ℕ → ℤ)
    (enclosure : ∀ {a : ℝ}, 0<a → ∀ c x, x ≤ HalfTerminalQuadratic.terminalHigh →
      (Grid.Q:ℝ) ≤ 2*a*ratio x →
      (Grid.Q:ℝ)*mass W (classes W) a c/a^2 ≤ U x ∧
        -((Grid.Q:ℝ)*mass W (classes W) a c/a^2) ≤ N x) :
    ∀ {d s}, TerminalCell lower P d s →
      hardMass Grid.Q n A d P ≤ U s ∧ -hardMass Grid.Q n A d P ≤ N s := by
  intro d s cell
  have edgePos : 0 < Cutpoints.edge lower := by unfold Cutpoints.edge; positivity
  have edgeLe : Cutpoints.edge lower ≤ (width n:ℝ) := by
    apply (pow_le_pow_iff_left₀ edgePos.le (Nat.cast_nonneg _) (by decide : 128 ≠ 0)).mp
    rw [edge_pow]
    exact_mod_cast length
  have Hpos : 0 < (width n:ℝ) := edgePos.trans_le edgeLe
  have rpos : 0 < (halfRadius n:ℝ) := by
    push_cast [width] at Hpos
    linarith
  have dp : 0 < (d:ℝ) := by exact_mod_cast cell.modulus_pos
  let u := s-(33536-lower)
  have relative : (d:ℝ)/(width n) ≤ Cutpoints.edge ((s:ℝ)-33536) := by
    have first := div_le_div_of_nonneg_left (Nat.cast_nonneg d) edgePos edgeLe
    have next := div_le_div_of_nonneg_right ((scored_iff d u).mp cell.score) edgePos.le
    refine (first.trans next).trans_eq ?_
    unfold Cutpoints.edge
    rw [←Real.rpow_sub (by norm_num : 0<(2:ℝ))]
    congr 1
    unfold u
    push_cast [Nat.cast_sub cell.starts,Nat.cast_sub fit]
    ring
  have ⟨ratioPos,ratioRoot⟩ := ratioChecked s cell.live
  have massRatio : (Grid.Q:ℝ)*((d:ℝ)/width n) ≤ ratio s :=
    (mul_le_mul_of_nonneg_left relative (Nat.cast_nonneg _)).trans
      (absolute_grid_ratio ratioPos ratioRoot)
  have cutoff : (Grid.Q:ℝ) ≤ 2*((halfRadius n:ℝ)/d)*ratio s := by
    have merged : (Grid.Q:ℝ)*d/width n ≤ ratio s := by
      rw [mul_div_assoc]
      exact massRatio
    have scaled := (div_le_iff₀ Hpos).mp merged
    rw [show 2*((halfRadius n:ℝ)/d)*ratio s=2*(halfRadius n:ℝ)*ratio s/d by ring,le_div_iff₀ dp]
    push_cast [width] at scaled
    linarith only [scaled]
  have divides (p : ℕ) (hp : p∈P) : p∣W := by
    rw [←product]
    exact Finset.dvd_prod_of_mem _ hp
  have physical := actual_mass (a:=A) rpos cell.modulus_pos wp P divides primes cell.coprime
  rw [classes_of_prime_product P primes product] at physical
  obtain ⟨up,down⟩ := enclosure (div_pos rpos dp) _ s cell.live cutoff
  have massEq : hardMass Grid.Q n A d P =
      (Grid.Q:ℝ)*softMass (SieveMass.halfInterval n A) (width n) d (hardWeight n A P) := by
    unfold hardMass signed softMass
    simp only [sign,ite_true,one_mul]
    ring
  rw [massEq,physical]
  exact ⟨by simpa only [mul_div_assoc] using up,by simpa only [mul_div_assoc] using down⟩

#print axioms corners_of_wave
#print axioms lower_normalized_line
#print axioms upper_normalized_line
#print axioms physical_seed

end

end OppermannP2.HalfTerminalSharedWheel

