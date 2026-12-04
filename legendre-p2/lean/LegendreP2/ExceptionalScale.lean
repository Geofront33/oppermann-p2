module

public import LegendreP2.ExceptionalShoulders

@[expose] public section

namespace LegendreP2.ExceptionalMean
open Real Set MeasureTheory
noncomputable section

def delta (U : ℝ) := 1.44/U
def height (U n : ℝ) := delta U*n^2
def amplitude (U n : ℝ) := (0.99999999-0.002314)*height U n
def width (U n : ℝ) := amplitude U n/4.068
def left (U n : ℝ) := n^2-width U n
def right (U n : ℝ) := ((n+1)^2+width U n)/(1+delta U)
def scaleFactor (U : ℝ) := 0.99999999^2*(delta U)^2*U^5/(1+delta U)

/-- The three local estimates in the appendix, on the true ψ increment. -/
structure Local (U n : ℝ) : Prop where
  core : ∀ t∈Ioo (n^2) ((n+1)^2/(1+delta U)), 0.99999999*height U n ≤ defect (delta U) t
  left : ∀ s∈Icc 0 (width U n), amplitude U n-4.068*s ≤ defect (delta U) (n^2-s)
  right : ∀ s∈Icc 0 (width U n), amplitude U n-4.068*s ≤ defect (delta U) (((n+1)^2+s)/(1+delta U))

private theorem basic {U n : ℝ} (hn : 4≤n) (hu : n≤U) :
    0<delta U ∧ delta U≤1 ∧ 0≤height U n ∧ height U n≤1.44*n ∧
    0≤width U n ∧ width U n≤height U n/4 := by
  have up : 0<U := by linarith
  have np : 0≤n := by linarith
  have dp : 0<delta U := by unfold delta; positivity
  have hh : 0≤height U n := by unfold height; positivity
  refine ⟨dp,(div_le_one up).mpr (by linarith),hh,?_,?_,?_⟩
  · dsimp [height,delta]; rw [div_mul_eq_mul_div,div_le_iff₀ up]
    nlinarith only [mul_le_mul_of_nonneg_left hu np]
  all_goals dsimp only [width,amplitude]; norm_num at *; nlinarith only [hh]

theorem placement {U n : ℝ} (hn : 4≤n) (hu : n≤U) :
    1≤left U n ∧ left U n≤n^2 ∧ n^2≤(n+1)^2/(1+delta U) ∧
    (n+1)^2/(1+delta U)≤right U n ∧ right U n≤(U+1)^2 ∧
    (∀ t∈Ioc (left U n) (right U n), n^2<(1+delta U/2)*t ∧ (1+delta U/2)*t≤(n+1)^2) := by
  obtain ⟨dp,d₁,hh,hm,wp,wm⟩ := basic hn hu
  have pp : 0<1+delta U := by linarith
  have mid : 0<1+delta U/2 := by linarith
  have bound : delta U*n^2≤1.44*n := hm
  have kn : n^2≤(n+1)^2 := by nlinarith
  have ht : height U n≤delta U*(n+1)^2 := mul_le_mul_of_nonneg_left kn dp.le
  have half : (1+delta U/2)*width U n≤(3/2)*(height U n/4) := by
    exact mul_le_mul (by linarith) wm wp (by norm_num)
  refine ⟨?_,by dsimp [left]; linarith,?_,?_,?_,?_⟩
  · dsimp only [left]; nlinarith [mul_nonneg (show 0≤n-4 by linarith) (show 0≤n by linarith)]
  · apply (le_div_iff₀ pp).mpr; nlinarith only [bound,hn]
  · exact div_le_div_of_nonneg_right (by linarith) pp.le
  · apply ((div_le_iff₀ pp).mpr (show (n+1)^2+width U n≤(n+1)^2*(1+delta U) by linarith only [ht,wm,hh])).trans
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · intro t ht'
    constructor
    · apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left ht'.1 mid)
      dsimp [left]; change (delta U)*n^2≤_ at ht
      change (1+delta U/2)*width U n≤(3/2)*(delta U*n^2/4) at half
      nlinarith only [half,mul_nonneg dp.le (sq_nonneg n)]
    · apply (mul_le_mul_of_nonneg_left ht'.2 mid.le).trans
      unfold right
      rw [←mul_div_assoc,div_le_iff₀ pp]
      nlinarith only [half,ht,hh]

private theorem weight_identity {U n : ℝ} (up : 0<U) :
    scaleFactor U*weight shoulderFactor n U =
      (0.99999999^2*(height U n)^2*(2*n-height U n)+
        2*(amplitude U n)^3/(3*4.068))/(1+delta U) := by
  unfold scaleFactor weight shoulderFactor amplitude height delta
  field_simp; ring

theorem local_weight {U n : ℝ} (hn : 4≤n) (hu : n≤U) (loc : Local U n) :
    scaleFactor U*weight shoulderFactor n U ≤ ∫ t in left U n..right U n, energy (delta U) t := by
  obtain ⟨dp,d₁,hh,hm,wp,wm⟩ := basic hn hu
  obtain ⟨inside,_,ord,_⟩ := placement hn hu
  have amp : 0≤amplitude U n := by dsimp [amplitude]; linarith only [hh]
  have raw := whole_energy dp.le amp (by norm_num : (0:ℝ)<4.068)
    (zero_le_one.trans inside) ord (mul_nonneg (by norm_num : (0:ℝ)≤0.99999999) hh)
    loc.core loc.left loc.right
  apply le_trans _ raw
  rw [weight_identity (by linarith)]
  have pp : 0<1+delta U := by linarith
  apply (div_le_iff₀ pp).mpr
  have residual := mul_nonneg dp.le (pow_nonneg amp 3)
  have cancel : (n+1)^2/(1+delta U)*(1+delta U)=(n+1)^2 := div_mul_cancel₀ _ pp.ne'
  have cancel' : (1/(1+delta U))*(1+delta U)=1 := div_mul_cancel₀ _ pp.ne'
  have hId : delta U*n^2=height U n := rfl
  field_simp
  nlinarith only [residual,sq_nonneg (height U n),hId]

set_option exponentiation.threshold 2048 in
private theorem scale_bound {U : ℝ} (hU : 2^220≤U)
    (locals : ∀ n∈closedScaleSet U, Local U n)
    (ch : (∫ t in 1..(U+1)^2, energy (delta U) t) ≤
      2.2258*delta U*((U+1)^2)^2*log (2.0001/delta U)^2) :
    (∑ n ∈ closedScaleSet U, weight shoulderFactor n U) ≤
      shoulderConstant*log (2.0001*U/1.44)^2 := by
  classical
  have up : 0<U := (by positivity : (0:ℝ)<2^220).trans_le hU
  have dpos : 0<delta U := by unfold delta; positivity
  have hpos : 0<scaleFactor U := by unfold scaleFactor; positivity
  let S := closedScaleSet U
  have endpoints (n : ℕ) (hn : n∈S) : 4≤(n:ℝ) ∧ (n:ℝ)≤U := by
    have h := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    change ⌈(1/4:ℝ)*U⌉₊ ≤ n ∧ n<⌊U⌋₊+1 at h
    refine ⟨?_,(Nat.cast_le.mpr (show n≤⌊U⌋₊ by omega)).trans (Nat.floor_le up.le)⟩
    have lo := Nat.le_of_ceil_le h.1
    nlinarith only [lo,hU,show (16:ℝ)≤2^220 by norm_num]
  have fit (n : ℕ) (hn : n∈S) := placement (endpoints n hn).1 (endpoints n hn).2
  have main := Finset.sum_le_sum (fun n (hn : n∈S) =>
    local_weight (endpoints n hn).1 (endpoints n hn).2 (locals n hn))
  have m := disjoint_energy S (fun n => left U n) (fun n => right U n) dpos.le (by norm_num : (0:ℝ)≤1)
    (by nlinarith [sq_nonneg U] : 1≤(U+1)^2)
    (fun n hn => ⟨(fit n hn).1,(fit n hn).2.1.trans ((fit n hn).2.2.1.trans (fit n hn).2.2.2.1),(fit n hn).2.2.2.2.1⟩)
    (fun n hn => (fit n hn).2.2.2.2.2)
  have all := (main.trans m).trans ch
  rw [←Finset.mul_sum] at all
  let coeff := 2.2258*(1+1.44/U)*(1+1/U)^4/(1.44*0.99999999^2)
  have logid : 2.0001/delta U=2.0001*U/1.44 := by dsimp [delta]; field_simp
  have id : 2.2258*delta U*((U+1)^2)^2 = scaleFactor U*coeff := by
    unfold coeff scaleFactor delta
    field_simp
  rw [logid,id,mul_assoc] at all
  apply (le_of_mul_le_mul_left all hpos).trans
  have inv := one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^220) hU
  have ba : 1+1.44/U≤1+1.44/2^220 := by
    have le := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1.44) (by positivity : (0:ℝ)<2^220) hU
    linarith only [le]
  have bb : (1+1/U)^4≤(1+1/2^220)^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [inv]) _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold coeff shoulderConstant
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ba (by norm_num)) bb (by positivity) (by positivity)

/-- The mean-square estimate is stated for the actual Chebyshev function.
Its local inputs are three inequalities for the square interval and its
two shoulders. -/
theorem count_from_local_and_mean
    (locals : ∀ U∈Icc (2^220:ℝ) (2^539), ∀ n∈closedScaleSet U, Local U n)
    (ch : ∀ U∈Icc (2^220:ℝ) (2^539),
      (∫ t in 1..(U+1)^2, energy (delta U) t) ≤
        2.2258*delta U*((U+1)^2)^2*log (2.0001/delta U)^2) :
    (exceptions (2^220) (2^537)).card≤126313457 :=
  shoulder_count_closed (fun U hU => scale_bound hU.1 (locals U hU) (ch U hU))

end
end LegendreP2.ExceptionalMean
