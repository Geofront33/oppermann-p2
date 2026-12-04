module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace LegendreP2.MainTerm
noncomputable section

def series (q : ℚ) (n : ℕ) : ℚ := ∑ j ∈ Finset.range n, q^(2*j+1)/(2*j+1)
def radius (q : ℚ) (n : ℕ) : ℚ := |q|^(2*n+1)/(1-q^2)

/-- An exact rational enclosure of a logarithm. The truncated series and
    geometric error are evaluated over rationals by the kernel. -/
theorem log_bounds (x lo hi : ℚ) (n : ℕ) (hx : 0 < x)
    (low : let q := (x-1)/(x+1); lo < 2*(series q n-radius q n))
    (high : let q := (x-1)/(x+1); 2*(series q n+radius q n) < hi) :
    (lo:ℝ) < Real.log x ∧ Real.log x < (hi:ℝ) := by
  let q := (x-1)/(x+1)
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hq : |(q:ℝ)| < 1 := by
    dsimp [q]; push_cast
    rw [abs_lt]
    constructor
    · apply (lt_div_iff₀ (by linarith)).mpr; linarith
    · apply (div_lt_iff₀ (by linarith)).mpr; linarith
  have rat : (1+(q:ℝ))/(1-q)=x := by
    dsimp [q]; push_cast; field_simp; ring
  have h := Real.sum_range_sub_log_div_le hq n
  rw [rat] at h
  have hs : (series q n:ℝ) = ∑ i ∈ Finset.range n, (q:ℝ)^(2*i+1)/(2*(i:ℝ)+1) := by
    simp [series]
  have hr : (radius q n:ℝ) = |(q:ℝ)|^(2*n+1)/(1-(q:ℝ)^2) := by simp [radius]
  rw [←hs, ←hr] at h
  have left : (lo:ℝ) < 2*((series q n:ℝ)-radius q n) := by exact_mod_cast low
  have right : 2*((series q n:ℝ)+radius q n) < hi := by exact_mod_cast high
  constructor
  · linear_combination left + 2*(abs_le.mp h).1
  · linear_combination right + 2*(abs_le.mp h).2

def J (c b i j : ℝ) := ∫ t in i..j, (1-b*t)/(t*(c-t))

/-- The integral in the continuous linear-sieve main term, with the interval
    separated from both poles. -/
theorem J_eq {b c i j : ℝ} (hi : 0 < i) (hij : i ≤ j) (hj : j < c) :
    J c b i j = (Real.log (j/i)+(c*b-1)*Real.log ((c-j)/(c-i)))/c := by
  let F (t : ℝ) := (Real.log t + (c*b-1)*Real.log (c-t))/c
  have hc : 0 < c := (hi.trans_le hij).trans hj
  have dom {x : ℝ} (h : x ∈ Set.uIcc i j) : 0 < x ∧ x < c := by
    rw [Set.uIcc_of_le hij] at h
    exact ⟨hi.trans_le h.1,h.2.trans_lt hj⟩
  have der (x : ℝ) (hh : x ∈ Set.uIcc i j) : HasDerivAt F ((1-b*x)/(x*(c-x))) x := by
    obtain ⟨h₁,h₂⟩ := dom hh
    have hsub := (hasDerivAt_const x c).sub (hasDerivAt_id x)
    have hlog := hsub.log (sub_ne_zero.mpr h₂.ne')
    convert (((Real.hasDerivAt_log h₁.ne').add (hlog.const_mul (c*b-1))).div_const c) using 1
    all_goals try rfl
    change (1-b*x)/(x*(c-x)) = (x⁻¹+(c*b-1)*((0-1)/(c-x)))/c
    field_simp [h₁.ne',hc.ne',sub_ne_zero.mpr h₂.ne']; ring
  have cont : ContinuousOn (fun x => (1-b*x)/(x*(c-x))) (Set.uIcc i j) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hh; exact mul_ne_zero (dom hh).1.ne' (sub_ne_zero.mpr (dom hh).2.ne')
  rw [J, intervalIntegral.integral_eq_sub_of_hasDerivAt der cont.intervalIntegrable]
  dsimp only [F]
  rw [Real.log_div (hi.trans_le hij).ne' hi.ne', Real.log_div (sub_ne_zero.mpr hj.ne')
    (sub_ne_zero.mpr (hij.trans_lt hj).ne')]
  ring

def T₀ := (9/10:ℝ)*Real.log (17/5) - (11/20:ℝ)*
  (J (11/20) (21/10) (1/8) (87/200) + J (4999/10000) (21/10) (87/200) (10/21))

def correction := (1-(21/10:ℝ)/8)*((22/5:ℝ)/3)*((22/5:ℝ)-4)^3/12

theorem margin : (0.01259775:ℝ) < T₀ ∧ T₀ < 0.01259776 ∧ 0.0068288 < T₀-correction := by
  have he : T₀ = (9/10:ℝ)*Real.log (17/5)-Real.log (87/25)-(31/200)*Real.log (23/85)
      -(5500/4999)*Real.log (2000/1827)-(5500/4999)*(4979/100000)*Real.log (4979/13629) := by
    unfold T₀
    rw [J_eq (by norm_num) (by norm_num) (by norm_num), J_eq (by norm_num) (by norm_num) (by norm_num)]
    norm_num
    ring
  have h0 := log_bounds (17/5) (122377543162/100000000000) (122377543163/100000000000) 40 (by norm_num) (by decide +kernel) (by decide +kernel)
  have h1 := log_bounds (87/25) (124703229378/100000000000) (124703229379/100000000000) 40 (by norm_num) (by decide +kernel) (by decide +kernel)
  have h2 := log_bounds (23/85) (-130715704057/100000000000) (-130715704056/100000000000) 40 (by norm_num) (by decide +kernel) (by decide +kernel)
  have h3 := log_bounds (2000/1827) (9047190316/100000000000) (9047190317/100000000000) 40 (by norm_num) (by decide +kernel) (by decide +kernel)
  have h4 := log_bounds (4979/13629) (-100697080779/100000000000) (-100697080778/100000000000) 40 (by norm_num) (by decide +kernel) (by decide +kernel)
  push_cast at h0 h1 h2 h3 h4
  rw [he]
  unfold correction
  rcases h0 with ⟨_,_⟩; rcases h1 with ⟨_,_⟩; rcases h2 with ⟨_,_⟩
  rcases h3 with ⟨_,_⟩; rcases h4 with ⟨_,_⟩
  constructor
  · linarith
  · constructor <;> linarith

end
end LegendreP2.MainTerm
