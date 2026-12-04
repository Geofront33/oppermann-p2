import OppermannP2.Analytic.MobiusChebyshev
import OppermannP2.Analytic.ButheWideLogWords
import Mathlib.Analysis.Real.Pi.Bounds

/-! Fixed-point Stirling intervals using the checked logarithm grid. -/

namespace OppermannP2.MobiusChebyshev

open Real
open ButheTransfer (wideLogWords wideLogWords_sound)
open ExplicitChebyshevButhe (logDen)

abbrev factorialDen : ℕ := 2*logDen

private theorem log_den_real : (logDen:ℝ) = 40960000000000 := by
  exact_mod_cast (by decide : logDen = 40960000000000)

private def circleLower : ℤ := ((wideLogWords 6283184).1 : ℤ) - (wideLogWords 1000000).2
private def circleUpper : ℤ := ((wideLogWords 6283186).2 : ℤ) - (wideLogWords 1000000).1

private theorem circle_words :
    (circleLower:ℝ) ≤ logDen * log (2*π) ∧ logDen * log (2*π) ≤ (circleUpper:ℝ) := by
  have dp : (0:ℝ) < logDen := by exact_mod_cast (by decide : 0 < logDen)
  have piLo : (6283184:ℝ)/1000000 ≤ 2*π := by linarith only [pi_gt_d6]
  have piHi : 2*π ≤ (6283186:ℝ)/1000000 := by linarith only [pi_lt_d6]
  have lo := log_le_log (by norm_num : (0:ℝ)<6283184/1000000) piLo
  have hi := log_le_log (by positivity : (0:ℝ)<2*π) piHi
  rw [log_div (by norm_num) (by norm_num)] at lo hi
  have l := wideLogWords_sound (b:=6283184) (by decide) (by decide)
  have u := wideLogWords_sound (b:=6283186) (by decide) (by decide)
  have s := wideLogWords_sound (b:=1000000) (by decide) (by decide)
  have dl := (div_le_iff₀ dp).mp l.1
  have du := (le_div_iff₀ dp).mp u.2.1
  have sl := (div_le_iff₀ dp).mp s.1
  have su := (le_div_iff₀ dp).mp s.2.1
  norm_num only [Nat.cast_ofNat] at dl du sl su
  unfold circleLower circleUpper
  push_cast
  have cl := mul_le_mul_of_nonneg_left lo dp.le
  have ch := mul_le_mul_of_nonneg_left hi dp.le
  rw [log_den_real] at cl ch
  exact ⟨by linarith only [dl,su,cl], by linarith only [du,sl,ch]⟩

def logFactorialWords (n : ℕ) : ℤ × ℤ :=
  let words := wideLogWords n
  let center : ℤ := factorialDen*n
  let slope : ℤ := 2*(n:ℤ)+1
  (slope*words.1 - center + circleLower,
   slope*words.2 - center + circleUpper + (logDen ⌈/⌉ (6*n) : ℕ))

theorem logFactorialWords_sound {n : ℕ} (positive : 0 < n) (fit : n.log2 ≤ 36) :
    ((logFactorialWords n).1:ℝ) ≤ factorialDen * log n.factorial ∧
      factorialDen * log n.factorial ≤ ((logFactorialWords n).2:ℝ) := by
  have dp : (0:ℝ) < logDen := by exact_mod_cast (by decide : 0 < logDen)
  have slope : 0 ≤ 2*(n:ℝ)+1 := by positivity
  have logs := wideLogWords_sound positive fit
  have lower := mul_le_mul_of_nonneg_left ((div_le_iff₀ dp).mp logs.1) slope
  have upper := mul_le_mul_of_nonneg_left ((le_div_iff₀ dp).mp logs.2.1) slope
  have stir := stirling_log_interval positive
  have npos : 0 < (n:ℝ) := by exact_mod_cast positive
  have round : (logDen:ℝ)/(6*n) ≤ (logDen ⌈/⌉ (6*n) : ℕ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := le_smul_ceilDiv (b:=logDen) (a:=6*n) (Nat.mul_pos (by decide) positive)
    exact_mod_cast (by simpa only [smul_eq_mul,mul_comm] using h)
  have nonneg : 0 ≤ (factorialDen:ℝ) := by positivity
  have lo := mul_le_mul_of_nonneg_left stir.1 nonneg
  have hi := mul_le_mul_of_nonneg_left stir.2 nonneg
  unfold factorialDen at lo hi
  push_cast at lo hi
  unfold logFactorialWords factorialDen
  push_cast
  have cl := circle_words.1
  have ch := circle_words.2
  rw [log_den_real] at lower upper cl ch round
  have expansion :
      2*(4096*10000000000:ℝ)*(n*log n-n+log n/2+log (2*π)/2+1/(12*n)) =
        (2*n+1)*(log n*40960000000000)-81920000000000*n+
          40960000000000*log (2*π)+40960000000000/(6*n) := by
    field_simp
    <;> ring
  rw [expansion] at hi
  constructor
  · nlinarith only [lo,lower,cl]
  · exact hi.trans (add_le_add (add_le_add (sub_le_sub_right upper _) ch) round)

#print axioms logFactorialWords_sound

end OppermannP2.MobiusChebyshev
