import OppermannP2.Analytic.ButheWideLogWords

/-! A second use of the checked logarithm grid, at a fixed scaled logarithmic argument. -/

namespace OppermannP2.ButheTransfer.ReciprocalBins

open Real
open OppermannP2.ExplicitChebyshevButhe (logDen)

abbrev logFactor : ℕ := 2500000000

def nestedLowerArg (x : ℕ) : ℕ := (wideLogWords x).1/16384

def nestedUpperArg (x : ℕ) : ℕ := (wideLogWords x).2 ⌈/⌉ 16384

def logLogWords (x : ℕ) : ℕ×ℕ :=
  ((wideLogWords (nestedLowerArg x)).1,(wideLogWords (nestedUpperArg x)).2)

/-- The scaling factor adds a fixed constant to all logarithmic
primitives, so no separate real logarithm is needed to cancel it. -/
theorem logLogWords_sound {x : ℕ} (positive : 0 < x) (fit : x.log2 ≤ 36)
    (nestedPositive : 0 < nestedLowerArg x)
    (loFit : (nestedLowerArg x).log2 ≤ 36) (hiFit : (nestedUpperArg x).log2 ≤ 36) :
    ((logLogWords x).1:ℝ)/logDen ≤ log (logFactor*log x) ∧
      log (logFactor*log x) ≤ ((logLogWords x).2:ℝ)/logDen := by
  have words := wideLogWords_sound positive fit
  have qp : (0:ℝ) < logDen := by exact_mod_cast (by decide : 0 < logDen)
  have qeq : (logDen:ℝ) = logFactor*16384 := by exact_mod_cast (by decide : logDen=logFactor*16384)
  have left : (nestedLowerArg x:ℝ) ≤ logFactor*log x := by
    have mul : (nestedLowerArg x:ℝ)*16384 ≤ (wideLogWords x).1 := by
      exact_mod_cast Nat.div_mul_le_self (wideLogWords x).1 16384
    have logBound := (div_le_iff₀ qp).mp words.1
    rw [qeq] at logBound
    linarith only [mul,logBound]
  have right : (logFactor:ℝ)*log x ≤ nestedUpperArg x := by
    have ceil : (wideLogWords x).2 ≤ 16384*nestedUpperArg x :=
      (ceilDiv_le_iff_le_mul (by decide : (0:ℕ)<16384)).mp le_rfl
    have mul : ((wideLogWords x).2:ℝ) ≤ 16384*(nestedUpperArg x:ℝ) := by exact_mod_cast ceil
    have logBound := (le_div_iff₀ qp).mp words.2.1
    rw [qeq] at logBound
    linarith only [mul,logBound]
  have lp : (0:ℝ) < nestedLowerArg x := Nat.cast_pos.mpr nestedPositive
  have normalized : 0 < (logFactor:ℝ)*log x := lp.trans_le left
  have rp : 0 < nestedUpperArg x := Nat.cast_pos.mp (normalized.trans_le right)
  exact ⟨(wideLogWords_sound nestedPositive loFit).1.trans (log_le_log lp left),
    (log_le_log normalized right).trans (wideLogWords_sound rp hiFit).2.1⟩

#print axioms logLogWords_sound

end OppermannP2.ButheTransfer.ReciprocalBins
