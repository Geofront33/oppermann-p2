import OppermannP2.Analytic.SchoenfeldGreavesMixedGroups
import OppermannP2.Analytic.ButheReciprocalLedger

/-! A short slice of the reciprocal ledger suffices for the last mixed
Greaves block, independently of Chebyshev estimates on that slice. -/

namespace OppermannP2.SchoenfeldUpstream

open Real LegendreP2 Cutpoints DusartReduction
open ButheTransfer.ReciprocalBins (Carry)
open ExplicitChebyshevButhe (logDen)
open private HalfGreaves.loglog_edge from OppermannP2.HalfGreavesMarks

theorem mixed_last_error_of_carry {base : ℕ} {budget rangeWord : ℤ} {ledger : Carry}
    (large : 2 ≤ base) (begin : base ≤ 2^25) (complete : 2^26 ≤ ledger.point)
    (checked : ledger.Correct base budget) (room : ledger.lateUpper-ledger.lateLower ≤ rangeWord)
    (sharp : (rangeWord:ℝ)/logDen ≤ 1/20000) : MixedReciprocalError 3200 3264 := by
  let a := edge (3200:ℕ)
  let b := edge (3264:ℕ)
  have first : a=(2:ℝ)^25 := by
    norm_num [a,edge,show (3200:ℝ)/128=(25:ℕ) by norm_num,rpow_natCast]
  have order : a ≤ b := by
    dsimp [a,b,edge]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have last : b ≤ (2:ℝ)^26 := by
    dsimp [b,edge]
    rw [←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have left : (base:ℝ) ≤ a := by rw [first]; exact_mod_cast begin
  have right : b ≤ (ledger.point:ℝ) := last.trans (by exact_mod_cast complete)
  have late : (ButheTransfer.ReciprocalBins.lateCut:ℝ) ≤ a := by rw [first]; norm_num
  have raw := (Carry.absolute_late large checked room left (left.trans order) late
    (late.trans order) (order.trans right) right).trans sharp
  have positive : 0 < log a := by rw [first]; exact log_pos (by norm_num)
  have upper : log a ≤ 18 := by
    rw [first, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_lt_d9]
  have allowed : (1/20000:ℝ) ≤ (2/5)/(log a)^3 := by
    apply (le_div_iff₀ (pow_pos positive 3)).mpr
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ positive.le upper 3) (by norm_num)).trans (by norm_num)
  have estimate := raw.trans allowed
  change |_ - _| ≤ _ at estimate
  dsimp only [D,a,b] at estimate
  rw [HalfGreaves.loglog_edge (by norm_num : (0:ℝ) < ((3264:ℕ):ℝ)),
    HalfGreaves.loglog_edge (by norm_num : (0:ℝ) < ((3200:ℕ):ℝ))] at estimate
  unfold MixedReciprocalError
  convert estimate using 2 <;> ring

#print axioms mixed_last_error_of_carry

end OppermannP2.SchoenfeldUpstream
