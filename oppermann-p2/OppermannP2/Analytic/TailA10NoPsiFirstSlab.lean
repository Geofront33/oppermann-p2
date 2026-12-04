import NoPsiA8Replay.Batch1760_1787
import NoPsiA8Replay.Join1536
import NoPsiA8Replay.Batch1792_1797
import NoPsiA8Replay.Join1792
import OppermannP2.Analytic.TailA10NoPsiFinite

/-! The first checked slab of the integrated A8 recurrence. -/

namespace OppermannP2.TailA8Repriced.NoFinitePsi

open Real
open private TailA10Upstream.encloses TailA10Upstream.cutoff_fits from
  OppermannP2.Analytic.TailA10Upstream

set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

theorem checked_first_slab : Certified 1782 1787 :=
  Block1536.row240 joined1536

theorem holdsAt_first_band {n : ℕ} (lo : 4952*10^537≤n) (hi : n<4990*10^537) :
    HoldsAt n :=
  holdsAt_first_of_certificate checked_first_slab lo hi

theorem checked_second_slab : Certified 1788 1797 :=
  Block1792.row0 joined1792

/-- The first two checked slabs cover both half intervals consecutively. -/
theorem holdsAt_through_10_pow_545 {n : ℕ}
    (lower : 4952*10^537 ≤ n) (upper : n ≤ 10^545) : HoldsAt n := by
  have theta := CompactThetaCount.theta4
  have rh := TailPrimeInputsRH.rh
  refine TailA8Repriced.through_scored_rows_of_main theta
    (fun hL lo hi => earlyMain_from_slab rh theta checked_first_slab hL lo hi)
    (cap:=1797) ?_ lower ?_
  · intro L hL lo hi
    by_cases early : TailEarlyRows.cutoffScore L ≤ 1787
    · exact ⟨1787, TailA10Upstream.cutoff_fits
          (TailA10Upstream.encloses (by linarith only [hL]) lo early),
        actualMain_of_certificate rh theta hL lo early checked_first_slab⟩
    · have later : 1788 ≤ TailEarlyRows.cutoffScore L := by omega
      exact ⟨1797, TailA10Upstream.cutoff_fits
          (TailA10Upstream.encloses (by linarith only [hL]) later hi),
        actualMain_of_certificate rh theta hL later hi checked_second_slab⟩
  · intro r
    have hn : 199 ≤ n := calc
      _ ≤ 4952*(1:ℕ) := by decide
      _ ≤ 4952*10^537 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))
      _ ≤ _ := lower
    have geometry : (TailModel.ends n r).2 ≤ (n+1)^2 := by
      have left : n*(n+1)=n^2+n := by ring
      have right : (n+1)^2=n^2+2*n+1 := by ring
      cases r <;> simp [TailModel.ends,left,right] <;> omega
    have exact_bound : ((10:ℕ)^545+1)^2 ≤ (2:ℕ)^3621 := by decide +kernel
    have natural : (TailModel.ends n r).2 ≤ (2:ℕ)^3621 :=
      geometry.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right upper 1) 2).trans exact_bound)
    have pos : 0 < (TailModel.ends n r).2 :=
      Nat.zero_lt_of_lt (TailModel.half_geometry hn r).1
    have height : log ((TailModel.ends n r).2:ℝ) ≤ log ((2:ℝ)^3621) :=
      log_le_log (Nat.cast_pos.mpr pos) (by exact_mod_cast natural)
    have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
    rw [log_pow] at height
    norm_num only [Nat.cast_ofNat] at height
    unfold TailEarlyRows.cutoffScore
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ lp).mpr
    norm_num only [Nat.cast_ofNat]
    linarith only [height,lp]

/-- The checked tail starts strictly below the target binary height 3592.3. -/
theorem first_anchor_height_lt :
    let n : ℕ := 4952*10^537
    log ((n^2+2*n : ℕ):ℝ)/log 2 < 3592.3 := by
  dsimp only
  let n : ℕ := 4952*10^537
  let X : ℕ := n^2+2*n
  have room : X^10 < (2:ℕ)^35923 := by decide +kernel
  have xp : (0:ℝ)<X := Nat.cast_pos.mpr (by decide : 0<X)
  have directed : log ((X:ℝ)^10) < log ((2:ℝ)^35923) :=
    log_lt_log (pow_pos xp 10) (by exact_mod_cast room)
  rw [log_pow,log_pow] at directed
  change log (X:ℝ)/log 2 < 3592.3
  apply (div_lt_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  norm_num only [Nat.cast_ofNat] at directed
  linarith only [directed]

#print axioms checked_first_slab
#print axioms holdsAt_first_band
#print axioms checked_second_slab
#print axioms holdsAt_through_10_pow_545
#print axioms first_anchor_height_lt

end OppermannP2.TailA8Repriced.NoFinitePsi
