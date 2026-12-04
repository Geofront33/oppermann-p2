import OppermannP2.Analytic.HighD9StrideReadout
import NoPsiA8Replay.HighMarked1440

/-! The entire pilot height, with checked physical and analytic replays. -/

namespace OppermannP2.HighD9NoPsi

open HighMarkedHarmonicNoPsi (snapshot_checked exact_total)

theorem verified {n : ℕ} (lo : 2^3592 ≤ (n+1)^2-1) (hi : (n+1)^2-1 < 2^3593) :
    HoldsAt n := by
  exact holdsAt_of_tables lo hi (fun _ => physical_stride lo) snapshot_checked
    rough_stride.ge top_stride.le (by simpa only [harmonicBound] using exact_total.le)

theorem verified_integer {n : ℕ} (lo : Nat.sqrt (2^3592) ≤ n) (hi : n < Nat.sqrt (2^3593)) :
    HoldsAt n :=
  verified ((binary_height_start_iff n 3592).mpr lo)
    (lt_of_not_ge (fun starts => hi.not_ge ((binary_height_start_iff n 3593).mp starts)))

#print axioms verified
#print axioms verified_integer

end OppermannP2.HighD9NoPsi
