import CheckFixed800Tail
import Payment800Fixed

/-! Check the five distinct projected endpoints of the four fixed-stage
chords. Run in the directory containing the checked 524-to-800 product. -/

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

theorem project0 : projected 0=2257533099114476834767654132 := by decide +kernel
theorem project137 : projected 137=2682542301736166631884941894 := by decide +kernel
theorem project275 : projected 275=3069079914488966601979227997 := by decide +kernel
theorem project413 : projected 413=3421289606025723975248711194 := by decide +kernel
theorem project551 : projected 551=3744736230858935500290995364 := by decide +kernel

theorem checkedFixedPaymentRoom {i : ℕ} (inside : i ≤ 551) :
    paymentDebit (fixedRowBill i) (projected i) i+
      zeroSquareWords (paymentHeight i)+fixedRetainedCount ≤ baseAmount := by
  exact fixedRoom800 (fun j live => curvature.1 j (Nat.zero_le _) live)
    curvature.2.1 curvature.2.2.1 curvature.2.2.2
    project0.le project137.le project275.le project413.le project551.le inside

#print axioms checkedFixedPaymentRoom

end OppermannP2.FiniteFeeChord.Zero800.Fixed
