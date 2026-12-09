import Fixed800Entry
import Fixed800Join0864To4200

namespace OppermannP2.FiniteFeeChord.Zero800.Fixed

open HalfTerminalFive (TentCountAt)

theorem count524To800 {n : ℕ}
    (start : (2:ℕ)^524 ≤ n^2+2*n) (finish : n^2+2*n < (2:ℕ)^800) :
    TentCountAt fixedCountDivisor n :=
  count800_of_archive start finish Fixed800State0000.initialized Fixed800Join0864To4200.through4200

#print axioms count524To800

end OppermannP2.FiniteFeeChord.Zero800.Fixed
