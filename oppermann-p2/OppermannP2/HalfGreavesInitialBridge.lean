import OppermannP2.HalfGreavesInitial39Totals
import OppermannP2.HalfGreavesInitial40Totals
import OppermannP2.HalfGreavesInitial41Totals
import OppermannP2.HalfGreavesInitial42Totals
import OppermannP2.HalfGreavesInitial43Totals
import OppermannP2.HalfGreavesInitial44Totals
import OppermannP2.HalfGreavesInitial45Totals
import OppermannP2.HalfGreavesInitial46Totals
import OppermannP2.HalfGreavesInitial47Totals
import OppermannP2.HalfGreavesInitial48Totals
import OppermannP2.HalfGreavesInitial49Totals
import OppermannP2.HalfGreavesInitial50Totals
import OppermannP2.HalfGreavesInitial51Totals
import OppermannP2.HalfGreavesInitial52Totals
import OppermannP2.HalfGreavesInitial53Totals
import OppermannP2.HalfGreavesInitial54Totals

/-! Join the initial finite check with the first 17 archived Greaves rows. -/

namespace OppermannP2.HalfGreaves

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

/-- The sixteen finite rows between the unconditional initial range and row 1. -/
theorem initial_bridge (theta : Theta4) (root : ThetaRoot) {n : ℕ}
    (lower : 2^39-1 ≤ n) (upper : n ≤ 2^55-1) : HoldsAt n := by
  by_cases h40 : n ≤ 2^40-1
  · exact Reduced.Initial39.explicit theta root lower h40
  by_cases h41 : n ≤ 2^41-1
  · exact Reduced.Initial40.explicit theta root (by omega) h41
  by_cases h42 : n ≤ 2^42-1
  · exact Reduced.Initial41.explicit theta root (by omega) h42
  by_cases h43 : n ≤ 2^43-1
  · exact Reduced.Initial42.explicit theta root (by omega) h43
  by_cases h44 : n ≤ 2^44-1
  · exact Reduced.Initial43.explicit theta root (by omega) h44
  by_cases h45 : n ≤ 2^45-1
  · exact Reduced.Initial44.explicit theta root (by omega) h45
  by_cases h46 : n ≤ 2^46-1
  · exact Reduced.Initial45.explicit theta root (by omega) h46
  by_cases h47 : n ≤ 2^47-1
  · exact Reduced.Initial46.explicit theta root (by omega) h47
  by_cases h48 : n ≤ 2^48-1
  · exact Reduced.Initial47.explicit theta root (by omega) h48
  by_cases h49 : n ≤ 2^49-1
  · exact Reduced.Initial48.explicit theta root (by omega) h49
  by_cases h50 : n ≤ 2^50-1
  · exact Reduced.Initial49.explicit theta root (by omega) h50
  by_cases h51 : n ≤ 2^51-1
  · exact Reduced.Initial50.explicit theta root (by omega) h51
  by_cases h52 : n ≤ 2^52-1
  · exact Reduced.Initial51.explicit theta root (by omega) h52
  by_cases h53 : n ≤ 2^53-1
  · exact Reduced.Initial52.explicit theta root (by omega) h53
  by_cases h54 : n ≤ 2^54-1
  · exact Reduced.Initial53.explicit theta root (by omega) h54
  exact Reduced.Initial54.explicit theta root (by omega) upper

#print axioms initial_bridge

end OppermannP2.HalfGreaves
