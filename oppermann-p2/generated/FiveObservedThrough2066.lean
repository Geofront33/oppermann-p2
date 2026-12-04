import FiveObservedChunk98
import FiveObservedChunk146
import FiveObservedChunk194
import FiveObservedChunk242
import FiveObservedChunk290
import FiveObservedChunk338
import FiveObservedChunk386
import FiveObservedChunk434
import FiveObservedChunk482
import FiveObservedChunk530
import FiveObservedChunk578
import FiveObservedChunk626
import FiveObservedChunk674
import FiveObservedChunk722
import FiveObservedChunk770
import FiveObservedChunk818
import FiveObservedChunk866
import FiveObservedChunk914
import FiveObservedChunk962
import FiveObservedChunk1010
import FiveObservedChunk1058
import FiveObservedChunk1106
import FiveObservedChunk1154
import FiveObservedChunk1202
import FiveObservedChunk1250
import FiveObservedChunk1298
import FiveObservedChunk1346
import FiveObservedChunk1394
import FiveObservedChunk1442
import FiveObservedChunk1490
import FiveObservedChunk1538
import FiveObservedChunk1586
import FiveObservedChunk1634
import FiveObservedChunk1682
import FiveObservedChunk1730
import FiveObservedChunk1778
import FiveObservedChunk1826
import FiveObservedChunk1874
import FiveObservedChunk1922
import FiveObservedChunk1970
import FiveObservedChunk2018
import FiveObservedChunk2066

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedThrough2066

noncomputable def limits : ℕ → Limits := (splitLimits 1058 (splitLimits 530 (splitLimits 290 (splitLimits 146 (splitLimits 98 FiveObservedChunk98.limits FiveObservedChunk146.limits) (splitLimits 194 FiveObservedChunk194.limits (splitLimits 242 FiveObservedChunk242.limits FiveObservedChunk290.limits))) (splitLimits 386 (splitLimits 338 FiveObservedChunk338.limits FiveObservedChunk386.limits) (splitLimits 434 FiveObservedChunk434.limits (splitLimits 482 FiveObservedChunk482.limits FiveObservedChunk530.limits)))) (splitLimits 770 (splitLimits 626 (splitLimits 578 FiveObservedChunk578.limits FiveObservedChunk626.limits) (splitLimits 674 FiveObservedChunk674.limits (splitLimits 722 FiveObservedChunk722.limits FiveObservedChunk770.limits))) (splitLimits 914 (splitLimits 818 FiveObservedChunk818.limits (splitLimits 866 FiveObservedChunk866.limits FiveObservedChunk914.limits)) (splitLimits 962 FiveObservedChunk962.limits (splitLimits 1010 FiveObservedChunk1010.limits FiveObservedChunk1058.limits))))) (splitLimits 1538 (splitLimits 1298 (splitLimits 1154 (splitLimits 1106 FiveObservedChunk1106.limits FiveObservedChunk1154.limits) (splitLimits 1202 FiveObservedChunk1202.limits (splitLimits 1250 FiveObservedChunk1250.limits FiveObservedChunk1298.limits))) (splitLimits 1394 (splitLimits 1346 FiveObservedChunk1346.limits FiveObservedChunk1394.limits) (splitLimits 1442 FiveObservedChunk1442.limits (splitLimits 1490 FiveObservedChunk1490.limits FiveObservedChunk1538.limits)))) (splitLimits 1778 (splitLimits 1634 (splitLimits 1586 FiveObservedChunk1586.limits FiveObservedChunk1634.limits) (splitLimits 1682 FiveObservedChunk1682.limits (splitLimits 1730 FiveObservedChunk1730.limits FiveObservedChunk1778.limits))) (splitLimits 1922 (splitLimits 1826 FiveObservedChunk1826.limits (splitLimits 1874 FiveObservedChunk1874.limits FiveObservedChunk1922.limits)) (splitLimits 1970 FiveObservedChunk1970.limits (splitLimits 2018 FiveObservedChunk2018.limits FiveObservedChunk2066.limits))))))

theorem segment : ObservedSegment limits 0 2066 FivePackedReplay.Through8.initial FivePackedReplay.Through2066.ending :=
  (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join FiveObservedChunk98.segment FiveObservedChunk146.segment) (ObservedSegment.join FiveObservedChunk194.segment (ObservedSegment.join FiveObservedChunk242.segment FiveObservedChunk290.segment))) (ObservedSegment.join (ObservedSegment.join FiveObservedChunk338.segment FiveObservedChunk386.segment) (ObservedSegment.join FiveObservedChunk434.segment (ObservedSegment.join FiveObservedChunk482.segment FiveObservedChunk530.segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join FiveObservedChunk578.segment FiveObservedChunk626.segment) (ObservedSegment.join FiveObservedChunk674.segment (ObservedSegment.join FiveObservedChunk722.segment FiveObservedChunk770.segment))) (ObservedSegment.join (ObservedSegment.join FiveObservedChunk818.segment (ObservedSegment.join FiveObservedChunk866.segment FiveObservedChunk914.segment)) (ObservedSegment.join FiveObservedChunk962.segment (ObservedSegment.join FiveObservedChunk1010.segment FiveObservedChunk1058.segment))))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join FiveObservedChunk1106.segment FiveObservedChunk1154.segment) (ObservedSegment.join FiveObservedChunk1202.segment (ObservedSegment.join FiveObservedChunk1250.segment FiveObservedChunk1298.segment))) (ObservedSegment.join (ObservedSegment.join FiveObservedChunk1346.segment FiveObservedChunk1394.segment) (ObservedSegment.join FiveObservedChunk1442.segment (ObservedSegment.join FiveObservedChunk1490.segment FiveObservedChunk1538.segment)))) (ObservedSegment.join (ObservedSegment.join (ObservedSegment.join FiveObservedChunk1586.segment FiveObservedChunk1634.segment) (ObservedSegment.join FiveObservedChunk1682.segment (ObservedSegment.join FiveObservedChunk1730.segment FiveObservedChunk1778.segment))) (ObservedSegment.join (ObservedSegment.join FiveObservedChunk1826.segment (ObservedSegment.join FiveObservedChunk1874.segment FiveObservedChunk1922.segment)) (ObservedSegment.join FiveObservedChunk1970.segment (ObservedSegment.join FiveObservedChunk2018.segment FiveObservedChunk2066.segment))))))

end FiveObservedThrough2066
