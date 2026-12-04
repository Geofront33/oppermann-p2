import FiveArchiveChunk98
import FiveArchiveChunk146
import FiveArchiveChunk194
import FiveArchiveChunk242
import FiveArchiveChunk290
import FiveArchiveChunk338
import FiveArchiveChunk386
import FiveArchiveChunk434
import FiveArchiveChunk482
import FiveArchiveChunk530
import FiveArchiveChunk578
import FiveArchiveChunk626
import FiveArchiveChunk674
import FiveArchiveChunk722
import FiveArchiveChunk770
import FiveArchiveChunk818
import FiveArchiveChunk866
import FiveArchiveChunk914
import FiveArchiveChunk962
import FiveArchiveChunk1010
import FiveArchiveChunk1058
import FiveArchiveChunk1106
import FiveArchiveChunk1154
import FiveArchiveChunk1202
import FiveArchiveChunk1250
import FiveArchiveChunk1298
import FiveArchiveChunk1346
import FiveArchiveChunk1394
import FiveArchiveChunk1442
import FiveArchiveChunk1490
import FiveArchiveChunk1538
import FiveArchiveChunk1586
import FiveArchiveChunk1634
import FiveArchiveChunk1682
import FiveArchiveChunk1730
import FiveArchiveChunk1778
import FiveArchiveChunk1826
import FiveArchiveChunk1874
import FiveArchiveChunk1922
import FiveArchiveChunk1970
import FiveArchiveChunk2018
import FiveArchiveChunk2066
import FiveArchiveChunk2114
import FiveArchiveChunk2162
import FiveArchiveChunk2210
import FiveArchiveChunk2246
import FiveArchiveChunk2294
import FiveArchiveChunk2342
import FiveArchiveChunk2390
import FiveArchiveChunk2428
import ObservedAt2428


open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveArchiveThrough2428

theorem segment : ObservedSegment LimitArchive.limits 0 2428 FivePackedReplay.Through8.initial FivePackedReplay.Through2428.ending :=
  (ObservedSegment.append (ObservedSegment.append (ObservedSegment.append (ObservedSegment.append (ObservedSegment.append FiveArchiveChunk98.segment (ObservedSegment.append FiveArchiveChunk146.segment FiveArchiveChunk194.segment)) (ObservedSegment.append FiveArchiveChunk242.segment (ObservedSegment.append FiveArchiveChunk290.segment FiveArchiveChunk338.segment))) (ObservedSegment.append (ObservedSegment.append FiveArchiveChunk386.segment (ObservedSegment.append FiveArchiveChunk434.segment FiveArchiveChunk482.segment)) (ObservedSegment.append FiveArchiveChunk530.segment (ObservedSegment.append FiveArchiveChunk578.segment FiveArchiveChunk626.segment)))) (ObservedSegment.append (ObservedSegment.append (ObservedSegment.append FiveArchiveChunk674.segment (ObservedSegment.append FiveArchiveChunk722.segment FiveArchiveChunk770.segment)) (ObservedSegment.append FiveArchiveChunk818.segment (ObservedSegment.append FiveArchiveChunk866.segment FiveArchiveChunk914.segment))) (ObservedSegment.append (ObservedSegment.append FiveArchiveChunk962.segment (ObservedSegment.append FiveArchiveChunk1010.segment FiveArchiveChunk1058.segment)) (ObservedSegment.append (ObservedSegment.append FiveArchiveChunk1106.segment FiveArchiveChunk1154.segment) (ObservedSegment.append FiveArchiveChunk1202.segment FiveArchiveChunk1250.segment))))) (ObservedSegment.append (ObservedSegment.append (ObservedSegment.append (ObservedSegment.append FiveArchiveChunk1298.segment (ObservedSegment.append FiveArchiveChunk1346.segment FiveArchiveChunk1394.segment)) (ObservedSegment.append FiveArchiveChunk1442.segment (ObservedSegment.append FiveArchiveChunk1490.segment FiveArchiveChunk1538.segment))) (ObservedSegment.append (ObservedSegment.append FiveArchiveChunk1586.segment (ObservedSegment.append FiveArchiveChunk1634.segment FiveArchiveChunk1682.segment)) (ObservedSegment.append FiveArchiveChunk1730.segment (ObservedSegment.append FiveArchiveChunk1778.segment FiveArchiveChunk1826.segment)))) (ObservedSegment.append (ObservedSegment.append (ObservedSegment.append FiveArchiveChunk1874.segment (ObservedSegment.append FiveArchiveChunk1922.segment FiveArchiveChunk1970.segment)) (ObservedSegment.append FiveArchiveChunk2018.segment (ObservedSegment.append FiveArchiveChunk2066.segment FiveArchiveChunk2114.segment))) (ObservedSegment.append (ObservedSegment.append FiveArchiveChunk2162.segment (ObservedSegment.append FiveArchiveChunk2210.segment FiveArchiveChunk2246.segment)) (ObservedSegment.append (ObservedSegment.append FiveArchiveChunk2294.segment FiveArchiveChunk2342.segment) (ObservedSegment.append FiveArchiveChunk2390.segment FiveArchiveChunk2428.segment))))))

theorem last : LimitArchive.limits 2428 = FivePackedReplay.ObservedAt2428.caps :=
  CeilingStage.toLimits_eq_of_checkDense
    (stage := LimitArchive.bank.get 2428) (actual := FivePackedReplay.ObservedAt2428.caps) fiveReceiptTrue%

theorem observed {n A lo hi : ℕ} (large : 2^60≤n) (fit : lo≤33536) (band : InFiniteScore lo hi n) :
    ObservedBlock n A lo LimitArchive.limits 0 2429 :=
  segment.through_last FivePackedReplay.Through8.seed large fit band
    (Eq.mpr (congrArg (fun caps => caps.check FivePackedReplay.Through2428.ending = true) last) FivePackedReplay.ObservedAt2428.checked)

#print axioms observed

end FiveArchiveThrough2428
