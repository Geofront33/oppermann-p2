import OppermannP2.HalfGreavesEleventhHigh4

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (302639315603, 88946414837) = (305607465646, 95781546423) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 2688 (0,0) = (305607465646, 95781546423) :=
  @joinHigh rowCost 2816 128 2560 (0,0) (302639315603, 88946414837) (305607465646, 95781546423) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (305607465646, 95781546423) = (308334913405, 102839363667) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 2816 (0,0) = (308334913405, 102839363667) :=
  @joinHigh rowCost 2688 128 2688 (0,0) (305607465646, 95781546423) (308334913405, 102839363667) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (308334913405, 102839363667) = (310923983637, 110125793553) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 2944 (0,0) = (310923983637, 110125793553) :=
  @joinHigh rowCost 2560 128 2816 (0,0) (308334913405, 102839363667) (310923983637, 110125793553) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (310923983637, 110125793553) = (313360926201, 117648104287) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 3072 (0,0) = (313360926201, 117648104287) :=
  @joinHigh rowCost 2432 128 2944 (0,0) (310923983637, 110125793553) (313360926201, 117648104287) throughHigh2560 high2432

end OppermannP2.HalfGreaves.Reduced.Eleventh
