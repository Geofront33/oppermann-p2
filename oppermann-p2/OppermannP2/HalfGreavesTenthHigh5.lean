import OppermannP2.HalfGreavesTenthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (307368054909, 92086800152) = (310382582296, 99188346501) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 2688 (0,0) = (310382582296, 99188346501) :=
  @joinHigh rowCost 2688 128 2560 (0,0) (307368054909, 92086800152) (310382582296, 99188346501) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (310382582296, 99188346501) = (313152646427, 106525137048) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 2816 (0,0) = (313152646427, 106525137048) :=
  @joinHigh rowCost 2560 128 2688 (0,0) (310382582296, 99188346501) (313152646427, 106525137048) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (313152646427, 106525137048) = (315782170881, 114103774277) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 2944 (0,0) = (315782170881, 114103774277) :=
  @joinHigh rowCost 2432 128 2816 (0,0) (313152646427, 106525137048) (315782170881, 114103774277) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (315782170881, 114103774277) = (318257190673, 121932299481) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 3072 (0,0) = (318257190673, 121932299481) :=
  @joinHigh rowCost 2304 128 2944 (0,0) (315782170881, 114103774277) (318257190673, 121932299481) throughHigh2432 high2304

end OppermannP2.HalfGreaves.Reduced.Tenth
