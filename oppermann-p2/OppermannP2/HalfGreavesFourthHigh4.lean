import OppermannP2.HalfGreavesFourthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (322464383167, 81831089883) = (327229477944, 89659852511) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 2176 (0,0) = (327229477944, 89659852511) :=
  @joinHigh rowCost 2432 128 2048 (0,0) (322464383167, 81831089883) (327229477944, 89659852511) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (327229477944, 89659852511) = (331570933730, 97794716020) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 2304 (0,0) = (331570933730, 97794716020) :=
  @joinHigh rowCost 2304 128 2176 (0,0) (327229477944, 89659852511) (331570933730, 97794716020) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (331570933730, 97794716020) = (335565765130, 106241048562) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 2432 (0,0) = (335565765130, 106241048562) :=
  @joinHigh rowCost 2176 128 2304 (0,0) (331570933730, 97794716020) (335565765130, 106241048562) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (335565765130, 106241048562) = (339164750245, 115005413855) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 2560 (0,0) = (339164750245, 115005413855) :=
  @joinHigh rowCost 2048 128 2432 (0,0) (335565765130, 106241048562) (339164750245, 115005413855) throughHigh2176 high2048

end OppermannP2.HalfGreaves.Reduced.Fourth
