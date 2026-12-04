import OppermannP2.HalfGreavesEleventhHigh3

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (287737449595, 63761215868) = (291989380319, 69738456347) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 2176 (0,0) = (291989380319, 69738456347) :=
  @joinHigh rowCost 3328 128 2048 (0,0) (287737449595, 63761215868) (291989380319, 69738456347) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (291989380319, 69738456347) = (295863294713, 75927340931) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 2304 (0,0) = (295863294713, 75927340931) :=
  @joinHigh rowCost 3200 128 2176 (0,0) (291989380319, 69738456347) (295863294713, 75927340931) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (295863294713, 75927340931) = (299427913501, 82329292176) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 2432 (0,0) = (299427913501, 82329292176) :=
  @joinHigh rowCost 3072 128 2304 (0,0) (295863294713, 75927340931) (299427913501, 82329292176) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (299427913501, 82329292176) = (302639315603, 88946414837) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 2560 (0,0) = (302639315603, 88946414837) :=
  @joinHigh rowCost 2944 128 2432 (0,0) (299427913501, 82329292176) (302639315603, 88946414837) throughHigh3072 high2944

end OppermannP2.HalfGreaves.Reduced.Eleventh
