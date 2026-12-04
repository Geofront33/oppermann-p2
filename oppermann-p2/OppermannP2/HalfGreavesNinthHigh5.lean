import OppermannP2.HalfGreavesNinthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (312246912924, 95397911172) = (315309289952, 102781962337) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 2688 (0,0) = (315309289952, 102781962337) :=
  @joinHigh rowCost 2560 128 2560 (0,0) (312246912924, 95397911172) (315309289952, 102781962337) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (315309289952, 102781962337) = (318123323354, 110414843497) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 2816 (0,0) = (318123323354, 110414843497) :=
  @joinHigh rowCost 2432 128 2688 (0,0) (315309289952, 102781962337) (318123323354, 110414843497) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (318123323354, 110414843497) = (320794586292, 118303914368) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 2944 (0,0) = (320794586292, 118303914368) :=
  @joinHigh rowCost 2304 128 2816 (0,0) (318123323354, 110414843497) (320794586292, 118303914368) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (320794586292, 118303914368) = (323308892112, 126458082757) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 3072 (0,0) = (323308892112, 126458082757) :=
  @joinHigh rowCost 2176 128 2944 (0,0) (320794586292, 118303914368) (323308892112, 126458082757) throughHigh2304 high2176

end OppermannP2.HalfGreaves.Reduced.Ninth
