import OppermannP2.HalfGreavesMixedRow40High3

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (247579843271, 149942590141) = (248592591738, 155396195224) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=368) (n:=16)
    (state:=(247579843271, 149942590141)) (result:=(248592591738, 155396195224)) (by decide) (by decide +kernel)

theorem throughHigh2944 : highAcc rowCost 2944 6272 (0,0) = (248592591738, 155396195224) :=
  @joinHigh rowCost 2944 128 6144 (0,0) (247579843271, 149942590141) (248592591738, 155396195224) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (248592591738, 155396195224) = (249581193574, 160994718496) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=352) (n:=16)
    (state:=(248592591738, 155396195224)) (result:=(249581193574, 160994718496)) (by decide) (by decide +kernel)

theorem throughHigh2816 : highAcc rowCost 2816 6400 (0,0) = (249581193574, 160994718496) :=
  @joinHigh rowCost 2816 128 6272 (0,0) (248592591738, 155396195224) (249581193574, 160994718496) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (249581193574, 160994718496) = (250536014015, 166744334665) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=336) (n:=16)
    (state:=(249581193574, 160994718496)) (result:=(250536014015, 166744334665)) (by decide) (by decide +kernel)

theorem throughHigh2688 : highAcc rowCost 2688 6528 (0,0) = (250536014015, 166744334665) :=
  @joinHigh rowCost 2688 128 6400 (0,0) (249581193574, 160994718496) (250536014015, 166744334665) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (250536014015, 166744334665) = (251481593207, 172651580316) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=320) (n:=16)
    (state:=(250536014015, 166744334665)) (result:=(251481593207, 172651580316)) (by decide) (by decide +kernel)

theorem throughHigh2560 : highAcc rowCost 2560 6656 (0,0) = (251481593207, 172651580316) :=
  @joinHigh rowCost 2560 128 6528 (0,0) (250536014015, 166744334665) (251481593207, 172651580316) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (251481593207, 172651580316) = (252392057529, 178723468195) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=304) (n:=16)
    (state:=(251481593207, 172651580316)) (result:=(252392057529, 178723468195)) (by decide) (by decide +kernel)

theorem throughHigh2432 : highAcc rowCost 2432 6784 (0,0) = (252392057529, 178723468195) :=
  @joinHigh rowCost 2432 128 6656 (0,0) (251481593207, 172651580316) (252392057529, 178723468195) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (252392057529, 178723468195) = (253284663593, 184967650155) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=288) (n:=16)
    (state:=(252392057529, 178723468195)) (result:=(253284663593, 184967650155)) (by decide) (by decide +kernel)

theorem throughHigh2304 : highAcc rowCost 2304 6912 (0,0) = (253284663593, 184967650155) :=
  @joinHigh rowCost 2304 128 6784 (0,0) (252392057529, 178723468195) (253284663593, 184967650155) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (253284663593, 184967650155) = (254164196446, 191392236760) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=272) (n:=16)
    (state:=(253284663593, 184967650155)) (result:=(254164196446, 191392236760)) (by decide) (by decide +kernel)

theorem throughHigh2176 : highAcc rowCost 2176 7040 (0,0) = (254164196446, 191392236760) :=
  @joinHigh rowCost 2176 128 6912 (0,0) (253284663593, 184967650155) (254164196446, 191392236760) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (254164196446, 191392236760) = (255048657803, 198007081154) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=256) (n:=16)
    (state:=(254164196446, 191392236760)) (result:=(255048657803, 198007081154)) (by decide) (by decide +kernel)

theorem throughHigh2048 : highAcc rowCost 2048 7168 (0,0) = (255048657803, 198007081154) :=
  @joinHigh rowCost 2048 128 7040 (0,0) (254164196446, 191392236760) (255048657803, 198007081154) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (255048657803, 198007081154) = (255927227486, 204821617280) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=240) (n:=16)
    (state:=(255048657803, 198007081154)) (result:=(255927227486, 204821617280)) (by decide) (by decide +kernel)

theorem throughHigh1920 : highAcc rowCost 1920 7296 (0,0) = (255927227486, 204821617280) :=
  @joinHigh rowCost 1920 128 7168 (0,0) (255048657803, 198007081154) (255927227486, 204821617280) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (255927227486, 204821617280) = (256797596358, 211846185846) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=224) (n:=16)
    (state:=(255927227486, 204821617280)) (result:=(256797596358, 211846185846)) (by decide) (by decide +kernel)

theorem throughHigh1792 : highAcc rowCost 1792 7424 (0,0) = (256797596358, 211846185846) :=
  @joinHigh rowCost 1792 128 7296 (0,0) (255927227486, 204821617280) (256797596358, 211846185846) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (256797596358, 211846185846) = (257601043248, 219092227815) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=208) (n:=16)
    (state:=(256797596358, 211846185846)) (result:=(257601043248, 219092227815)) (by decide) (by decide +kernel)

theorem throughHigh1664 : highAcc rowCost 1664 7552 (0,0) = (257601043248, 219092227815) :=
  @joinHigh rowCost 1664 128 7424 (0,0) (256797596358, 211846185846) (257601043248, 219092227815) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (257601043248, 219092227815) = (258574059875, 226574212869) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=192) (n:=16)
    (state:=(257601043248, 219092227815)) (result:=(258574059875, 226574212869)) (by decide) (by decide +kernel)

theorem throughHigh1536 : highAcc rowCost 1536 7680 (0,0) = (258574059875, 226574212869) :=
  @joinHigh rowCost 1536 128 7552 (0,0) (257601043248, 219092227815) (258574059875, 226574212869) throughHigh1664 high1536

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
