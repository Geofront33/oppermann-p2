import OppermannP2.HalfGreavesMixedRow43High3

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (239922734717, 138649954463) = (240904161066, 143607935478) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=416) (n:=16)
    (state:=(239922734717, 138649954463)) (result:=(240904161066, 143607935478)) (by decide) (by decide +kernel)

theorem throughHigh3328 : highAcc rowCost 3328 6272 (0,0) = (240904161066, 143607935478) :=
  @joinHigh rowCost 3328 128 6144 (0,0) (239922734717, 138649954463) (240904161066, 143607935478) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (240904161066, 143607935478) = (241862187587, 148690596666) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=400) (n:=16)
    (state:=(240904161066, 143607935478)) (result:=(241862187587, 148690596666)) (by decide) (by decide +kernel)

theorem throughHigh3200 : highAcc rowCost 3200 6400 (0,0) = (241862187587, 148690596666) :=
  @joinHigh rowCost 3200 128 6272 (0,0) (240904161066, 143607935478) (241862187587, 148690596666) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (241862187587, 148690596666) = (242787477499, 153902857788) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=384) (n:=16)
    (state:=(241862187587, 148690596666)) (result:=(242787477499, 153902857788)) (by decide) (by decide +kernel)

theorem throughHigh3072 : highAcc rowCost 3072 6528 (0,0) = (242787477499, 153902857788) :=
  @joinHigh rowCost 3072 128 6400 (0,0) (241862187587, 148690596666) (242787477499, 153902857788) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (242787477499, 153902857788) = (243703811973, 159249895956) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=368) (n:=16)
    (state:=(242787477499, 153902857788)) (result:=(243703811973, 159249895956)) (by decide) (by decide +kernel)

theorem throughHigh2944 : highAcc rowCost 2944 6656 (0,0) = (243703811973, 159249895956) :=
  @joinHigh rowCost 2944 128 6528 (0,0) (242787477499, 153902857788) (243703811973, 159249895956) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (243703811973, 159249895956) = (244586117606, 164737240608) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=352) (n:=16)
    (state:=(243703811973, 159249895956)) (result:=(244586117606, 164737240608)) (by decide) (by decide +kernel)

theorem throughHigh2816 : highAcc rowCost 2816 6784 (0,0) = (244586117606, 164737240608) :=
  @joinHigh rowCost 2816 128 6656 (0,0) (243703811973, 159249895956) (244586117606, 164737240608) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (244586117606, 164737240608) = (245451117297, 170370910410) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=336) (n:=16)
    (state:=(244586117606, 164737240608)) (result:=(245451117297, 170370910410)) (by decide) (by decide +kernel)

theorem throughHigh2688 : highAcc rowCost 2688 6912 (0,0) = (245451117297, 170370910410) :=
  @joinHigh rowCost 2688 128 6784 (0,0) (244586117606, 164737240608) (245451117297, 170370910410) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (245451117297, 170370910410) = (246303448103, 176157238518) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=320) (n:=16)
    (state:=(245451117297, 170370910410)) (result:=(246303448103, 176157238518)) (by decide) (by decide +kernel)

theorem throughHigh2560 : highAcc rowCost 2560 7040 (0,0) = (246303448103, 176157238518) :=
  @joinHigh rowCost 2560 128 6912 (0,0) (245451117297, 170370910410) (246303448103, 176157238518) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (246303448103, 176157238518) = (247160554984, 182104014223) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=304) (n:=16)
    (state:=(246303448103, 176157238518)) (result:=(247160554984, 182104014223)) (by decide) (by decide +kernel)

theorem throughHigh2432 : highAcc rowCost 2432 7168 (0,0) = (247160554984, 182104014223) :=
  @joinHigh rowCost 2432 128 7040 (0,0) (246303448103, 176157238518) (247160554984, 182104014223) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (247160554984, 182104014223) = (248011952409, 188218520340) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=288) (n:=16)
    (state:=(247160554984, 182104014223)) (result:=(248011952409, 188218520340)) (by decide) (by decide +kernel)

theorem throughHigh2304 : highAcc rowCost 2304 7296 (0,0) = (248011952409, 188218520340) :=
  @joinHigh rowCost 2304 128 7168 (0,0) (247160554984, 182104014223) (248011952409, 188218520340) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (248011952409, 188218520340) = (248855402656, 194508710612) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=272) (n:=16)
    (state:=(248011952409, 188218520340)) (result:=(248855402656, 194508710612)) (by decide) (by decide +kernel)

theorem throughHigh2176 : highAcc rowCost 2176 7424 (0,0) = (248855402656, 194508710612) :=
  @joinHigh rowCost 2176 128 7296 (0,0) (248011952409, 188218520340) (248855402656, 194508710612) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (248855402656, 194508710612) = (249634000673, 200983360793) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=256) (n:=16)
    (state:=(248855402656, 194508710612)) (result:=(249634000673, 200983360793)) (by decide) (by decide +kernel)

theorem throughHigh2048 : highAcc rowCost 2048 7552 (0,0) = (249634000673, 200983360793) :=
  @joinHigh rowCost 2048 128 7424 (0,0) (248855402656, 194508710612) (249634000673, 200983360793) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (249634000673, 200983360793) = (250409026281, 207651995933) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=240) (n:=16)
    (state:=(249634000673, 200983360793)) (result:=(250409026281, 207651995933)) (by decide) (by decide +kernel)

theorem throughHigh1920 : highAcc rowCost 1920 7680 (0,0) = (250409026281, 207651995933) :=
  @joinHigh rowCost 1920 128 7552 (0,0) (249634000673, 200983360793) (250409026281, 207651995933) throughHigh2048 high1920

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
