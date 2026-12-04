import OppermannP2.HalfGreavesMixedRow41High3

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (244973739658, 146025204316) = (245975827614, 151305336096) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=384) (n:=16)
    (state:=(244973739658, 146025204316)) (result:=(245975827614, 151305336096)) (by decide) (by decide +kernel)

theorem throughHigh3072 : highAcc rowCost 3072 6272 (0,0) = (245975827614, 151305336096) :=
  @joinHigh rowCost 3072 128 6144 (0,0) (244973739658, 146025204316) (245975827614, 151305336096) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (245975827614, 151305336096) = (246954023115, 156723157031) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=368) (n:=16)
    (state:=(245975827614, 151305336096)) (result:=(246954023115, 156723157031)) (by decide) (by decide +kernel)

theorem throughHigh2944 : highAcc rowCost 2944 6400 (0,0) = (246954023115, 156723157031) :=
  @joinHigh rowCost 2944 128 6272 (0,0) (245975827614, 151305336096) (246954023115, 156723157031) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (246954023115, 156723157031) = (247898792814, 162284383088) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=352) (n:=16)
    (state:=(246954023115, 156723157031)) (result:=(247898792814, 162284383088)) (by decide) (by decide +kernel)

theorem throughHigh2816 : highAcc rowCost 2816 6528 (0,0) = (247898792814, 162284383088) :=
  @joinHigh rowCost 2816 128 6400 (0,0) (246954023115, 156723157031) (247898792814, 162284383088) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (247898792814, 162284383088) = (248834418541, 167995052904) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=336) (n:=16)
    (state:=(247898792814, 162284383088)) (result:=(248834418541, 167995052904)) (by decide) (by decide +kernel)

theorem throughHigh2688 : highAcc rowCost 2688 6656 (0,0) = (248834418541, 167995052904) :=
  @joinHigh rowCost 2688 128 6528 (0,0) (247898792814, 162284383088) (248834418541, 167995052904) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (248834418541, 167995052904) = (249735299029, 173861634880) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=320) (n:=16)
    (state:=(248834418541, 167995052904)) (result:=(249735299029, 173861634880)) (by decide) (by decide +kernel)

theorem throughHigh2560 : highAcc rowCost 2560 6784 (0,0) = (249735299029, 173861634880) :=
  @joinHigh rowCost 2560 128 6656 (0,0) (248834418541, 167995052904) (249735299029, 173861634880) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (249735299029, 173861634880) = (250618509240, 179891180540) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=304) (n:=16)
    (state:=(249735299029, 173861634880)) (result:=(250618509240, 179891180540)) (by decide) (by decide +kernel)

theorem throughHigh2432 : highAcc rowCost 2432 6912 (0,0) = (250618509240, 179891180540) :=
  @joinHigh rowCost 2432 128 6784 (0,0) (249735299029, 173861634880) (250618509240, 179891180540) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (250618509240, 179891180540) = (251488783852, 186091145548) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=288) (n:=16)
    (state:=(250618509240, 179891180540)) (result:=(251488783852, 186091145548)) (by decide) (by decide +kernel)

theorem throughHigh2304 : highAcc rowCost 2304 7040 (0,0) = (251488783852, 186091145548) :=
  @joinHigh rowCost 2304 128 6912 (0,0) (250618509240, 179891180540) (251488783852, 186091145548) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (251488783852, 186091145548) = (252363935089, 192470622823) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=272) (n:=16)
    (state:=(251488783852, 186091145548)) (result:=(252363935089, 192470622823)) (by decide) (by decide +kernel)

theorem throughHigh2176 : highAcc rowCost 2176 7168 (0,0) = (252363935089, 192470622823) :=
  @joinHigh rowCost 2176 128 7040 (0,0) (251488783852, 186091145548) (252363935089, 192470622823) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (252363935089, 192470622823) = (253233256670, 199038250143) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=256) (n:=16)
    (state:=(252363935089, 192470622823)) (result:=(253233256670, 199038250143)) (by decide) (by decide +kernel)

theorem throughHigh2048 : highAcc rowCost 2048 7296 (0,0) = (253233256670, 199038250143) :=
  @joinHigh rowCost 2048 128 7168 (0,0) (252363935089, 192470622823) (253233256670, 199038250143) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (253233256670, 199038250143) = (254094463764, 205803482856) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=240) (n:=16)
    (state:=(253233256670, 199038250143)) (result:=(254094463764, 205803482856)) (by decide) (by decide +kernel)

theorem throughHigh1920 : highAcc rowCost 1920 7424 (0,0) = (254094463764, 205803482856) :=
  @joinHigh rowCost 1920 128 7296 (0,0) (253233256670, 199038250143) (254094463764, 205803482856) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (254094463764, 205803482856) = (254889453319, 212776771322) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=224) (n:=16)
    (state:=(254094463764, 205803482856)) (result:=(254889453319, 212776771322)) (by decide) (by decide +kernel)

theorem throughHigh1792 : highAcc rowCost 1792 7552 (0,0) = (254889453319, 212776771322) :=
  @joinHigh rowCost 1792 128 7424 (0,0) (254094463764, 205803482856) (254889453319, 212776771322) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (254889453319, 212776771322) = (255680795255, 219969500320) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=208) (n:=16)
    (state:=(254889453319, 212776771322)) (result:=(255680795255, 219969500320)) (by decide) (by decide +kernel)

theorem throughHigh1664 : highAcc rowCost 1664 7680 (0,0) = (255680795255, 219969500320) :=
  @joinHigh rowCost 1664 128 7552 (0,0) (254889453319, 212776771322) (255680795255, 219969500320) throughHigh1792 high1664

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
