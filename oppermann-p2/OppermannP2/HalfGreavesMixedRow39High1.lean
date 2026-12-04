import OppermannP2.HalfGreavesMixedRow39High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (185608091045, 19843130079) = (189988000600, 22177868769) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=928) (n:=16)
    (state:=(185608091045, 19843130079)) (result:=(189988000600, 22177868769)) (by decide) (by decide +kernel)

theorem throughHigh7424 : highAcc rowCost 7424 1664 (0,0) = (189988000600, 22177868769) :=
  @joinHigh rowCost 7424 128 1536 (0,0) (185608091045, 19843130079) (189988000600, 22177868769) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (189988000600, 22177868769) = (194216419429, 24597124120) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=912) (n:=16)
    (state:=(189988000600, 22177868769)) (result:=(194216419429, 24597124120)) (by decide) (by decide +kernel)

theorem throughHigh7296 : highAcc rowCost 7296 1792 (0,0) = (194216419429, 24597124120) :=
  @joinHigh rowCost 7296 128 1664 (0,0) (189988000600, 22177868769) (194216419429, 24597124120) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (194216419429, 24597124120) = (197789199011, 27095473428) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=896) (n:=16)
    (state:=(194216419429, 24597124120)) (result:=(197789199011, 27095473428)) (by decide) (by decide +kernel)

theorem throughHigh7168 : highAcc rowCost 7168 1920 (0,0) = (197789199011, 27095473428) :=
  @joinHigh rowCost 7168 128 1792 (0,0) (194216419429, 24597124120) (197789199011, 27095473428) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (197789199011, 27095473428) = (201106819610, 29671442475) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=880) (n:=16)
    (state:=(197789199011, 27095473428)) (result:=(201106819610, 29671442475)) (by decide) (by decide +kernel)

theorem throughHigh7040 : highAcc rowCost 7040 2048 (0,0) = (201106819610, 29671442475) :=
  @joinHigh rowCost 7040 128 1920 (0,0) (197789199011, 27095473428) (201106819610, 29671442475) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (201106819610, 29671442475) = (204078599148, 32321370223) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=864) (n:=16)
    (state:=(201106819610, 29671442475)) (result:=(204078599148, 32321370223)) (by decide) (by decide +kernel)

theorem throughHigh6912 : highAcc rowCost 6912 2176 (0,0) = (204078599148, 32321370223) :=
  @joinHigh rowCost 6912 128 2048 (0,0) (201106819610, 29671442475) (204078599148, 32321370223) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (204078599148, 32321370223) = (206786173724, 35043986209) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=848) (n:=16)
    (state:=(204078599148, 32321370223)) (result:=(206786173724, 35043986209)) (by decide) (by decide +kernel)

theorem throughHigh6784 : highAcc rowCost 6784 2304 (0,0) = (206786173724, 35043986209) :=
  @joinHigh rowCost 6784 128 2176 (0,0) (204078599148, 32321370223) (206786173724, 35043986209) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (206786173724, 35043986209) = (209277573952, 37837911869) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=832) (n:=16)
    (state:=(206786173724, 35043986209)) (result:=(209277573952, 37837911869)) (by decide) (by decide +kernel)

theorem throughHigh6656 : highAcc rowCost 6656 2432 (0,0) = (209277573952, 37837911869) :=
  @joinHigh rowCost 6656 128 2304 (0,0) (206786173724, 35043986209) (209277573952, 37837911869) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (209277573952, 37837911869) = (211522102303, 40701930850) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=816) (n:=16)
    (state:=(209277573952, 37837911869)) (result:=(211522102303, 40701930850)) (by decide) (by decide +kernel)

theorem throughHigh6528 : highAcc rowCost 6528 2560 (0,0) = (211522102303, 40701930850) :=
  @joinHigh rowCost 6528 128 2432 (0,0) (209277573952, 37837911869) (211522102303, 40701930850) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (211522102303, 40701930850) = (213596615774, 43635091827) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=800) (n:=16)
    (state:=(211522102303, 40701930850)) (result:=(213596615774, 43635091827)) (by decide) (by decide +kernel)

theorem throughHigh6400 : highAcc rowCost 6400 2688 (0,0) = (213596615774, 43635091827) :=
  @joinHigh rowCost 6400 128 2560 (0,0) (211522102303, 40701930850) (213596615774, 43635091827) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (213596615774, 43635091827) = (215502896466, 46637048676) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=784) (n:=16)
    (state:=(213596615774, 43635091827)) (result:=(215502896466, 46637048676)) (by decide) (by decide +kernel)

theorem throughHigh6272 : highAcc rowCost 6272 2816 (0,0) = (215502896466, 46637048676) :=
  @joinHigh rowCost 6272 128 2688 (0,0) (213596615774, 43635091827) (215502896466, 46637048676) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (215502896466, 46637048676) = (217312461682, 49707874066) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=768) (n:=16)
    (state:=(215502896466, 46637048676)) (result:=(217312461682, 49707874066)) (by decide) (by decide +kernel)

theorem throughHigh6144 : highAcc rowCost 6144 2944 (0,0) = (217312461682, 49707874066) :=
  @joinHigh rowCost 6144 128 2816 (0,0) (215502896466, 46637048676) (217312461682, 49707874066) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (217312461682, 49707874066) = (219015701108, 52847981884) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=752) (n:=16)
    (state:=(217312461682, 49707874066)) (result:=(219015701108, 52847981884)) (by decide) (by decide +kernel)

theorem throughHigh6016 : highAcc rowCost 6016 3072 (0,0) = (219015701108, 52847981884) :=
  @joinHigh rowCost 6016 128 2944 (0,0) (217312461682, 49707874066) (219015701108, 52847981884) throughHigh6144 high6016

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
