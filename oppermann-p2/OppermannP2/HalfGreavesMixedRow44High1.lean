import OppermannP2.HalfGreavesMixedRow44High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow44

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6464 : highAcc rowCost 6464 128 (205415645429, 45782402001) = (207068686699, 48608655860) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=808) (n:=16)
    (state:=(205415645429, 45782402001)) (result:=(207068686699, 48608655860)) (by decide) (by decide +kernel)

theorem throughHigh6464 : highAcc rowCost 6464 3200 (0,0) = (207068686699, 48608655860) :=
  @joinHigh rowCost 6464 128 3072 (0,0) (205415645429, 45782402001) (207068686699, 48608655860) throughHigh6592 high6464

set_option maxHeartbeats 0 in
private theorem high6336 : highAcc rowCost 6336 128 (207068686699, 48608655860) = (208651345678, 51496588908) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=792) (n:=16)
    (state:=(207068686699, 48608655860)) (result:=(208651345678, 51496588908)) (by decide) (by decide +kernel)

theorem throughHigh6336 : highAcc rowCost 6336 3328 (0,0) = (208651345678, 51496588908) :=
  @joinHigh rowCost 6336 128 3200 (0,0) (207068686699, 48608655860) (208651345678, 51496588908) throughHigh6464 high6336

set_option maxHeartbeats 0 in
private theorem high6208 : highAcc rowCost 6208 128 (208651345678, 51496588908) = (210149981223, 54446856190) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=776) (n:=16)
    (state:=(208651345678, 51496588908)) (result:=(210149981223, 54446856190)) (by decide) (by decide +kernel)

theorem throughHigh6208 : highAcc rowCost 6208 3456 (0,0) = (210149981223, 54446856190) :=
  @joinHigh rowCost 6208 128 3328 (0,0) (208651345678, 51496588908) (210149981223, 54446856190) throughHigh6336 high6208

set_option maxHeartbeats 0 in
private theorem high6080 : highAcc rowCost 6080 128 (210149981223, 54446856190) = (211585037202, 57460217906) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=760) (n:=16)
    (state:=(210149981223, 54446856190)) (result:=(211585037202, 57460217906)) (by decide) (by decide +kernel)

theorem throughHigh6080 : highAcc rowCost 6080 3584 (0,0) = (211585037202, 57460217906) :=
  @joinHigh rowCost 6080 128 3456 (0,0) (210149981223, 54446856190) (211585037202, 57460217906) throughHigh6208 high6080

set_option maxHeartbeats 0 in
private theorem high5952 : highAcc rowCost 5952 128 (211585037202, 57460217906) = (212952383415, 60537528558) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=744) (n:=16)
    (state:=(211585037202, 57460217906)) (result:=(212952383415, 60537528558)) (by decide) (by decide +kernel)

theorem throughHigh5952 : highAcc rowCost 5952 3712 (0,0) = (212952383415, 60537528558) :=
  @joinHigh rowCost 5952 128 3584 (0,0) (211585037202, 57460217906) (212952383415, 60537528558) throughHigh6080 high5952

set_option maxHeartbeats 0 in
private theorem high5824 : highAcc rowCost 5824 128 (212952383415, 60537528558) = (214255562969, 63679720713) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=728) (n:=16)
    (state:=(212952383415, 60537528558)) (result:=(214255562969, 63679720713)) (by decide) (by decide +kernel)

theorem throughHigh5824 : highAcc rowCost 5824 3840 (0,0) = (214255562969, 63679720713) :=
  @joinHigh rowCost 5824 128 3712 (0,0) (212952383415, 60537528558) (214255562969, 63679720713) throughHigh5952 high5824

set_option maxHeartbeats 0 in
private theorem high5696 : highAcc rowCost 5696 128 (214255562969, 63679720713) = (215641916606, 66888789208) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=712) (n:=16)
    (state:=(214255562969, 63679720713)) (result:=(215641916606, 66888789208)) (by decide) (by decide +kernel)

theorem throughHigh5696 : highAcc rowCost 5696 3968 (0,0) = (215641916606, 66888789208) :=
  @joinHigh rowCost 5696 128 3840 (0,0) (214255562969, 63679720713) (215641916606, 66888789208) throughHigh5824 high5696

set_option maxHeartbeats 0 in
private theorem high5568 : highAcc rowCost 5568 128 (215641916606, 66888789208) = (217041521049, 70167508340) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=696) (n:=16)
    (state:=(215641916606, 66888789208)) (result:=(217041521049, 70167508340)) (by decide) (by decide +kernel)

theorem throughHigh5568 : highAcc rowCost 5568 4096 (0,0) = (217041521049, 70167508340) :=
  @joinHigh rowCost 5568 128 3968 (0,0) (215641916606, 66888789208) (217041521049, 70167508340) throughHigh5696 high5568

set_option maxHeartbeats 0 in
private theorem high5440 : highAcc rowCost 5440 128 (217041521049, 70167508340) = (218437075160, 73518306603) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=680) (n:=16)
    (state:=(217041521049, 70167508340)) (result:=(218437075160, 73518306603)) (by decide) (by decide +kernel)

theorem throughHigh5440 : highAcc rowCost 5440 4224 (0,0) = (218437075160, 73518306603) :=
  @joinHigh rowCost 5440 128 4096 (0,0) (217041521049, 70167508340) (218437075160, 73518306603) throughHigh5568 high5440

set_option maxHeartbeats 0 in
private theorem high5312 : highAcc rowCost 5312 128 (218437075160, 73518306603) = (219841884613, 76943436395) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=664) (n:=16)
    (state:=(218437075160, 73518306603)) (result:=(219841884613, 76943436395)) (by decide) (by decide +kernel)

theorem throughHigh5312 : highAcc rowCost 5312 4352 (0,0) = (219841884613, 76943436395) :=
  @joinHigh rowCost 5312 128 4224 (0,0) (218437075160, 73518306603) (219841884613, 76943436395) throughHigh5440 high5312

set_option maxHeartbeats 0 in
private theorem high5184 : highAcc rowCost 5184 128 (219841884613, 76943436395) = (221244950799, 80445020694) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=648) (n:=16)
    (state:=(219841884613, 76943436395)) (result:=(221244950799, 80445020694)) (by decide) (by decide +kernel)

theorem throughHigh5184 : highAcc rowCost 5184 4480 (0,0) = (221244950799, 80445020694) :=
  @joinHigh rowCost 5184 128 4352 (0,0) (219841884613, 76943436395) (221244950799, 80445020694) throughHigh5312 high5184

set_option maxHeartbeats 0 in
private theorem high5056 : highAcc rowCost 5056 128 (221244950799, 80445020694) = (222591442640, 84025237671) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=632) (n:=16)
    (state:=(221244950799, 80445020694)) (result:=(222591442640, 84025237671)) (by decide) (by decide +kernel)

theorem throughHigh5056 : highAcc rowCost 5056 4608 (0,0) = (222591442640, 84025237671) :=
  @joinHigh rowCost 5056 128 4480 (0,0) (221244950799, 80445020694) (222591442640, 84025237671) throughHigh5184 high5056

set_option maxHeartbeats 0 in
private theorem high4928 : highAcc rowCost 4928 128 (222591442640, 84025237671) = (223930387497, 87686328565) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=616) (n:=16)
    (state:=(222591442640, 84025237671)) (result:=(223930387497, 87686328565)) (by decide) (by decide +kernel)

theorem throughHigh4928 : highAcc rowCost 4928 4736 (0,0) = (223930387497, 87686328565) :=
  @joinHigh rowCost 4928 128 4608 (0,0) (222591442640, 84025237671) (223930387497, 87686328565) throughHigh5056 high4928

set_option maxHeartbeats 0 in
private theorem high4800 : highAcc rowCost 4800 128 (223930387497, 87686328565) = (225258536206, 91430510860) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=600) (n:=16)
    (state:=(223930387497, 87686328565)) (result:=(225258536206, 91430510860)) (by decide) (by decide +kernel)

theorem throughHigh4800 : highAcc rowCost 4800 4864 (0,0) = (225258536206, 91430510860) :=
  @joinHigh rowCost 4800 128 4736 (0,0) (223930387497, 87686328565) (225258536206, 91430510860) throughHigh4928 high4800

set_option maxHeartbeats 0 in
private theorem high4672 : highAcc rowCost 4672 128 (225258536206, 91430510860) = (226530760444, 95260123406) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=584) (n:=16)
    (state:=(225258536206, 91430510860)) (result:=(226530760444, 95260123406)) (by decide) (by decide +kernel)

theorem throughHigh4672 : highAcc rowCost 4672 4992 (0,0) = (226530760444, 95260123406) :=
  @joinHigh rowCost 4672 128 4864 (0,0) (225258536206, 91430510860) (226530760444, 95260123406) throughHigh4800 high4672

set_option maxHeartbeats 0 in
private theorem high4544 : highAcc rowCost 4544 128 (226530760444, 95260123406) = (227785239454, 99177682905) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=568) (n:=16)
    (state:=(226530760444, 95260123406)) (result:=(227785239454, 99177682905)) (by decide) (by decide +kernel)

theorem throughHigh4544 : highAcc rowCost 4544 5120 (0,0) = (227785239454, 99177682905) :=
  @joinHigh rowCost 4544 128 4992 (0,0) (226530760444, 95260123406) (227785239454, 99177682905) throughHigh4672 high4544

set_option maxHeartbeats 0 in
private theorem high4416 : highAcc rowCost 4416 128 (227785239454, 99177682905) = (229025880862, 103185704731) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=552) (n:=16)
    (state:=(227785239454, 99177682905)) (result:=(229025880862, 103185704731)) (by decide) (by decide +kernel)

theorem throughHigh4416 : highAcc rowCost 4416 5248 (0,0) = (229025880862, 103185704731) :=
  @joinHigh rowCost 4416 128 5120 (0,0) (227785239454, 99177682905) (229025880862, 103185704731) throughHigh4544 high4416

set_option maxHeartbeats 0 in
private theorem high4288 : highAcc rowCost 4288 128 (229025880862, 103185704731) = (230210660864, 107286902973) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=536) (n:=16)
    (state:=(229025880862, 103185704731)) (result:=(230210660864, 107286902973)) (by decide) (by decide +kernel)

theorem throughHigh4288 : highAcc rowCost 4288 5376 (0,0) = (230210660864, 107286902973) :=
  @joinHigh rowCost 4288 128 5248 (0,0) (229025880862, 103185704731) (230210660864, 107286902973) throughHigh4416 high4288

set_option maxHeartbeats 0 in
private theorem high4160 : highAcc rowCost 4160 128 (230210660864, 107286902973) = (231379105013, 111484185931) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=520) (n:=16)
    (state:=(230210660864, 107286902973)) (result:=(231379105013, 111484185931)) (by decide) (by decide +kernel)

theorem throughHigh4160 : highAcc rowCost 4160 5504 (0,0) = (231379105013, 111484185931) :=
  @joinHigh rowCost 4160 128 5376 (0,0) (230210660864, 107286902973) (231379105013, 111484185931) throughHigh4288 high4160

set_option maxHeartbeats 0 in
private theorem high4032 : highAcc rowCost 4032 128 (231379105013, 111484185931) = (232530252082, 115780523827) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=504) (n:=16)
    (state:=(231379105013, 111484185931)) (result:=(232530252082, 115780523827)) (by decide) (by decide +kernel)

theorem throughHigh4032 : highAcc rowCost 4032 5632 (0,0) = (232530252082, 115780523827) :=
  @joinHigh rowCost 4032 128 5504 (0,0) (231379105013, 111484185931) (232530252082, 115780523827) throughHigh4160 high4032

set_option maxHeartbeats 0 in
private theorem high3904 : highAcc rowCost 3904 128 (232530252082, 115780523827) = (233630725797, 120179150885) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=488) (n:=16)
    (state:=(232530252082, 115780523827)) (result:=(233630725797, 120179150885)) (by decide) (by decide +kernel)

theorem throughHigh3904 : highAcc rowCost 3904 5760 (0,0) = (233630725797, 120179150885) :=
  @joinHigh rowCost 3904 128 5632 (0,0) (232530252082, 115780523827) (233630725797, 120179150885) throughHigh4032 high3904

set_option maxHeartbeats 0 in
private theorem high3776 : highAcc rowCost 3776 128 (233630725797, 120179150885) = (234718502450, 124683497055) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=472) (n:=16)
    (state:=(233630725797, 120179150885)) (result:=(234718502450, 124683497055)) (by decide) (by decide +kernel)

theorem throughHigh3776 : highAcc rowCost 3776 5888 (0,0) = (234718502450, 124683497055) :=
  @joinHigh rowCost 3776 128 5760 (0,0) (233630725797, 120179150885) (234718502450, 124683497055) throughHigh3904 high3776

set_option maxHeartbeats 0 in
private theorem high3648 : highAcc rowCost 3648 128 (234718502450, 124683497055) = (235779972912, 129297111205) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=456) (n:=16)
    (state:=(234718502450, 124683497055)) (result:=(235779972912, 129297111205)) (by decide) (by decide +kernel)

theorem throughHigh3648 : highAcc rowCost 3648 6016 (0,0) = (235779972912, 129297111205) :=
  @joinHigh rowCost 3648 128 5888 (0,0) (234718502450, 124683497055) (235779972912, 129297111205) throughHigh3776 high3648

set_option maxHeartbeats 0 in
private theorem high3520 : highAcc rowCost 3520 128 (235779972912, 129297111205) = (236804123210, 134023888526) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=440) (n:=16)
    (state:=(235779972912, 129297111205)) (result:=(236804123210, 134023888526)) (by decide) (by decide +kernel)

theorem throughHigh3520 : highAcc rowCost 3520 6144 (0,0) = (236804123210, 134023888526) :=
  @joinHigh rowCost 3520 128 6016 (0,0) (235779972912, 129297111205) (236804123210, 134023888526) throughHigh3648 high3520

end OppermannP2.HalfGreaves.MixedFamily.MixedRow44
