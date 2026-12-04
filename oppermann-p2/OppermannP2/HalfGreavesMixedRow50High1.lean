import OppermannP2.HalfGreavesMixedRow50High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow50

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6848 : highAcc rowCost 6848 128 (199283835118, 42863035832) = (200887531872, 45496681795) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=856) (n:=16)
    (state:=(199283835118, 42863035832)) (result:=(200887531872, 45496681795)) (by decide) (by decide +kernel)

theorem throughHigh6848 : highAcc rowCost 6848 3200 (0,0) = (200887531872, 45496681795) :=
  @joinHigh rowCost 6848 128 3072 (0,0) (199283835118, 42863035832) (200887531872, 45496681795) throughHigh6976 high6848

set_option maxHeartbeats 0 in
private theorem high6720 : highAcc rowCost 6720 128 (200887531872, 45496681795) = (202422947300, 48186328676) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=840) (n:=16)
    (state:=(200887531872, 45496681795)) (result:=(202422947300, 48186328676)) (by decide) (by decide +kernel)

theorem throughHigh6720 : highAcc rowCost 6720 3328 (0,0) = (202422947300, 48186328676) :=
  @joinHigh rowCost 6720 128 3200 (0,0) (200887531872, 45496681795) (202422947300, 48186328676) throughHigh6848 high6720

set_option maxHeartbeats 0 in
private theorem high6592 : highAcc rowCost 6592 128 (202422947300, 48186328676) = (203876847456, 50932482500) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=824) (n:=16)
    (state:=(202422947300, 48186328676)) (result:=(203876847456, 50932482500)) (by decide) (by decide +kernel)

theorem throughHigh6592 : highAcc rowCost 6592 3456 (0,0) = (203876847456, 50932482500) :=
  @joinHigh rowCost 6592 128 3328 (0,0) (202422947300, 48186328676) (203876847456, 50932482500) throughHigh6720 high6592

set_option maxHeartbeats 0 in
private theorem high6464 : highAcc rowCost 6464 128 (203876847456, 50932482500) = (205269065942, 53735741770) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=808) (n:=16)
    (state:=(203876847456, 50932482500)) (result:=(205269065942, 53735741770)) (by decide) (by decide +kernel)

theorem throughHigh6464 : highAcc rowCost 6464 3584 (0,0) = (205269065942, 53735741770) :=
  @joinHigh rowCost 6464 128 3456 (0,0) (203876847456, 50932482500) (205269065942, 53735741770) throughHigh6592 high6464

set_option maxHeartbeats 0 in
private theorem high6336 : highAcc rowCost 6336 128 (205269065942, 53735741770) = (206595595850, 56596786867) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=792) (n:=16)
    (state:=(205269065942, 53735741770)) (result:=(206595595850, 56596786867)) (by decide) (by decide +kernel)

theorem throughHigh6336 : highAcc rowCost 6336 3712 (0,0) = (206595595850, 56596786867) :=
  @joinHigh rowCost 6336 128 3584 (0,0) (205269065942, 53735741770) (206595595850, 56596786867) throughHigh6464 high6336

set_option maxHeartbeats 0 in
private theorem high6208 : highAcc rowCost 6208 128 (206595595850, 56596786867) = (207859874523, 59516364455) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=776) (n:=16)
    (state:=(206595595850, 56596786867)) (result:=(207859874523, 59516364455)) (by decide) (by decide +kernel)

theorem throughHigh6208 : highAcc rowCost 6208 3840 (0,0) = (207859874523, 59516364455) :=
  @joinHigh rowCost 6208 128 3712 (0,0) (206595595850, 56596786867) (207859874523, 59516364455) throughHigh6336 high6208

set_option maxHeartbeats 0 in
private theorem high6080 : highAcc rowCost 6080 128 (207859874523, 59516364455) = (209204844469, 62496200680) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=760) (n:=16)
    (state:=(207859874523, 59516364455)) (result:=(209204844469, 62496200680)) (by decide) (by decide +kernel)

theorem throughHigh6080 : highAcc rowCost 6080 3968 (0,0) = (209204844469, 62496200680) :=
  @joinHigh rowCost 6080 128 3840 (0,0) (207859874523, 59516364455) (209204844469, 62496200680) throughHigh6208 high6080

set_option maxHeartbeats 0 in
private theorem high5952 : highAcc rowCost 5952 128 (209204844469, 62496200680) = (210562669674, 65538736046) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=744) (n:=16)
    (state:=(209204844469, 62496200680)) (result:=(210562669674, 65538736046)) (by decide) (by decide +kernel)

theorem throughHigh5952 : highAcc rowCost 5952 4096 (0,0) = (210562669674, 65538736046) :=
  @joinHigh rowCost 5952 128 3968 (0,0) (209204844469, 62496200680) (210562669674, 65538736046) throughHigh6080 high5952

set_option maxHeartbeats 0 in
private theorem high5824 : highAcc rowCost 5824 128 (210562669674, 65538736046) = (211916565454, 68646079318) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=728) (n:=16)
    (state:=(210562669674, 65538736046)) (result:=(211916565454, 68646079318)) (by decide) (by decide +kernel)

theorem throughHigh5824 : highAcc rowCost 5824 4224 (0,0) = (211916565454, 68646079318) :=
  @joinHigh rowCost 5824 128 4096 (0,0) (210562669674, 65538736046) (211916565454, 68646079318) throughHigh5952 high5824

set_option maxHeartbeats 0 in
private theorem high5696 : highAcc rowCost 5696 128 (211916565454, 68646079318) = (213279440296, 71820164937) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=712) (n:=16)
    (state:=(211916565454, 68646079318)) (result:=(213279440296, 71820164937)) (by decide) (by decide +kernel)

theorem throughHigh5696 : highAcc rowCost 5696 4352 (0,0) = (213279440296, 71820164937) :=
  @joinHigh rowCost 5696 128 4224 (0,0) (211916565454, 68646079318) (213279440296, 71820164937) throughHigh5824 high5696

set_option maxHeartbeats 0 in
private theorem high5568 : highAcc rowCost 5568 128 (213279440296, 71820164937) = (214640623909, 75062796139) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=696) (n:=16)
    (state:=(213279440296, 71820164937)) (result:=(214640623909, 75062796139)) (by decide) (by decide +kernel)

theorem throughHigh5568 : highAcc rowCost 5568 4480 (0,0) = (214640623909, 75062796139) :=
  @joinHigh rowCost 5568 128 4352 (0,0) (213279440296, 71820164937) (214640623909, 75062796139) throughHigh5696 high5568

set_option maxHeartbeats 0 in
private theorem high5440 : highAcc rowCost 5440 128 (214640623909, 75062796139) = (215946921964, 78375815379) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=680) (n:=16)
    (state:=(214640623909, 75062796139)) (result:=(215946921964, 78375815379)) (by decide) (by decide +kernel)

theorem throughHigh5440 : highAcc rowCost 5440 4608 (0,0) = (215946921964, 78375815379) :=
  @joinHigh rowCost 5440 128 4480 (0,0) (214640623909, 75062796139) (215946921964, 78375815379) throughHigh5568 high5440

set_option maxHeartbeats 0 in
private theorem high5312 : highAcc rowCost 5312 128 (215946921964, 78375815379) = (217245898318, 81761110735) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=664) (n:=16)
    (state:=(215946921964, 78375815379)) (result:=(217245898318, 81761110735)) (by decide) (by decide +kernel)

theorem throughHigh5312 : highAcc rowCost 5312 4736 (0,0) = (217245898318, 81761110735) :=
  @joinHigh rowCost 5312 128 4608 (0,0) (215946921964, 78375815379) (217245898318, 81761110735) throughHigh5440 high5312

set_option maxHeartbeats 0 in
private theorem high5184 : highAcc rowCost 5184 128 (217245898318, 81761110735) = (218534400797, 85220534713) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=648) (n:=16)
    (state:=(217245898318, 81761110735)) (result:=(218534400797, 85220534713)) (by decide) (by decide +kernel)

theorem throughHigh5184 : highAcc rowCost 5184 4864 (0,0) = (218534400797, 85220534713) :=
  @joinHigh rowCost 5184 128 4736 (0,0) (217245898318, 81761110735) (218534400797, 85220534713) throughHigh5312 high5184

set_option maxHeartbeats 0 in
private theorem high5056 : highAcc rowCost 5056 128 (218534400797, 85220534713) = (219768648192, 88756037410) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=632) (n:=16)
    (state:=(218534400797, 85220534713)) (result:=(219768648192, 88756037410)) (by decide) (by decide +kernel)

theorem throughHigh5056 : highAcc rowCost 5056 4992 (0,0) = (219768648192, 88756037410) :=
  @joinHigh rowCost 5056 128 4864 (0,0) (218534400797, 85220534713) (219768648192, 88756037410) throughHigh5184 high5056

set_option maxHeartbeats 0 in
private theorem high4928 : highAcc rowCost 4928 128 (219768648192, 88756037410) = (220985680067, 92369717260) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=616) (n:=16)
    (state:=(219768648192, 88756037410)) (result:=(220985680067, 92369717260)) (by decide) (by decide +kernel)

theorem throughHigh4928 : highAcc rowCost 4928 5120 (0,0) = (220985680067, 92369717260) :=
  @joinHigh rowCost 4928 128 4992 (0,0) (219768648192, 88756037410) (220985680067, 92369717260) throughHigh5056 high4928

set_option maxHeartbeats 0 in
private theorem high4800 : highAcc rowCost 4800 128 (220985680067, 92369717260) = (222189287403, 96063654322) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=600) (n:=16)
    (state:=(220985680067, 92369717260)) (result:=(222189287403, 96063654322)) (by decide) (by decide +kernel)

theorem throughHigh4800 : highAcc rowCost 4800 5248 (0,0) = (222189287403, 96063654322) :=
  @joinHigh rowCost 4800 128 5120 (0,0) (220985680067, 92369717260) (222189287403, 96063654322) throughHigh4928 high4800

set_option maxHeartbeats 0 in
private theorem high4672 : highAcc rowCost 4672 128 (222189287403, 96063654322) = (223338700838, 99840093351) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=584) (n:=16)
    (state:=(222189287403, 96063654322)) (result:=(223338700838, 99840093351)) (by decide) (by decide +kernel)

theorem throughHigh4672 : highAcc rowCost 4672 5376 (0,0) = (223338700838, 99840093351) :=
  @joinHigh rowCost 4672 128 5248 (0,0) (222189287403, 96063654322) (223338700838, 99840093351) throughHigh4800 high4672

set_option maxHeartbeats 0 in
private theorem high4544 : highAcc rowCost 4544 128 (223338700838, 99840093351) = (224472266058, 103701437630) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=568) (n:=16)
    (state:=(223338700838, 99840093351)) (result:=(224472266058, 103701437630)) (by decide) (by decide +kernel)

theorem throughHigh4544 : highAcc rowCost 4544 5504 (0,0) = (224472266058, 103701437630) :=
  @joinHigh rowCost 4544 128 5376 (0,0) (223338700838, 99840093351) (224472266058, 103701437630) throughHigh4672 high4544

set_option maxHeartbeats 0 in
private theorem high4416 : highAcc rowCost 4416 128 (224472266058, 103701437630) = (225589050527, 107650125340) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=552) (n:=16)
    (state:=(224472266058, 103701437630)) (result:=(225589050527, 107650125340)) (by decide) (by decide +kernel)

theorem throughHigh4416 : highAcc rowCost 4416 5632 (0,0) = (225589050527, 107650125340) :=
  @joinHigh rowCost 4416 128 5504 (0,0) (224472266058, 103701437630) (225589050527, 107650125340) throughHigh4544 high4416

set_option maxHeartbeats 0 in
private theorem high4288 : highAcc rowCost 4288 128 (225589050527, 107650125340) = (226656674281, 111688813349) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=536) (n:=16)
    (state:=(225589050527, 107650125340)) (result:=(226656674281, 111688813349)) (by decide) (by decide +kernel)

theorem throughHigh4288 : highAcc rowCost 4288 5760 (0,0) = (226656674281, 111688813349) :=
  @joinHigh rowCost 4288 128 5632 (0,0) (225589050527, 107650125340) (226656674281, 111688813349) throughHigh4416 high4288

set_option maxHeartbeats 0 in
private theorem high4160 : highAcc rowCost 4160 128 (226656674281, 111688813349) = (227711979989, 115820311770) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=520) (n:=16)
    (state:=(226656674281, 111688813349)) (result:=(227711979989, 115820311770)) (by decide) (by decide +kernel)

theorem throughHigh4160 : highAcc rowCost 4160 5888 (0,0) = (227711979989, 115820311770) :=
  @joinHigh rowCost 4160 128 5760 (0,0) (226656674281, 111688813349) (227711979989, 115820311770) throughHigh4288 high4160

set_option maxHeartbeats 0 in
private theorem high4032 : highAcc rowCost 4032 128 (227711979989, 115820311770) = (228741764765, 120047510948) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=504) (n:=16)
    (state:=(227711979989, 115820311770)) (result:=(228741764765, 120047510948)) (by decide) (by decide +kernel)

theorem throughHigh4032 : highAcc rowCost 4032 6016 (0,0) = (228741764765, 120047510948) :=
  @joinHigh rowCost 4032 128 5888 (0,0) (227711979989, 115820311770) (228741764765, 120047510948) throughHigh4160 high4032

set_option maxHeartbeats 0 in
private theorem high3904 : highAcc rowCost 3904 128 (228741764765, 120047510948) = (229735343413, 124373586895) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=488) (n:=16)
    (state:=(228741764765, 120047510948)) (result:=(229735343413, 124373586895)) (by decide) (by decide +kernel)

theorem throughHigh3904 : highAcc rowCost 3904 6144 (0,0) = (229735343413, 124373586895) :=
  @joinHigh rowCost 3904 128 6016 (0,0) (228741764765, 120047510948) (229735343413, 124373586895) throughHigh4032 high3904

end OppermannP2.HalfGreaves.MixedFamily.MixedRow50
