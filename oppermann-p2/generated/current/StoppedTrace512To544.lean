import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace512To544

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state512 : State := ⟨⟨(packedColumn% "boundary-0512.bin" 0), (packedColumn% "boundary-0512.bin" 1)⟩, ⟨(packedColumn% "boundary-0512.bin" 2), (packedColumn% "boundary-0512.bin" 3)⟩, (packedColumn% "boundary-0512.bin" 4)⟩
def state516 : State := ⟨⟨(packedColumn% "boundary-0516.bin" 0), (packedColumn% "boundary-0516.bin" 1)⟩, ⟨(packedColumn% "boundary-0516.bin" 2), (packedColumn% "boundary-0516.bin" 3)⟩, (packedColumn% "boundary-0516.bin" 4)⟩
def state520 : State := ⟨⟨(packedColumn% "boundary-0520.bin" 0), (packedColumn% "boundary-0520.bin" 1)⟩, ⟨(packedColumn% "boundary-0520.bin" 2), (packedColumn% "boundary-0520.bin" 3)⟩, (packedColumn% "boundary-0520.bin" 4)⟩
def state524 : State := ⟨⟨(packedColumn% "boundary-0524.bin" 0), (packedColumn% "boundary-0524.bin" 1)⟩, ⟨(packedColumn% "boundary-0524.bin" 2), (packedColumn% "boundary-0524.bin" 3)⟩, (packedColumn% "boundary-0524.bin" 4)⟩
def state528 : State := ⟨⟨(packedColumn% "boundary-0528.bin" 0), (packedColumn% "boundary-0528.bin" 1)⟩, ⟨(packedColumn% "boundary-0528.bin" 2), (packedColumn% "boundary-0528.bin" 3)⟩, (packedColumn% "boundary-0528.bin" 4)⟩
def state532 : State := ⟨⟨(packedColumn% "boundary-0532.bin" 0), (packedColumn% "boundary-0532.bin" 1)⟩, ⟨(packedColumn% "boundary-0532.bin" 2), (packedColumn% "boundary-0532.bin" 3)⟩, (packedColumn% "boundary-0532.bin" 4)⟩
def state536 : State := ⟨⟨(packedColumn% "boundary-0536.bin" 0), (packedColumn% "boundary-0536.bin" 1)⟩, ⟨(packedColumn% "boundary-0536.bin" 2), (packedColumn% "boundary-0536.bin" 3)⟩, (packedColumn% "boundary-0536.bin" 4)⟩
def state540 : State := ⟨⟨(packedColumn% "boundary-0540.bin" 0), (packedColumn% "boundary-0540.bin" 1)⟩, ⟨(packedColumn% "boundary-0540.bin" 2), (packedColumn% "boundary-0540.bin" 3)⟩, (packedColumn% "boundary-0540.bin" 4)⟩
def state544 : State := ⟨⟨(packedColumn% "boundary-0544.bin" 0), (packedColumn% "boundary-0544.bin" 1)⟩, ⟨(packedColumn% "boundary-0544.bin" 2), (packedColumn% "boundary-0544.bin" 3)⟩, (packedColumn% "boundary-0544.bin" 4)⟩
def initial : State := state512
def terminal : State := state544

theorem segment512To516 :
    stoppedRun 512 state512 4 = some state516 :=
  stoppedBatch%

theorem prefixTo516 :
    stoppedRun 512 initial 4 = some state516 :=
  segment512To516

theorem segment516To520 :
    stoppedRun 516 state516 4 = some state520 :=
  stoppedBatch%

theorem prefixTo520 :
    stoppedRun 512 initial 8 = some state520 :=
  stoppedRun_join (start:=512) (m:=4) (n:=4)
    prefixTo516 segment516To520

theorem segment520To524 :
    stoppedRun 520 state520 4 = some state524 :=
  stoppedBatch%

theorem prefixTo524 :
    stoppedRun 512 initial 12 = some state524 :=
  stoppedRun_join (start:=512) (m:=8) (n:=4)
    prefixTo520 segment520To524

theorem segment524To528 :
    stoppedRun 524 state524 4 = some state528 :=
  stoppedBatch%

theorem prefixTo528 :
    stoppedRun 512 initial 16 = some state528 :=
  stoppedRun_join (start:=512) (m:=12) (n:=4)
    prefixTo524 segment524To528

theorem segment528To532 :
    stoppedRun 528 state528 4 = some state532 :=
  stoppedBatch%

theorem prefixTo532 :
    stoppedRun 512 initial 20 = some state532 :=
  stoppedRun_join (start:=512) (m:=16) (n:=4)
    prefixTo528 segment528To532

theorem segment532To536 :
    stoppedRun 532 state532 4 = some state536 :=
  stoppedBatch%

theorem prefixTo536 :
    stoppedRun 512 initial 24 = some state536 :=
  stoppedRun_join (start:=512) (m:=20) (n:=4)
    prefixTo532 segment532To536

theorem segment536To540 :
    stoppedRun 536 state536 4 = some state540 :=
  stoppedBatch%

theorem prefixTo540 :
    stoppedRun 512 initial 28 = some state540 :=
  stoppedRun_join (start:=512) (m:=24) (n:=4)
    prefixTo536 segment536To540

theorem segment540To544 :
    stoppedRun 540 state540 4 = some state544 :=
  stoppedBatch%

theorem prefixTo544 :
    stoppedRun 512 initial 32 = some state544 :=
  stoppedRun_join (start:=512) (m:=28) (n:=4)
    prefixTo540 segment540To544

theorem checked : stoppedRun 512 initial 32 = some terminal :=
  prefixTo544

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace512To544
