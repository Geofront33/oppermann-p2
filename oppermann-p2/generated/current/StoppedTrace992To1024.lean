import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace992To1024

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state992 : State := ⟨⟨(packedColumn% "boundary-0992.bin" 0), (packedColumn% "boundary-0992.bin" 1)⟩, ⟨(packedColumn% "boundary-0992.bin" 2), (packedColumn% "boundary-0992.bin" 3)⟩, (packedColumn% "boundary-0992.bin" 4)⟩
def state996 : State := ⟨⟨(packedColumn% "boundary-0996.bin" 0), (packedColumn% "boundary-0996.bin" 1)⟩, ⟨(packedColumn% "boundary-0996.bin" 2), (packedColumn% "boundary-0996.bin" 3)⟩, (packedColumn% "boundary-0996.bin" 4)⟩
def state1000 : State := ⟨⟨(packedColumn% "boundary-1000.bin" 0), (packedColumn% "boundary-1000.bin" 1)⟩, ⟨(packedColumn% "boundary-1000.bin" 2), (packedColumn% "boundary-1000.bin" 3)⟩, (packedColumn% "boundary-1000.bin" 4)⟩
def state1004 : State := ⟨⟨(packedColumn% "boundary-1004.bin" 0), (packedColumn% "boundary-1004.bin" 1)⟩, ⟨(packedColumn% "boundary-1004.bin" 2), (packedColumn% "boundary-1004.bin" 3)⟩, (packedColumn% "boundary-1004.bin" 4)⟩
def state1008 : State := ⟨⟨(packedColumn% "boundary-1008.bin" 0), (packedColumn% "boundary-1008.bin" 1)⟩, ⟨(packedColumn% "boundary-1008.bin" 2), (packedColumn% "boundary-1008.bin" 3)⟩, (packedColumn% "boundary-1008.bin" 4)⟩
def state1012 : State := ⟨⟨(packedColumn% "boundary-1012.bin" 0), (packedColumn% "boundary-1012.bin" 1)⟩, ⟨(packedColumn% "boundary-1012.bin" 2), (packedColumn% "boundary-1012.bin" 3)⟩, (packedColumn% "boundary-1012.bin" 4)⟩
def state1016 : State := ⟨⟨(packedColumn% "boundary-1016.bin" 0), (packedColumn% "boundary-1016.bin" 1)⟩, ⟨(packedColumn% "boundary-1016.bin" 2), (packedColumn% "boundary-1016.bin" 3)⟩, (packedColumn% "boundary-1016.bin" 4)⟩
def state1020 : State := ⟨⟨(packedColumn% "boundary-1020.bin" 0), (packedColumn% "boundary-1020.bin" 1)⟩, ⟨(packedColumn% "boundary-1020.bin" 2), (packedColumn% "boundary-1020.bin" 3)⟩, (packedColumn% "boundary-1020.bin" 4)⟩
def state1024 : State := ⟨⟨(packedColumn% "boundary-1024.bin" 0), (packedColumn% "boundary-1024.bin" 1)⟩, ⟨(packedColumn% "boundary-1024.bin" 2), (packedColumn% "boundary-1024.bin" 3)⟩, (packedColumn% "boundary-1024.bin" 4)⟩
def initial : State := state992
def terminal : State := state1024

theorem segment992To996 :
    stoppedRun 992 state992 4 = some state996 :=
  stoppedBatch%

theorem prefixTo996 :
    stoppedRun 992 initial 4 = some state996 :=
  segment992To996

theorem segment996To1000 :
    stoppedRun 996 state996 4 = some state1000 :=
  stoppedBatch%

theorem prefixTo1000 :
    stoppedRun 992 initial 8 = some state1000 :=
  stoppedRun_join (start:=992) (m:=4) (n:=4)
    prefixTo996 segment996To1000

theorem segment1000To1004 :
    stoppedRun 1000 state1000 4 = some state1004 :=
  stoppedBatch%

theorem prefixTo1004 :
    stoppedRun 992 initial 12 = some state1004 :=
  stoppedRun_join (start:=992) (m:=8) (n:=4)
    prefixTo1000 segment1000To1004

theorem segment1004To1008 :
    stoppedRun 1004 state1004 4 = some state1008 :=
  stoppedBatch%

theorem prefixTo1008 :
    stoppedRun 992 initial 16 = some state1008 :=
  stoppedRun_join (start:=992) (m:=12) (n:=4)
    prefixTo1004 segment1004To1008

theorem segment1008To1012 :
    stoppedRun 1008 state1008 4 = some state1012 :=
  stoppedBatch%

theorem prefixTo1012 :
    stoppedRun 992 initial 20 = some state1012 :=
  stoppedRun_join (start:=992) (m:=16) (n:=4)
    prefixTo1008 segment1008To1012

theorem segment1012To1016 :
    stoppedRun 1012 state1012 4 = some state1016 :=
  stoppedBatch%

theorem prefixTo1016 :
    stoppedRun 992 initial 24 = some state1016 :=
  stoppedRun_join (start:=992) (m:=20) (n:=4)
    prefixTo1012 segment1012To1016

theorem segment1016To1020 :
    stoppedRun 1016 state1016 4 = some state1020 :=
  stoppedBatch%

theorem prefixTo1020 :
    stoppedRun 992 initial 28 = some state1020 :=
  stoppedRun_join (start:=992) (m:=24) (n:=4)
    prefixTo1016 segment1016To1020

theorem segment1020To1024 :
    stoppedRun 1020 state1020 4 = some state1024 :=
  stoppedBatch%

theorem prefixTo1024 :
    stoppedRun 992 initial 32 = some state1024 :=
  stoppedRun_join (start:=992) (m:=28) (n:=4)
    prefixTo1020 segment1020To1024

theorem checked : stoppedRun 992 initial 32 = some terminal :=
  prefixTo1024

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace992To1024
