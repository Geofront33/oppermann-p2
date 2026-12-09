import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace320To352

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state320 : State := ⟨⟨(packedColumn% "boundary-0320.bin" 0), (packedColumn% "boundary-0320.bin" 1)⟩, ⟨(packedColumn% "boundary-0320.bin" 2), (packedColumn% "boundary-0320.bin" 3)⟩, (packedColumn% "boundary-0320.bin" 4)⟩
def state324 : State := ⟨⟨(packedColumn% "boundary-0324.bin" 0), (packedColumn% "boundary-0324.bin" 1)⟩, ⟨(packedColumn% "boundary-0324.bin" 2), (packedColumn% "boundary-0324.bin" 3)⟩, (packedColumn% "boundary-0324.bin" 4)⟩
def state328 : State := ⟨⟨(packedColumn% "boundary-0328.bin" 0), (packedColumn% "boundary-0328.bin" 1)⟩, ⟨(packedColumn% "boundary-0328.bin" 2), (packedColumn% "boundary-0328.bin" 3)⟩, (packedColumn% "boundary-0328.bin" 4)⟩
def state332 : State := ⟨⟨(packedColumn% "boundary-0332.bin" 0), (packedColumn% "boundary-0332.bin" 1)⟩, ⟨(packedColumn% "boundary-0332.bin" 2), (packedColumn% "boundary-0332.bin" 3)⟩, (packedColumn% "boundary-0332.bin" 4)⟩
def state336 : State := ⟨⟨(packedColumn% "boundary-0336.bin" 0), (packedColumn% "boundary-0336.bin" 1)⟩, ⟨(packedColumn% "boundary-0336.bin" 2), (packedColumn% "boundary-0336.bin" 3)⟩, (packedColumn% "boundary-0336.bin" 4)⟩
def state340 : State := ⟨⟨(packedColumn% "boundary-0340.bin" 0), (packedColumn% "boundary-0340.bin" 1)⟩, ⟨(packedColumn% "boundary-0340.bin" 2), (packedColumn% "boundary-0340.bin" 3)⟩, (packedColumn% "boundary-0340.bin" 4)⟩
def state344 : State := ⟨⟨(packedColumn% "boundary-0344.bin" 0), (packedColumn% "boundary-0344.bin" 1)⟩, ⟨(packedColumn% "boundary-0344.bin" 2), (packedColumn% "boundary-0344.bin" 3)⟩, (packedColumn% "boundary-0344.bin" 4)⟩
def state348 : State := ⟨⟨(packedColumn% "boundary-0348.bin" 0), (packedColumn% "boundary-0348.bin" 1)⟩, ⟨(packedColumn% "boundary-0348.bin" 2), (packedColumn% "boundary-0348.bin" 3)⟩, (packedColumn% "boundary-0348.bin" 4)⟩
def state352 : State := ⟨⟨(packedColumn% "boundary-0352.bin" 0), (packedColumn% "boundary-0352.bin" 1)⟩, ⟨(packedColumn% "boundary-0352.bin" 2), (packedColumn% "boundary-0352.bin" 3)⟩, (packedColumn% "boundary-0352.bin" 4)⟩
def initial : State := state320
def terminal : State := state352

theorem segment320To324 :
    stoppedRun 320 state320 4 = some state324 :=
  stoppedBatch%

theorem prefixTo324 :
    stoppedRun 320 initial 4 = some state324 :=
  segment320To324

theorem segment324To328 :
    stoppedRun 324 state324 4 = some state328 :=
  stoppedBatch%

theorem prefixTo328 :
    stoppedRun 320 initial 8 = some state328 :=
  stoppedRun_join (start:=320) (m:=4) (n:=4)
    prefixTo324 segment324To328

theorem segment328To332 :
    stoppedRun 328 state328 4 = some state332 :=
  stoppedBatch%

theorem prefixTo332 :
    stoppedRun 320 initial 12 = some state332 :=
  stoppedRun_join (start:=320) (m:=8) (n:=4)
    prefixTo328 segment328To332

theorem segment332To336 :
    stoppedRun 332 state332 4 = some state336 :=
  stoppedBatch%

theorem prefixTo336 :
    stoppedRun 320 initial 16 = some state336 :=
  stoppedRun_join (start:=320) (m:=12) (n:=4)
    prefixTo332 segment332To336

theorem segment336To340 :
    stoppedRun 336 state336 4 = some state340 :=
  stoppedBatch%

theorem prefixTo340 :
    stoppedRun 320 initial 20 = some state340 :=
  stoppedRun_join (start:=320) (m:=16) (n:=4)
    prefixTo336 segment336To340

theorem segment340To344 :
    stoppedRun 340 state340 4 = some state344 :=
  stoppedBatch%

theorem prefixTo344 :
    stoppedRun 320 initial 24 = some state344 :=
  stoppedRun_join (start:=320) (m:=20) (n:=4)
    prefixTo340 segment340To344

theorem segment344To348 :
    stoppedRun 344 state344 4 = some state348 :=
  stoppedBatch%

theorem prefixTo348 :
    stoppedRun 320 initial 28 = some state348 :=
  stoppedRun_join (start:=320) (m:=24) (n:=4)
    prefixTo344 segment344To348

theorem segment348To352 :
    stoppedRun 348 state348 4 = some state352 :=
  stoppedBatch%

theorem prefixTo352 :
    stoppedRun 320 initial 32 = some state352 :=
  stoppedRun_join (start:=320) (m:=28) (n:=4)
    prefixTo348 segment348To352

theorem checked : stoppedRun 320 initial 32 = some terminal :=
  prefixTo352

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace320To352
