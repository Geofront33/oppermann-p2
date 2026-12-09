import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace288To320

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state288 : State := ⟨⟨(packedColumn% "boundary-0288.bin" 0), (packedColumn% "boundary-0288.bin" 1)⟩, ⟨(packedColumn% "boundary-0288.bin" 2), (packedColumn% "boundary-0288.bin" 3)⟩, (packedColumn% "boundary-0288.bin" 4)⟩
def state292 : State := ⟨⟨(packedColumn% "boundary-0292.bin" 0), (packedColumn% "boundary-0292.bin" 1)⟩, ⟨(packedColumn% "boundary-0292.bin" 2), (packedColumn% "boundary-0292.bin" 3)⟩, (packedColumn% "boundary-0292.bin" 4)⟩
def state296 : State := ⟨⟨(packedColumn% "boundary-0296.bin" 0), (packedColumn% "boundary-0296.bin" 1)⟩, ⟨(packedColumn% "boundary-0296.bin" 2), (packedColumn% "boundary-0296.bin" 3)⟩, (packedColumn% "boundary-0296.bin" 4)⟩
def state300 : State := ⟨⟨(packedColumn% "boundary-0300.bin" 0), (packedColumn% "boundary-0300.bin" 1)⟩, ⟨(packedColumn% "boundary-0300.bin" 2), (packedColumn% "boundary-0300.bin" 3)⟩, (packedColumn% "boundary-0300.bin" 4)⟩
def state304 : State := ⟨⟨(packedColumn% "boundary-0304.bin" 0), (packedColumn% "boundary-0304.bin" 1)⟩, ⟨(packedColumn% "boundary-0304.bin" 2), (packedColumn% "boundary-0304.bin" 3)⟩, (packedColumn% "boundary-0304.bin" 4)⟩
def state308 : State := ⟨⟨(packedColumn% "boundary-0308.bin" 0), (packedColumn% "boundary-0308.bin" 1)⟩, ⟨(packedColumn% "boundary-0308.bin" 2), (packedColumn% "boundary-0308.bin" 3)⟩, (packedColumn% "boundary-0308.bin" 4)⟩
def state312 : State := ⟨⟨(packedColumn% "boundary-0312.bin" 0), (packedColumn% "boundary-0312.bin" 1)⟩, ⟨(packedColumn% "boundary-0312.bin" 2), (packedColumn% "boundary-0312.bin" 3)⟩, (packedColumn% "boundary-0312.bin" 4)⟩
def state316 : State := ⟨⟨(packedColumn% "boundary-0316.bin" 0), (packedColumn% "boundary-0316.bin" 1)⟩, ⟨(packedColumn% "boundary-0316.bin" 2), (packedColumn% "boundary-0316.bin" 3)⟩, (packedColumn% "boundary-0316.bin" 4)⟩
def state320 : State := ⟨⟨(packedColumn% "boundary-0320.bin" 0), (packedColumn% "boundary-0320.bin" 1)⟩, ⟨(packedColumn% "boundary-0320.bin" 2), (packedColumn% "boundary-0320.bin" 3)⟩, (packedColumn% "boundary-0320.bin" 4)⟩
def initial : State := state288
def terminal : State := state320

theorem segment288To292 :
    stoppedRun 288 state288 4 = some state292 :=
  stoppedBatch%

theorem prefixTo292 :
    stoppedRun 288 initial 4 = some state292 :=
  segment288To292

theorem segment292To296 :
    stoppedRun 292 state292 4 = some state296 :=
  stoppedBatch%

theorem prefixTo296 :
    stoppedRun 288 initial 8 = some state296 :=
  stoppedRun_join (start:=288) (m:=4) (n:=4)
    prefixTo292 segment292To296

theorem segment296To300 :
    stoppedRun 296 state296 4 = some state300 :=
  stoppedBatch%

theorem prefixTo300 :
    stoppedRun 288 initial 12 = some state300 :=
  stoppedRun_join (start:=288) (m:=8) (n:=4)
    prefixTo296 segment296To300

theorem segment300To304 :
    stoppedRun 300 state300 4 = some state304 :=
  stoppedBatch%

theorem prefixTo304 :
    stoppedRun 288 initial 16 = some state304 :=
  stoppedRun_join (start:=288) (m:=12) (n:=4)
    prefixTo300 segment300To304

theorem segment304To308 :
    stoppedRun 304 state304 4 = some state308 :=
  stoppedBatch%

theorem prefixTo308 :
    stoppedRun 288 initial 20 = some state308 :=
  stoppedRun_join (start:=288) (m:=16) (n:=4)
    prefixTo304 segment304To308

theorem segment308To312 :
    stoppedRun 308 state308 4 = some state312 :=
  stoppedBatch%

theorem prefixTo312 :
    stoppedRun 288 initial 24 = some state312 :=
  stoppedRun_join (start:=288) (m:=20) (n:=4)
    prefixTo308 segment308To312

theorem segment312To316 :
    stoppedRun 312 state312 4 = some state316 :=
  stoppedBatch%

theorem prefixTo316 :
    stoppedRun 288 initial 28 = some state316 :=
  stoppedRun_join (start:=288) (m:=24) (n:=4)
    prefixTo312 segment312To316

theorem segment316To320 :
    stoppedRun 316 state316 4 = some state320 :=
  stoppedBatch%

theorem prefixTo320 :
    stoppedRun 288 initial 32 = some state320 :=
  stoppedRun_join (start:=288) (m:=28) (n:=4)
    prefixTo316 segment316To320

theorem checked : stoppedRun 288 initial 32 = some terminal :=
  prefixTo320

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace288To320
