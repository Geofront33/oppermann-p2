import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace160To192

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state160 : State := ⟨⟨(packedColumn% "boundary-0160.bin" 0), (packedColumn% "boundary-0160.bin" 1)⟩, ⟨(packedColumn% "boundary-0160.bin" 2), (packedColumn% "boundary-0160.bin" 3)⟩, (packedColumn% "boundary-0160.bin" 4)⟩
def state164 : State := ⟨⟨(packedColumn% "boundary-0164.bin" 0), (packedColumn% "boundary-0164.bin" 1)⟩, ⟨(packedColumn% "boundary-0164.bin" 2), (packedColumn% "boundary-0164.bin" 3)⟩, (packedColumn% "boundary-0164.bin" 4)⟩
def state168 : State := ⟨⟨(packedColumn% "boundary-0168.bin" 0), (packedColumn% "boundary-0168.bin" 1)⟩, ⟨(packedColumn% "boundary-0168.bin" 2), (packedColumn% "boundary-0168.bin" 3)⟩, (packedColumn% "boundary-0168.bin" 4)⟩
def state172 : State := ⟨⟨(packedColumn% "boundary-0172.bin" 0), (packedColumn% "boundary-0172.bin" 1)⟩, ⟨(packedColumn% "boundary-0172.bin" 2), (packedColumn% "boundary-0172.bin" 3)⟩, (packedColumn% "boundary-0172.bin" 4)⟩
def state176 : State := ⟨⟨(packedColumn% "boundary-0176.bin" 0), (packedColumn% "boundary-0176.bin" 1)⟩, ⟨(packedColumn% "boundary-0176.bin" 2), (packedColumn% "boundary-0176.bin" 3)⟩, (packedColumn% "boundary-0176.bin" 4)⟩
def state180 : State := ⟨⟨(packedColumn% "boundary-0180.bin" 0), (packedColumn% "boundary-0180.bin" 1)⟩, ⟨(packedColumn% "boundary-0180.bin" 2), (packedColumn% "boundary-0180.bin" 3)⟩, (packedColumn% "boundary-0180.bin" 4)⟩
def state184 : State := ⟨⟨(packedColumn% "boundary-0184.bin" 0), (packedColumn% "boundary-0184.bin" 1)⟩, ⟨(packedColumn% "boundary-0184.bin" 2), (packedColumn% "boundary-0184.bin" 3)⟩, (packedColumn% "boundary-0184.bin" 4)⟩
def state188 : State := ⟨⟨(packedColumn% "boundary-0188.bin" 0), (packedColumn% "boundary-0188.bin" 1)⟩, ⟨(packedColumn% "boundary-0188.bin" 2), (packedColumn% "boundary-0188.bin" 3)⟩, (packedColumn% "boundary-0188.bin" 4)⟩
def state192 : State := ⟨⟨(packedColumn% "boundary-0192.bin" 0), (packedColumn% "boundary-0192.bin" 1)⟩, ⟨(packedColumn% "boundary-0192.bin" 2), (packedColumn% "boundary-0192.bin" 3)⟩, (packedColumn% "boundary-0192.bin" 4)⟩
def initial : State := state160
def terminal : State := state192

theorem segment160To164 :
    stoppedRun 160 state160 4 = some state164 :=
  stoppedBatch%

theorem prefixTo164 :
    stoppedRun 160 initial 4 = some state164 :=
  segment160To164

theorem segment164To168 :
    stoppedRun 164 state164 4 = some state168 :=
  stoppedBatch%

theorem prefixTo168 :
    stoppedRun 160 initial 8 = some state168 :=
  stoppedRun_join (start:=160) (m:=4) (n:=4)
    prefixTo164 segment164To168

theorem segment168To172 :
    stoppedRun 168 state168 4 = some state172 :=
  stoppedBatch%

theorem prefixTo172 :
    stoppedRun 160 initial 12 = some state172 :=
  stoppedRun_join (start:=160) (m:=8) (n:=4)
    prefixTo168 segment168To172

theorem segment172To176 :
    stoppedRun 172 state172 4 = some state176 :=
  stoppedBatch%

theorem prefixTo176 :
    stoppedRun 160 initial 16 = some state176 :=
  stoppedRun_join (start:=160) (m:=12) (n:=4)
    prefixTo172 segment172To176

theorem segment176To180 :
    stoppedRun 176 state176 4 = some state180 :=
  stoppedBatch%

theorem prefixTo180 :
    stoppedRun 160 initial 20 = some state180 :=
  stoppedRun_join (start:=160) (m:=16) (n:=4)
    prefixTo176 segment176To180

theorem segment180To184 :
    stoppedRun 180 state180 4 = some state184 :=
  stoppedBatch%

theorem prefixTo184 :
    stoppedRun 160 initial 24 = some state184 :=
  stoppedRun_join (start:=160) (m:=20) (n:=4)
    prefixTo180 segment180To184

theorem segment184To188 :
    stoppedRun 184 state184 4 = some state188 :=
  stoppedBatch%

theorem prefixTo188 :
    stoppedRun 160 initial 28 = some state188 :=
  stoppedRun_join (start:=160) (m:=24) (n:=4)
    prefixTo184 segment184To188

theorem segment188To192 :
    stoppedRun 188 state188 4 = some state192 :=
  stoppedBatch%

theorem prefixTo192 :
    stoppedRun 160 initial 32 = some state192 :=
  stoppedRun_join (start:=160) (m:=28) (n:=4)
    prefixTo188 segment188To192

theorem checked : stoppedRun 160 initial 32 = some terminal :=
  prefixTo192

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace160To192
