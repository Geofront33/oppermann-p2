import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace224To256

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state224 : State := ⟨⟨(packedColumn% "boundary-0224.bin" 0), (packedColumn% "boundary-0224.bin" 1)⟩, ⟨(packedColumn% "boundary-0224.bin" 2), (packedColumn% "boundary-0224.bin" 3)⟩, (packedColumn% "boundary-0224.bin" 4)⟩
def state228 : State := ⟨⟨(packedColumn% "boundary-0228.bin" 0), (packedColumn% "boundary-0228.bin" 1)⟩, ⟨(packedColumn% "boundary-0228.bin" 2), (packedColumn% "boundary-0228.bin" 3)⟩, (packedColumn% "boundary-0228.bin" 4)⟩
def state232 : State := ⟨⟨(packedColumn% "boundary-0232.bin" 0), (packedColumn% "boundary-0232.bin" 1)⟩, ⟨(packedColumn% "boundary-0232.bin" 2), (packedColumn% "boundary-0232.bin" 3)⟩, (packedColumn% "boundary-0232.bin" 4)⟩
def state236 : State := ⟨⟨(packedColumn% "boundary-0236.bin" 0), (packedColumn% "boundary-0236.bin" 1)⟩, ⟨(packedColumn% "boundary-0236.bin" 2), (packedColumn% "boundary-0236.bin" 3)⟩, (packedColumn% "boundary-0236.bin" 4)⟩
def state240 : State := ⟨⟨(packedColumn% "boundary-0240.bin" 0), (packedColumn% "boundary-0240.bin" 1)⟩, ⟨(packedColumn% "boundary-0240.bin" 2), (packedColumn% "boundary-0240.bin" 3)⟩, (packedColumn% "boundary-0240.bin" 4)⟩
def state244 : State := ⟨⟨(packedColumn% "boundary-0244.bin" 0), (packedColumn% "boundary-0244.bin" 1)⟩, ⟨(packedColumn% "boundary-0244.bin" 2), (packedColumn% "boundary-0244.bin" 3)⟩, (packedColumn% "boundary-0244.bin" 4)⟩
def state248 : State := ⟨⟨(packedColumn% "boundary-0248.bin" 0), (packedColumn% "boundary-0248.bin" 1)⟩, ⟨(packedColumn% "boundary-0248.bin" 2), (packedColumn% "boundary-0248.bin" 3)⟩, (packedColumn% "boundary-0248.bin" 4)⟩
def state252 : State := ⟨⟨(packedColumn% "boundary-0252.bin" 0), (packedColumn% "boundary-0252.bin" 1)⟩, ⟨(packedColumn% "boundary-0252.bin" 2), (packedColumn% "boundary-0252.bin" 3)⟩, (packedColumn% "boundary-0252.bin" 4)⟩
def state256 : State := ⟨⟨(packedColumn% "boundary-0256.bin" 0), (packedColumn% "boundary-0256.bin" 1)⟩, ⟨(packedColumn% "boundary-0256.bin" 2), (packedColumn% "boundary-0256.bin" 3)⟩, (packedColumn% "boundary-0256.bin" 4)⟩
def initial : State := state224
def terminal : State := state256

theorem segment224To228 :
    stoppedRun 224 state224 4 = some state228 :=
  stoppedBatch%

theorem prefixTo228 :
    stoppedRun 224 initial 4 = some state228 :=
  segment224To228

theorem segment228To232 :
    stoppedRun 228 state228 4 = some state232 :=
  stoppedBatch%

theorem prefixTo232 :
    stoppedRun 224 initial 8 = some state232 :=
  stoppedRun_join (start:=224) (m:=4) (n:=4)
    prefixTo228 segment228To232

theorem segment232To236 :
    stoppedRun 232 state232 4 = some state236 :=
  stoppedBatch%

theorem prefixTo236 :
    stoppedRun 224 initial 12 = some state236 :=
  stoppedRun_join (start:=224) (m:=8) (n:=4)
    prefixTo232 segment232To236

theorem segment236To240 :
    stoppedRun 236 state236 4 = some state240 :=
  stoppedBatch%

theorem prefixTo240 :
    stoppedRun 224 initial 16 = some state240 :=
  stoppedRun_join (start:=224) (m:=12) (n:=4)
    prefixTo236 segment236To240

theorem segment240To244 :
    stoppedRun 240 state240 4 = some state244 :=
  stoppedBatch%

theorem prefixTo244 :
    stoppedRun 224 initial 20 = some state244 :=
  stoppedRun_join (start:=224) (m:=16) (n:=4)
    prefixTo240 segment240To244

theorem segment244To248 :
    stoppedRun 244 state244 4 = some state248 :=
  stoppedBatch%

theorem prefixTo248 :
    stoppedRun 224 initial 24 = some state248 :=
  stoppedRun_join (start:=224) (m:=20) (n:=4)
    prefixTo244 segment244To248

theorem segment248To252 :
    stoppedRun 248 state248 4 = some state252 :=
  stoppedBatch%

theorem prefixTo252 :
    stoppedRun 224 initial 28 = some state252 :=
  stoppedRun_join (start:=224) (m:=24) (n:=4)
    prefixTo248 segment248To252

theorem segment252To256 :
    stoppedRun 252 state252 4 = some state256 :=
  stoppedBatch%

theorem prefixTo256 :
    stoppedRun 224 initial 32 = some state256 :=
  stoppedRun_join (start:=224) (m:=28) (n:=4)
    prefixTo252 segment252To256

theorem checked : stoppedRun 224 initial 32 = some terminal :=
  prefixTo256

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace224To256
