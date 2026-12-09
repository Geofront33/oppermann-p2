import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace192To224

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state192 : State := ⟨⟨(packedColumn% "boundary-0192.bin" 0), (packedColumn% "boundary-0192.bin" 1)⟩, ⟨(packedColumn% "boundary-0192.bin" 2), (packedColumn% "boundary-0192.bin" 3)⟩, (packedColumn% "boundary-0192.bin" 4)⟩
def state196 : State := ⟨⟨(packedColumn% "boundary-0196.bin" 0), (packedColumn% "boundary-0196.bin" 1)⟩, ⟨(packedColumn% "boundary-0196.bin" 2), (packedColumn% "boundary-0196.bin" 3)⟩, (packedColumn% "boundary-0196.bin" 4)⟩
def state200 : State := ⟨⟨(packedColumn% "boundary-0200.bin" 0), (packedColumn% "boundary-0200.bin" 1)⟩, ⟨(packedColumn% "boundary-0200.bin" 2), (packedColumn% "boundary-0200.bin" 3)⟩, (packedColumn% "boundary-0200.bin" 4)⟩
def state204 : State := ⟨⟨(packedColumn% "boundary-0204.bin" 0), (packedColumn% "boundary-0204.bin" 1)⟩, ⟨(packedColumn% "boundary-0204.bin" 2), (packedColumn% "boundary-0204.bin" 3)⟩, (packedColumn% "boundary-0204.bin" 4)⟩
def state208 : State := ⟨⟨(packedColumn% "boundary-0208.bin" 0), (packedColumn% "boundary-0208.bin" 1)⟩, ⟨(packedColumn% "boundary-0208.bin" 2), (packedColumn% "boundary-0208.bin" 3)⟩, (packedColumn% "boundary-0208.bin" 4)⟩
def state212 : State := ⟨⟨(packedColumn% "boundary-0212.bin" 0), (packedColumn% "boundary-0212.bin" 1)⟩, ⟨(packedColumn% "boundary-0212.bin" 2), (packedColumn% "boundary-0212.bin" 3)⟩, (packedColumn% "boundary-0212.bin" 4)⟩
def state216 : State := ⟨⟨(packedColumn% "boundary-0216.bin" 0), (packedColumn% "boundary-0216.bin" 1)⟩, ⟨(packedColumn% "boundary-0216.bin" 2), (packedColumn% "boundary-0216.bin" 3)⟩, (packedColumn% "boundary-0216.bin" 4)⟩
def state220 : State := ⟨⟨(packedColumn% "boundary-0220.bin" 0), (packedColumn% "boundary-0220.bin" 1)⟩, ⟨(packedColumn% "boundary-0220.bin" 2), (packedColumn% "boundary-0220.bin" 3)⟩, (packedColumn% "boundary-0220.bin" 4)⟩
def state224 : State := ⟨⟨(packedColumn% "boundary-0224.bin" 0), (packedColumn% "boundary-0224.bin" 1)⟩, ⟨(packedColumn% "boundary-0224.bin" 2), (packedColumn% "boundary-0224.bin" 3)⟩, (packedColumn% "boundary-0224.bin" 4)⟩
def initial : State := state192
def terminal : State := state224

theorem segment192To196 :
    stoppedRun 192 state192 4 = some state196 :=
  stoppedBatch%

theorem prefixTo196 :
    stoppedRun 192 initial 4 = some state196 :=
  segment192To196

theorem segment196To200 :
    stoppedRun 196 state196 4 = some state200 :=
  stoppedBatch%

theorem prefixTo200 :
    stoppedRun 192 initial 8 = some state200 :=
  stoppedRun_join (start:=192) (m:=4) (n:=4)
    prefixTo196 segment196To200

theorem segment200To204 :
    stoppedRun 200 state200 4 = some state204 :=
  stoppedBatch%

theorem prefixTo204 :
    stoppedRun 192 initial 12 = some state204 :=
  stoppedRun_join (start:=192) (m:=8) (n:=4)
    prefixTo200 segment200To204

theorem segment204To208 :
    stoppedRun 204 state204 4 = some state208 :=
  stoppedBatch%

theorem prefixTo208 :
    stoppedRun 192 initial 16 = some state208 :=
  stoppedRun_join (start:=192) (m:=12) (n:=4)
    prefixTo204 segment204To208

theorem segment208To212 :
    stoppedRun 208 state208 4 = some state212 :=
  stoppedBatch%

theorem prefixTo212 :
    stoppedRun 192 initial 20 = some state212 :=
  stoppedRun_join (start:=192) (m:=16) (n:=4)
    prefixTo208 segment208To212

theorem segment212To216 :
    stoppedRun 212 state212 4 = some state216 :=
  stoppedBatch%

theorem prefixTo216 :
    stoppedRun 192 initial 24 = some state216 :=
  stoppedRun_join (start:=192) (m:=20) (n:=4)
    prefixTo212 segment212To216

theorem segment216To220 :
    stoppedRun 216 state216 4 = some state220 :=
  stoppedBatch%

theorem prefixTo220 :
    stoppedRun 192 initial 28 = some state220 :=
  stoppedRun_join (start:=192) (m:=24) (n:=4)
    prefixTo216 segment216To220

theorem segment220To224 :
    stoppedRun 220 state220 4 = some state224 :=
  stoppedBatch%

theorem prefixTo224 :
    stoppedRun 192 initial 32 = some state224 :=
  stoppedRun_join (start:=192) (m:=28) (n:=4)
    prefixTo220 segment220To224

theorem checked : stoppedRun 192 initial 32 = some terminal :=
  prefixTo224

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace192To224
