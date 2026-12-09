import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace128To160

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state128 : State := ⟨⟨(packedColumn% "boundary-0128.bin" 0), (packedColumn% "boundary-0128.bin" 1)⟩, ⟨(packedColumn% "boundary-0128.bin" 2), (packedColumn% "boundary-0128.bin" 3)⟩, (packedColumn% "boundary-0128.bin" 4)⟩
def state132 : State := ⟨⟨(packedColumn% "boundary-0132.bin" 0), (packedColumn% "boundary-0132.bin" 1)⟩, ⟨(packedColumn% "boundary-0132.bin" 2), (packedColumn% "boundary-0132.bin" 3)⟩, (packedColumn% "boundary-0132.bin" 4)⟩
def state136 : State := ⟨⟨(packedColumn% "boundary-0136.bin" 0), (packedColumn% "boundary-0136.bin" 1)⟩, ⟨(packedColumn% "boundary-0136.bin" 2), (packedColumn% "boundary-0136.bin" 3)⟩, (packedColumn% "boundary-0136.bin" 4)⟩
def state140 : State := ⟨⟨(packedColumn% "boundary-0140.bin" 0), (packedColumn% "boundary-0140.bin" 1)⟩, ⟨(packedColumn% "boundary-0140.bin" 2), (packedColumn% "boundary-0140.bin" 3)⟩, (packedColumn% "boundary-0140.bin" 4)⟩
def state144 : State := ⟨⟨(packedColumn% "boundary-0144.bin" 0), (packedColumn% "boundary-0144.bin" 1)⟩, ⟨(packedColumn% "boundary-0144.bin" 2), (packedColumn% "boundary-0144.bin" 3)⟩, (packedColumn% "boundary-0144.bin" 4)⟩
def state148 : State := ⟨⟨(packedColumn% "boundary-0148.bin" 0), (packedColumn% "boundary-0148.bin" 1)⟩, ⟨(packedColumn% "boundary-0148.bin" 2), (packedColumn% "boundary-0148.bin" 3)⟩, (packedColumn% "boundary-0148.bin" 4)⟩
def state152 : State := ⟨⟨(packedColumn% "boundary-0152.bin" 0), (packedColumn% "boundary-0152.bin" 1)⟩, ⟨(packedColumn% "boundary-0152.bin" 2), (packedColumn% "boundary-0152.bin" 3)⟩, (packedColumn% "boundary-0152.bin" 4)⟩
def state156 : State := ⟨⟨(packedColumn% "boundary-0156.bin" 0), (packedColumn% "boundary-0156.bin" 1)⟩, ⟨(packedColumn% "boundary-0156.bin" 2), (packedColumn% "boundary-0156.bin" 3)⟩, (packedColumn% "boundary-0156.bin" 4)⟩
def state160 : State := ⟨⟨(packedColumn% "boundary-0160.bin" 0), (packedColumn% "boundary-0160.bin" 1)⟩, ⟨(packedColumn% "boundary-0160.bin" 2), (packedColumn% "boundary-0160.bin" 3)⟩, (packedColumn% "boundary-0160.bin" 4)⟩
def initial : State := state128
def terminal : State := state160

theorem segment128To132 :
    stoppedRun 128 state128 4 = some state132 :=
  stoppedBatch%

theorem prefixTo132 :
    stoppedRun 128 initial 4 = some state132 :=
  segment128To132

theorem segment132To136 :
    stoppedRun 132 state132 4 = some state136 :=
  stoppedBatch%

theorem prefixTo136 :
    stoppedRun 128 initial 8 = some state136 :=
  stoppedRun_join (start:=128) (m:=4) (n:=4)
    prefixTo132 segment132To136

theorem segment136To140 :
    stoppedRun 136 state136 4 = some state140 :=
  stoppedBatch%

theorem prefixTo140 :
    stoppedRun 128 initial 12 = some state140 :=
  stoppedRun_join (start:=128) (m:=8) (n:=4)
    prefixTo136 segment136To140

theorem segment140To144 :
    stoppedRun 140 state140 4 = some state144 :=
  stoppedBatch%

theorem prefixTo144 :
    stoppedRun 128 initial 16 = some state144 :=
  stoppedRun_join (start:=128) (m:=12) (n:=4)
    prefixTo140 segment140To144

theorem segment144To148 :
    stoppedRun 144 state144 4 = some state148 :=
  stoppedBatch%

theorem prefixTo148 :
    stoppedRun 128 initial 20 = some state148 :=
  stoppedRun_join (start:=128) (m:=16) (n:=4)
    prefixTo144 segment144To148

theorem segment148To152 :
    stoppedRun 148 state148 4 = some state152 :=
  stoppedBatch%

theorem prefixTo152 :
    stoppedRun 128 initial 24 = some state152 :=
  stoppedRun_join (start:=128) (m:=20) (n:=4)
    prefixTo148 segment148To152

theorem segment152To156 :
    stoppedRun 152 state152 4 = some state156 :=
  stoppedBatch%

theorem prefixTo156 :
    stoppedRun 128 initial 28 = some state156 :=
  stoppedRun_join (start:=128) (m:=24) (n:=4)
    prefixTo152 segment152To156

theorem segment156To160 :
    stoppedRun 156 state156 4 = some state160 :=
  stoppedBatch%

theorem prefixTo160 :
    stoppedRun 128 initial 32 = some state160 :=
  stoppedRun_join (start:=128) (m:=28) (n:=4)
    prefixTo156 segment156To160

theorem checked : stoppedRun 128 initial 32 = some terminal :=
  prefixTo160

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace128To160
