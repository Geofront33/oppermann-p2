import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace96To128

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state96 : State := ⟨⟨(packedColumn% "boundary-0096.bin" 0), (packedColumn% "boundary-0096.bin" 1)⟩, ⟨(packedColumn% "boundary-0096.bin" 2), (packedColumn% "boundary-0096.bin" 3)⟩, (packedColumn% "boundary-0096.bin" 4)⟩
def state100 : State := ⟨⟨(packedColumn% "boundary-0100.bin" 0), (packedColumn% "boundary-0100.bin" 1)⟩, ⟨(packedColumn% "boundary-0100.bin" 2), (packedColumn% "boundary-0100.bin" 3)⟩, (packedColumn% "boundary-0100.bin" 4)⟩
def state104 : State := ⟨⟨(packedColumn% "boundary-0104.bin" 0), (packedColumn% "boundary-0104.bin" 1)⟩, ⟨(packedColumn% "boundary-0104.bin" 2), (packedColumn% "boundary-0104.bin" 3)⟩, (packedColumn% "boundary-0104.bin" 4)⟩
def state108 : State := ⟨⟨(packedColumn% "boundary-0108.bin" 0), (packedColumn% "boundary-0108.bin" 1)⟩, ⟨(packedColumn% "boundary-0108.bin" 2), (packedColumn% "boundary-0108.bin" 3)⟩, (packedColumn% "boundary-0108.bin" 4)⟩
def state112 : State := ⟨⟨(packedColumn% "boundary-0112.bin" 0), (packedColumn% "boundary-0112.bin" 1)⟩, ⟨(packedColumn% "boundary-0112.bin" 2), (packedColumn% "boundary-0112.bin" 3)⟩, (packedColumn% "boundary-0112.bin" 4)⟩
def state116 : State := ⟨⟨(packedColumn% "boundary-0116.bin" 0), (packedColumn% "boundary-0116.bin" 1)⟩, ⟨(packedColumn% "boundary-0116.bin" 2), (packedColumn% "boundary-0116.bin" 3)⟩, (packedColumn% "boundary-0116.bin" 4)⟩
def state120 : State := ⟨⟨(packedColumn% "boundary-0120.bin" 0), (packedColumn% "boundary-0120.bin" 1)⟩, ⟨(packedColumn% "boundary-0120.bin" 2), (packedColumn% "boundary-0120.bin" 3)⟩, (packedColumn% "boundary-0120.bin" 4)⟩
def state124 : State := ⟨⟨(packedColumn% "boundary-0124.bin" 0), (packedColumn% "boundary-0124.bin" 1)⟩, ⟨(packedColumn% "boundary-0124.bin" 2), (packedColumn% "boundary-0124.bin" 3)⟩, (packedColumn% "boundary-0124.bin" 4)⟩
def state128 : State := ⟨⟨(packedColumn% "boundary-0128.bin" 0), (packedColumn% "boundary-0128.bin" 1)⟩, ⟨(packedColumn% "boundary-0128.bin" 2), (packedColumn% "boundary-0128.bin" 3)⟩, (packedColumn% "boundary-0128.bin" 4)⟩
def initial : State := state96
def terminal : State := state128

theorem segment96To100 :
    stoppedRun 96 state96 4 = some state100 :=
  stoppedBatch%

theorem prefixTo100 :
    stoppedRun 96 initial 4 = some state100 :=
  segment96To100

theorem segment100To104 :
    stoppedRun 100 state100 4 = some state104 :=
  stoppedBatch%

theorem prefixTo104 :
    stoppedRun 96 initial 8 = some state104 :=
  stoppedRun_join (start:=96) (m:=4) (n:=4)
    prefixTo100 segment100To104

theorem segment104To108 :
    stoppedRun 104 state104 4 = some state108 :=
  stoppedBatch%

theorem prefixTo108 :
    stoppedRun 96 initial 12 = some state108 :=
  stoppedRun_join (start:=96) (m:=8) (n:=4)
    prefixTo104 segment104To108

theorem segment108To112 :
    stoppedRun 108 state108 4 = some state112 :=
  stoppedBatch%

theorem prefixTo112 :
    stoppedRun 96 initial 16 = some state112 :=
  stoppedRun_join (start:=96) (m:=12) (n:=4)
    prefixTo108 segment108To112

theorem segment112To116 :
    stoppedRun 112 state112 4 = some state116 :=
  stoppedBatch%

theorem prefixTo116 :
    stoppedRun 96 initial 20 = some state116 :=
  stoppedRun_join (start:=96) (m:=16) (n:=4)
    prefixTo112 segment112To116

theorem segment116To120 :
    stoppedRun 116 state116 4 = some state120 :=
  stoppedBatch%

theorem prefixTo120 :
    stoppedRun 96 initial 24 = some state120 :=
  stoppedRun_join (start:=96) (m:=20) (n:=4)
    prefixTo116 segment116To120

theorem segment120To124 :
    stoppedRun 120 state120 4 = some state124 :=
  stoppedBatch%

theorem prefixTo124 :
    stoppedRun 96 initial 28 = some state124 :=
  stoppedRun_join (start:=96) (m:=24) (n:=4)
    prefixTo120 segment120To124

theorem segment124To128 :
    stoppedRun 124 state124 4 = some state128 :=
  stoppedBatch%

theorem prefixTo128 :
    stoppedRun 96 initial 32 = some state128 :=
  stoppedRun_join (start:=96) (m:=28) (n:=4)
    prefixTo124 segment124To128

theorem checked : stoppedRun 96 initial 32 = some terminal :=
  prefixTo128

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace96To128
