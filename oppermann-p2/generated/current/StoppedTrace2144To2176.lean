import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace2144To2176

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state2144 : State := ⟨⟨(packedColumn% "boundary-2144.bin" 0), (packedColumn% "boundary-2144.bin" 1)⟩, ⟨(packedColumn% "boundary-2144.bin" 2), (packedColumn% "boundary-2144.bin" 3)⟩, (packedColumn% "boundary-2144.bin" 4)⟩
def state2148 : State := ⟨⟨(packedColumn% "boundary-2148.bin" 0), (packedColumn% "boundary-2148.bin" 1)⟩, ⟨(packedColumn% "boundary-2148.bin" 2), (packedColumn% "boundary-2148.bin" 3)⟩, (packedColumn% "boundary-2148.bin" 4)⟩
def state2152 : State := ⟨⟨(packedColumn% "boundary-2152.bin" 0), (packedColumn% "boundary-2152.bin" 1)⟩, ⟨(packedColumn% "boundary-2152.bin" 2), (packedColumn% "boundary-2152.bin" 3)⟩, (packedColumn% "boundary-2152.bin" 4)⟩
def state2156 : State := ⟨⟨(packedColumn% "boundary-2156.bin" 0), (packedColumn% "boundary-2156.bin" 1)⟩, ⟨(packedColumn% "boundary-2156.bin" 2), (packedColumn% "boundary-2156.bin" 3)⟩, (packedColumn% "boundary-2156.bin" 4)⟩
def state2160 : State := ⟨⟨(packedColumn% "boundary-2160.bin" 0), (packedColumn% "boundary-2160.bin" 1)⟩, ⟨(packedColumn% "boundary-2160.bin" 2), (packedColumn% "boundary-2160.bin" 3)⟩, (packedColumn% "boundary-2160.bin" 4)⟩
def state2164 : State := ⟨⟨(packedColumn% "boundary-2164.bin" 0), (packedColumn% "boundary-2164.bin" 1)⟩, ⟨(packedColumn% "boundary-2164.bin" 2), (packedColumn% "boundary-2164.bin" 3)⟩, (packedColumn% "boundary-2164.bin" 4)⟩
def state2168 : State := ⟨⟨(packedColumn% "boundary-2168.bin" 0), (packedColumn% "boundary-2168.bin" 1)⟩, ⟨(packedColumn% "boundary-2168.bin" 2), (packedColumn% "boundary-2168.bin" 3)⟩, (packedColumn% "boundary-2168.bin" 4)⟩
def state2172 : State := ⟨⟨(packedColumn% "boundary-2172.bin" 0), (packedColumn% "boundary-2172.bin" 1)⟩, ⟨(packedColumn% "boundary-2172.bin" 2), (packedColumn% "boundary-2172.bin" 3)⟩, (packedColumn% "boundary-2172.bin" 4)⟩
def state2176 : State := ⟨⟨(packedColumn% "boundary-2176.bin" 0), (packedColumn% "boundary-2176.bin" 1)⟩, ⟨(packedColumn% "boundary-2176.bin" 2), (packedColumn% "boundary-2176.bin" 3)⟩, (packedColumn% "boundary-2176.bin" 4)⟩
def initial : State := state2144
def terminal : State := state2176

theorem segment2144To2148 :
    stoppedRun 2144 state2144 4 = some state2148 :=
  stoppedBatch%

theorem prefixTo2148 :
    stoppedRun 2144 initial 4 = some state2148 :=
  segment2144To2148

theorem segment2148To2152 :
    stoppedRun 2148 state2148 4 = some state2152 :=
  stoppedBatch%

theorem prefixTo2152 :
    stoppedRun 2144 initial 8 = some state2152 :=
  stoppedRun_join (start:=2144) (m:=4) (n:=4)
    prefixTo2148 segment2148To2152

theorem segment2152To2156 :
    stoppedRun 2152 state2152 4 = some state2156 :=
  stoppedBatch%

theorem prefixTo2156 :
    stoppedRun 2144 initial 12 = some state2156 :=
  stoppedRun_join (start:=2144) (m:=8) (n:=4)
    prefixTo2152 segment2152To2156

theorem segment2156To2160 :
    stoppedRun 2156 state2156 4 = some state2160 :=
  stoppedBatch%

theorem prefixTo2160 :
    stoppedRun 2144 initial 16 = some state2160 :=
  stoppedRun_join (start:=2144) (m:=12) (n:=4)
    prefixTo2156 segment2156To2160

theorem segment2160To2164 :
    stoppedRun 2160 state2160 4 = some state2164 :=
  stoppedBatch%

theorem prefixTo2164 :
    stoppedRun 2144 initial 20 = some state2164 :=
  stoppedRun_join (start:=2144) (m:=16) (n:=4)
    prefixTo2160 segment2160To2164

theorem segment2164To2168 :
    stoppedRun 2164 state2164 4 = some state2168 :=
  stoppedBatch%

theorem prefixTo2168 :
    stoppedRun 2144 initial 24 = some state2168 :=
  stoppedRun_join (start:=2144) (m:=20) (n:=4)
    prefixTo2164 segment2164To2168

theorem segment2168To2172 :
    stoppedRun 2168 state2168 4 = some state2172 :=
  stoppedBatch%

theorem prefixTo2172 :
    stoppedRun 2144 initial 28 = some state2172 :=
  stoppedRun_join (start:=2144) (m:=24) (n:=4)
    prefixTo2168 segment2168To2172

theorem segment2172To2176 :
    stoppedRun 2172 state2172 4 = some state2176 :=
  stoppedBatch%

theorem prefixTo2176 :
    stoppedRun 2144 initial 32 = some state2176 :=
  stoppedRun_join (start:=2144) (m:=28) (n:=4)
    prefixTo2172 segment2172To2176

theorem checked : stoppedRun 2144 initial 32 = some terminal :=
  prefixTo2176

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace2144To2176
