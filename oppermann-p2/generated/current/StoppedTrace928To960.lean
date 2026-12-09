import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace928To960

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state928 : State := ⟨⟨(packedColumn% "boundary-0928.bin" 0), (packedColumn% "boundary-0928.bin" 1)⟩, ⟨(packedColumn% "boundary-0928.bin" 2), (packedColumn% "boundary-0928.bin" 3)⟩, (packedColumn% "boundary-0928.bin" 4)⟩
def state932 : State := ⟨⟨(packedColumn% "boundary-0932.bin" 0), (packedColumn% "boundary-0932.bin" 1)⟩, ⟨(packedColumn% "boundary-0932.bin" 2), (packedColumn% "boundary-0932.bin" 3)⟩, (packedColumn% "boundary-0932.bin" 4)⟩
def state936 : State := ⟨⟨(packedColumn% "boundary-0936.bin" 0), (packedColumn% "boundary-0936.bin" 1)⟩, ⟨(packedColumn% "boundary-0936.bin" 2), (packedColumn% "boundary-0936.bin" 3)⟩, (packedColumn% "boundary-0936.bin" 4)⟩
def state940 : State := ⟨⟨(packedColumn% "boundary-0940.bin" 0), (packedColumn% "boundary-0940.bin" 1)⟩, ⟨(packedColumn% "boundary-0940.bin" 2), (packedColumn% "boundary-0940.bin" 3)⟩, (packedColumn% "boundary-0940.bin" 4)⟩
def state944 : State := ⟨⟨(packedColumn% "boundary-0944.bin" 0), (packedColumn% "boundary-0944.bin" 1)⟩, ⟨(packedColumn% "boundary-0944.bin" 2), (packedColumn% "boundary-0944.bin" 3)⟩, (packedColumn% "boundary-0944.bin" 4)⟩
def state948 : State := ⟨⟨(packedColumn% "boundary-0948.bin" 0), (packedColumn% "boundary-0948.bin" 1)⟩, ⟨(packedColumn% "boundary-0948.bin" 2), (packedColumn% "boundary-0948.bin" 3)⟩, (packedColumn% "boundary-0948.bin" 4)⟩
def state952 : State := ⟨⟨(packedColumn% "boundary-0952.bin" 0), (packedColumn% "boundary-0952.bin" 1)⟩, ⟨(packedColumn% "boundary-0952.bin" 2), (packedColumn% "boundary-0952.bin" 3)⟩, (packedColumn% "boundary-0952.bin" 4)⟩
def state956 : State := ⟨⟨(packedColumn% "boundary-0956.bin" 0), (packedColumn% "boundary-0956.bin" 1)⟩, ⟨(packedColumn% "boundary-0956.bin" 2), (packedColumn% "boundary-0956.bin" 3)⟩, (packedColumn% "boundary-0956.bin" 4)⟩
def state960 : State := ⟨⟨(packedColumn% "boundary-0960.bin" 0), (packedColumn% "boundary-0960.bin" 1)⟩, ⟨(packedColumn% "boundary-0960.bin" 2), (packedColumn% "boundary-0960.bin" 3)⟩, (packedColumn% "boundary-0960.bin" 4)⟩
def initial : State := state928
def terminal : State := state960

theorem segment928To932 :
    stoppedRun 928 state928 4 = some state932 :=
  stoppedBatch%

theorem prefixTo932 :
    stoppedRun 928 initial 4 = some state932 :=
  segment928To932

theorem segment932To936 :
    stoppedRun 932 state932 4 = some state936 :=
  stoppedBatch%

theorem prefixTo936 :
    stoppedRun 928 initial 8 = some state936 :=
  stoppedRun_join (start:=928) (m:=4) (n:=4)
    prefixTo932 segment932To936

theorem segment936To940 :
    stoppedRun 936 state936 4 = some state940 :=
  stoppedBatch%

theorem prefixTo940 :
    stoppedRun 928 initial 12 = some state940 :=
  stoppedRun_join (start:=928) (m:=8) (n:=4)
    prefixTo936 segment936To940

theorem segment940To944 :
    stoppedRun 940 state940 4 = some state944 :=
  stoppedBatch%

theorem prefixTo944 :
    stoppedRun 928 initial 16 = some state944 :=
  stoppedRun_join (start:=928) (m:=12) (n:=4)
    prefixTo940 segment940To944

theorem segment944To948 :
    stoppedRun 944 state944 4 = some state948 :=
  stoppedBatch%

theorem prefixTo948 :
    stoppedRun 928 initial 20 = some state948 :=
  stoppedRun_join (start:=928) (m:=16) (n:=4)
    prefixTo944 segment944To948

theorem segment948To952 :
    stoppedRun 948 state948 4 = some state952 :=
  stoppedBatch%

theorem prefixTo952 :
    stoppedRun 928 initial 24 = some state952 :=
  stoppedRun_join (start:=928) (m:=20) (n:=4)
    prefixTo948 segment948To952

theorem segment952To956 :
    stoppedRun 952 state952 4 = some state956 :=
  stoppedBatch%

theorem prefixTo956 :
    stoppedRun 928 initial 28 = some state956 :=
  stoppedRun_join (start:=928) (m:=24) (n:=4)
    prefixTo952 segment952To956

theorem segment956To960 :
    stoppedRun 956 state956 4 = some state960 :=
  stoppedBatch%

theorem prefixTo960 :
    stoppedRun 928 initial 32 = some state960 :=
  stoppedRun_join (start:=928) (m:=28) (n:=4)
    prefixTo956 segment956To960

theorem checked : stoppedRun 928 initial 32 = some terminal :=
  prefixTo960

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace928To960
