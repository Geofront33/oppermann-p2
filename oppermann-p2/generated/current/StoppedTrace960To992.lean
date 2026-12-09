import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace960To992

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state960 : State := ⟨⟨(packedColumn% "boundary-0960.bin" 0), (packedColumn% "boundary-0960.bin" 1)⟩, ⟨(packedColumn% "boundary-0960.bin" 2), (packedColumn% "boundary-0960.bin" 3)⟩, (packedColumn% "boundary-0960.bin" 4)⟩
def state964 : State := ⟨⟨(packedColumn% "boundary-0964.bin" 0), (packedColumn% "boundary-0964.bin" 1)⟩, ⟨(packedColumn% "boundary-0964.bin" 2), (packedColumn% "boundary-0964.bin" 3)⟩, (packedColumn% "boundary-0964.bin" 4)⟩
def state968 : State := ⟨⟨(packedColumn% "boundary-0968.bin" 0), (packedColumn% "boundary-0968.bin" 1)⟩, ⟨(packedColumn% "boundary-0968.bin" 2), (packedColumn% "boundary-0968.bin" 3)⟩, (packedColumn% "boundary-0968.bin" 4)⟩
def state972 : State := ⟨⟨(packedColumn% "boundary-0972.bin" 0), (packedColumn% "boundary-0972.bin" 1)⟩, ⟨(packedColumn% "boundary-0972.bin" 2), (packedColumn% "boundary-0972.bin" 3)⟩, (packedColumn% "boundary-0972.bin" 4)⟩
def state976 : State := ⟨⟨(packedColumn% "boundary-0976.bin" 0), (packedColumn% "boundary-0976.bin" 1)⟩, ⟨(packedColumn% "boundary-0976.bin" 2), (packedColumn% "boundary-0976.bin" 3)⟩, (packedColumn% "boundary-0976.bin" 4)⟩
def state980 : State := ⟨⟨(packedColumn% "boundary-0980.bin" 0), (packedColumn% "boundary-0980.bin" 1)⟩, ⟨(packedColumn% "boundary-0980.bin" 2), (packedColumn% "boundary-0980.bin" 3)⟩, (packedColumn% "boundary-0980.bin" 4)⟩
def state984 : State := ⟨⟨(packedColumn% "boundary-0984.bin" 0), (packedColumn% "boundary-0984.bin" 1)⟩, ⟨(packedColumn% "boundary-0984.bin" 2), (packedColumn% "boundary-0984.bin" 3)⟩, (packedColumn% "boundary-0984.bin" 4)⟩
def state988 : State := ⟨⟨(packedColumn% "boundary-0988.bin" 0), (packedColumn% "boundary-0988.bin" 1)⟩, ⟨(packedColumn% "boundary-0988.bin" 2), (packedColumn% "boundary-0988.bin" 3)⟩, (packedColumn% "boundary-0988.bin" 4)⟩
def state992 : State := ⟨⟨(packedColumn% "boundary-0992.bin" 0), (packedColumn% "boundary-0992.bin" 1)⟩, ⟨(packedColumn% "boundary-0992.bin" 2), (packedColumn% "boundary-0992.bin" 3)⟩, (packedColumn% "boundary-0992.bin" 4)⟩
def initial : State := state960
def terminal : State := state992

theorem segment960To964 :
    stoppedRun 960 state960 4 = some state964 :=
  stoppedBatch%

theorem prefixTo964 :
    stoppedRun 960 initial 4 = some state964 :=
  segment960To964

theorem segment964To968 :
    stoppedRun 964 state964 4 = some state968 :=
  stoppedBatch%

theorem prefixTo968 :
    stoppedRun 960 initial 8 = some state968 :=
  stoppedRun_join (start:=960) (m:=4) (n:=4)
    prefixTo964 segment964To968

theorem segment968To972 :
    stoppedRun 968 state968 4 = some state972 :=
  stoppedBatch%

theorem prefixTo972 :
    stoppedRun 960 initial 12 = some state972 :=
  stoppedRun_join (start:=960) (m:=8) (n:=4)
    prefixTo968 segment968To972

theorem segment972To976 :
    stoppedRun 972 state972 4 = some state976 :=
  stoppedBatch%

theorem prefixTo976 :
    stoppedRun 960 initial 16 = some state976 :=
  stoppedRun_join (start:=960) (m:=12) (n:=4)
    prefixTo972 segment972To976

theorem segment976To980 :
    stoppedRun 976 state976 4 = some state980 :=
  stoppedBatch%

theorem prefixTo980 :
    stoppedRun 960 initial 20 = some state980 :=
  stoppedRun_join (start:=960) (m:=16) (n:=4)
    prefixTo976 segment976To980

theorem segment980To984 :
    stoppedRun 980 state980 4 = some state984 :=
  stoppedBatch%

theorem prefixTo984 :
    stoppedRun 960 initial 24 = some state984 :=
  stoppedRun_join (start:=960) (m:=20) (n:=4)
    prefixTo980 segment980To984

theorem segment984To988 :
    stoppedRun 984 state984 4 = some state988 :=
  stoppedBatch%

theorem prefixTo988 :
    stoppedRun 960 initial 28 = some state988 :=
  stoppedRun_join (start:=960) (m:=24) (n:=4)
    prefixTo984 segment984To988

theorem segment988To992 :
    stoppedRun 988 state988 4 = some state992 :=
  stoppedBatch%

theorem prefixTo992 :
    stoppedRun 960 initial 32 = some state992 :=
  stoppedRun_join (start:=960) (m:=28) (n:=4)
    prefixTo988 segment988To992

theorem checked : stoppedRun 960 initial 32 = some terminal :=
  prefixTo992

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace960To992
