import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace608To640

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state608 : State := ⟨⟨(packedColumn% "boundary-0608.bin" 0), (packedColumn% "boundary-0608.bin" 1)⟩, ⟨(packedColumn% "boundary-0608.bin" 2), (packedColumn% "boundary-0608.bin" 3)⟩, (packedColumn% "boundary-0608.bin" 4)⟩
def state612 : State := ⟨⟨(packedColumn% "boundary-0612.bin" 0), (packedColumn% "boundary-0612.bin" 1)⟩, ⟨(packedColumn% "boundary-0612.bin" 2), (packedColumn% "boundary-0612.bin" 3)⟩, (packedColumn% "boundary-0612.bin" 4)⟩
def state616 : State := ⟨⟨(packedColumn% "boundary-0616.bin" 0), (packedColumn% "boundary-0616.bin" 1)⟩, ⟨(packedColumn% "boundary-0616.bin" 2), (packedColumn% "boundary-0616.bin" 3)⟩, (packedColumn% "boundary-0616.bin" 4)⟩
def state620 : State := ⟨⟨(packedColumn% "boundary-0620.bin" 0), (packedColumn% "boundary-0620.bin" 1)⟩, ⟨(packedColumn% "boundary-0620.bin" 2), (packedColumn% "boundary-0620.bin" 3)⟩, (packedColumn% "boundary-0620.bin" 4)⟩
def state624 : State := ⟨⟨(packedColumn% "boundary-0624.bin" 0), (packedColumn% "boundary-0624.bin" 1)⟩, ⟨(packedColumn% "boundary-0624.bin" 2), (packedColumn% "boundary-0624.bin" 3)⟩, (packedColumn% "boundary-0624.bin" 4)⟩
def state628 : State := ⟨⟨(packedColumn% "boundary-0628.bin" 0), (packedColumn% "boundary-0628.bin" 1)⟩, ⟨(packedColumn% "boundary-0628.bin" 2), (packedColumn% "boundary-0628.bin" 3)⟩, (packedColumn% "boundary-0628.bin" 4)⟩
def state632 : State := ⟨⟨(packedColumn% "boundary-0632.bin" 0), (packedColumn% "boundary-0632.bin" 1)⟩, ⟨(packedColumn% "boundary-0632.bin" 2), (packedColumn% "boundary-0632.bin" 3)⟩, (packedColumn% "boundary-0632.bin" 4)⟩
def state636 : State := ⟨⟨(packedColumn% "boundary-0636.bin" 0), (packedColumn% "boundary-0636.bin" 1)⟩, ⟨(packedColumn% "boundary-0636.bin" 2), (packedColumn% "boundary-0636.bin" 3)⟩, (packedColumn% "boundary-0636.bin" 4)⟩
def state640 : State := ⟨⟨(packedColumn% "boundary-0640.bin" 0), (packedColumn% "boundary-0640.bin" 1)⟩, ⟨(packedColumn% "boundary-0640.bin" 2), (packedColumn% "boundary-0640.bin" 3)⟩, (packedColumn% "boundary-0640.bin" 4)⟩
def initial : State := state608
def terminal : State := state640

theorem segment608To612 :
    stoppedRun 608 state608 4 = some state612 :=
  stoppedBatch%

theorem prefixTo612 :
    stoppedRun 608 initial 4 = some state612 :=
  segment608To612

theorem segment612To616 :
    stoppedRun 612 state612 4 = some state616 :=
  stoppedBatch%

theorem prefixTo616 :
    stoppedRun 608 initial 8 = some state616 :=
  stoppedRun_join (start:=608) (m:=4) (n:=4)
    prefixTo612 segment612To616

theorem segment616To620 :
    stoppedRun 616 state616 4 = some state620 :=
  stoppedBatch%

theorem prefixTo620 :
    stoppedRun 608 initial 12 = some state620 :=
  stoppedRun_join (start:=608) (m:=8) (n:=4)
    prefixTo616 segment616To620

theorem segment620To624 :
    stoppedRun 620 state620 4 = some state624 :=
  stoppedBatch%

theorem prefixTo624 :
    stoppedRun 608 initial 16 = some state624 :=
  stoppedRun_join (start:=608) (m:=12) (n:=4)
    prefixTo620 segment620To624

theorem segment624To628 :
    stoppedRun 624 state624 4 = some state628 :=
  stoppedBatch%

theorem prefixTo628 :
    stoppedRun 608 initial 20 = some state628 :=
  stoppedRun_join (start:=608) (m:=16) (n:=4)
    prefixTo624 segment624To628

theorem segment628To632 :
    stoppedRun 628 state628 4 = some state632 :=
  stoppedBatch%

theorem prefixTo632 :
    stoppedRun 608 initial 24 = some state632 :=
  stoppedRun_join (start:=608) (m:=20) (n:=4)
    prefixTo628 segment628To632

theorem segment632To636 :
    stoppedRun 632 state632 4 = some state636 :=
  stoppedBatch%

theorem prefixTo636 :
    stoppedRun 608 initial 28 = some state636 :=
  stoppedRun_join (start:=608) (m:=24) (n:=4)
    prefixTo632 segment632To636

theorem segment636To640 :
    stoppedRun 636 state636 4 = some state640 :=
  stoppedBatch%

theorem prefixTo640 :
    stoppedRun 608 initial 32 = some state640 :=
  stoppedRun_join (start:=608) (m:=28) (n:=4)
    prefixTo636 segment636To640

theorem checked : stoppedRun 608 initial 32 = some terminal :=
  prefixTo640

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace608To640
