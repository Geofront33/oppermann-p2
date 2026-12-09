import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace704To736

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state704 : State := ⟨⟨(packedColumn% "boundary-0704.bin" 0), (packedColumn% "boundary-0704.bin" 1)⟩, ⟨(packedColumn% "boundary-0704.bin" 2), (packedColumn% "boundary-0704.bin" 3)⟩, (packedColumn% "boundary-0704.bin" 4)⟩
def state708 : State := ⟨⟨(packedColumn% "boundary-0708.bin" 0), (packedColumn% "boundary-0708.bin" 1)⟩, ⟨(packedColumn% "boundary-0708.bin" 2), (packedColumn% "boundary-0708.bin" 3)⟩, (packedColumn% "boundary-0708.bin" 4)⟩
def state712 : State := ⟨⟨(packedColumn% "boundary-0712.bin" 0), (packedColumn% "boundary-0712.bin" 1)⟩, ⟨(packedColumn% "boundary-0712.bin" 2), (packedColumn% "boundary-0712.bin" 3)⟩, (packedColumn% "boundary-0712.bin" 4)⟩
def state716 : State := ⟨⟨(packedColumn% "boundary-0716.bin" 0), (packedColumn% "boundary-0716.bin" 1)⟩, ⟨(packedColumn% "boundary-0716.bin" 2), (packedColumn% "boundary-0716.bin" 3)⟩, (packedColumn% "boundary-0716.bin" 4)⟩
def state720 : State := ⟨⟨(packedColumn% "boundary-0720.bin" 0), (packedColumn% "boundary-0720.bin" 1)⟩, ⟨(packedColumn% "boundary-0720.bin" 2), (packedColumn% "boundary-0720.bin" 3)⟩, (packedColumn% "boundary-0720.bin" 4)⟩
def state724 : State := ⟨⟨(packedColumn% "boundary-0724.bin" 0), (packedColumn% "boundary-0724.bin" 1)⟩, ⟨(packedColumn% "boundary-0724.bin" 2), (packedColumn% "boundary-0724.bin" 3)⟩, (packedColumn% "boundary-0724.bin" 4)⟩
def state728 : State := ⟨⟨(packedColumn% "boundary-0728.bin" 0), (packedColumn% "boundary-0728.bin" 1)⟩, ⟨(packedColumn% "boundary-0728.bin" 2), (packedColumn% "boundary-0728.bin" 3)⟩, (packedColumn% "boundary-0728.bin" 4)⟩
def state732 : State := ⟨⟨(packedColumn% "boundary-0732.bin" 0), (packedColumn% "boundary-0732.bin" 1)⟩, ⟨(packedColumn% "boundary-0732.bin" 2), (packedColumn% "boundary-0732.bin" 3)⟩, (packedColumn% "boundary-0732.bin" 4)⟩
def state736 : State := ⟨⟨(packedColumn% "boundary-0736.bin" 0), (packedColumn% "boundary-0736.bin" 1)⟩, ⟨(packedColumn% "boundary-0736.bin" 2), (packedColumn% "boundary-0736.bin" 3)⟩, (packedColumn% "boundary-0736.bin" 4)⟩
def initial : State := state704
def terminal : State := state736

theorem segment704To708 :
    stoppedRun 704 state704 4 = some state708 :=
  stoppedBatch%

theorem prefixTo708 :
    stoppedRun 704 initial 4 = some state708 :=
  segment704To708

theorem segment708To712 :
    stoppedRun 708 state708 4 = some state712 :=
  stoppedBatch%

theorem prefixTo712 :
    stoppedRun 704 initial 8 = some state712 :=
  stoppedRun_join (start:=704) (m:=4) (n:=4)
    prefixTo708 segment708To712

theorem segment712To716 :
    stoppedRun 712 state712 4 = some state716 :=
  stoppedBatch%

theorem prefixTo716 :
    stoppedRun 704 initial 12 = some state716 :=
  stoppedRun_join (start:=704) (m:=8) (n:=4)
    prefixTo712 segment712To716

theorem segment716To720 :
    stoppedRun 716 state716 4 = some state720 :=
  stoppedBatch%

theorem prefixTo720 :
    stoppedRun 704 initial 16 = some state720 :=
  stoppedRun_join (start:=704) (m:=12) (n:=4)
    prefixTo716 segment716To720

theorem segment720To724 :
    stoppedRun 720 state720 4 = some state724 :=
  stoppedBatch%

theorem prefixTo724 :
    stoppedRun 704 initial 20 = some state724 :=
  stoppedRun_join (start:=704) (m:=16) (n:=4)
    prefixTo720 segment720To724

theorem segment724To728 :
    stoppedRun 724 state724 4 = some state728 :=
  stoppedBatch%

theorem prefixTo728 :
    stoppedRun 704 initial 24 = some state728 :=
  stoppedRun_join (start:=704) (m:=20) (n:=4)
    prefixTo724 segment724To728

theorem segment728To732 :
    stoppedRun 728 state728 4 = some state732 :=
  stoppedBatch%

theorem prefixTo732 :
    stoppedRun 704 initial 28 = some state732 :=
  stoppedRun_join (start:=704) (m:=24) (n:=4)
    prefixTo728 segment728To732

theorem segment732To736 :
    stoppedRun 732 state732 4 = some state736 :=
  stoppedBatch%

theorem prefixTo736 :
    stoppedRun 704 initial 32 = some state736 :=
  stoppedRun_join (start:=704) (m:=28) (n:=4)
    prefixTo732 segment732To736

theorem checked : stoppedRun 704 initial 32 = some terminal :=
  prefixTo736

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace704To736
