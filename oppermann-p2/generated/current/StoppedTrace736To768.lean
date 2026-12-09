import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace736To768

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state736 : State := ⟨⟨(packedColumn% "boundary-0736.bin" 0), (packedColumn% "boundary-0736.bin" 1)⟩, ⟨(packedColumn% "boundary-0736.bin" 2), (packedColumn% "boundary-0736.bin" 3)⟩, (packedColumn% "boundary-0736.bin" 4)⟩
def state740 : State := ⟨⟨(packedColumn% "boundary-0740.bin" 0), (packedColumn% "boundary-0740.bin" 1)⟩, ⟨(packedColumn% "boundary-0740.bin" 2), (packedColumn% "boundary-0740.bin" 3)⟩, (packedColumn% "boundary-0740.bin" 4)⟩
def state744 : State := ⟨⟨(packedColumn% "boundary-0744.bin" 0), (packedColumn% "boundary-0744.bin" 1)⟩, ⟨(packedColumn% "boundary-0744.bin" 2), (packedColumn% "boundary-0744.bin" 3)⟩, (packedColumn% "boundary-0744.bin" 4)⟩
def state748 : State := ⟨⟨(packedColumn% "boundary-0748.bin" 0), (packedColumn% "boundary-0748.bin" 1)⟩, ⟨(packedColumn% "boundary-0748.bin" 2), (packedColumn% "boundary-0748.bin" 3)⟩, (packedColumn% "boundary-0748.bin" 4)⟩
def state752 : State := ⟨⟨(packedColumn% "boundary-0752.bin" 0), (packedColumn% "boundary-0752.bin" 1)⟩, ⟨(packedColumn% "boundary-0752.bin" 2), (packedColumn% "boundary-0752.bin" 3)⟩, (packedColumn% "boundary-0752.bin" 4)⟩
def state756 : State := ⟨⟨(packedColumn% "boundary-0756.bin" 0), (packedColumn% "boundary-0756.bin" 1)⟩, ⟨(packedColumn% "boundary-0756.bin" 2), (packedColumn% "boundary-0756.bin" 3)⟩, (packedColumn% "boundary-0756.bin" 4)⟩
def state760 : State := ⟨⟨(packedColumn% "boundary-0760.bin" 0), (packedColumn% "boundary-0760.bin" 1)⟩, ⟨(packedColumn% "boundary-0760.bin" 2), (packedColumn% "boundary-0760.bin" 3)⟩, (packedColumn% "boundary-0760.bin" 4)⟩
def state764 : State := ⟨⟨(packedColumn% "boundary-0764.bin" 0), (packedColumn% "boundary-0764.bin" 1)⟩, ⟨(packedColumn% "boundary-0764.bin" 2), (packedColumn% "boundary-0764.bin" 3)⟩, (packedColumn% "boundary-0764.bin" 4)⟩
def state768 : State := ⟨⟨(packedColumn% "boundary-0768.bin" 0), (packedColumn% "boundary-0768.bin" 1)⟩, ⟨(packedColumn% "boundary-0768.bin" 2), (packedColumn% "boundary-0768.bin" 3)⟩, (packedColumn% "boundary-0768.bin" 4)⟩
def initial : State := state736
def terminal : State := state768

theorem segment736To740 :
    stoppedRun 736 state736 4 = some state740 :=
  stoppedBatch%

theorem prefixTo740 :
    stoppedRun 736 initial 4 = some state740 :=
  segment736To740

theorem segment740To744 :
    stoppedRun 740 state740 4 = some state744 :=
  stoppedBatch%

theorem prefixTo744 :
    stoppedRun 736 initial 8 = some state744 :=
  stoppedRun_join (start:=736) (m:=4) (n:=4)
    prefixTo740 segment740To744

theorem segment744To748 :
    stoppedRun 744 state744 4 = some state748 :=
  stoppedBatch%

theorem prefixTo748 :
    stoppedRun 736 initial 12 = some state748 :=
  stoppedRun_join (start:=736) (m:=8) (n:=4)
    prefixTo744 segment744To748

theorem segment748To752 :
    stoppedRun 748 state748 4 = some state752 :=
  stoppedBatch%

theorem prefixTo752 :
    stoppedRun 736 initial 16 = some state752 :=
  stoppedRun_join (start:=736) (m:=12) (n:=4)
    prefixTo748 segment748To752

theorem segment752To756 :
    stoppedRun 752 state752 4 = some state756 :=
  stoppedBatch%

theorem prefixTo756 :
    stoppedRun 736 initial 20 = some state756 :=
  stoppedRun_join (start:=736) (m:=16) (n:=4)
    prefixTo752 segment752To756

theorem segment756To760 :
    stoppedRun 756 state756 4 = some state760 :=
  stoppedBatch%

theorem prefixTo760 :
    stoppedRun 736 initial 24 = some state760 :=
  stoppedRun_join (start:=736) (m:=20) (n:=4)
    prefixTo756 segment756To760

theorem segment760To764 :
    stoppedRun 760 state760 4 = some state764 :=
  stoppedBatch%

theorem prefixTo764 :
    stoppedRun 736 initial 28 = some state764 :=
  stoppedRun_join (start:=736) (m:=24) (n:=4)
    prefixTo760 segment760To764

theorem segment764To768 :
    stoppedRun 764 state764 4 = some state768 :=
  stoppedBatch%

theorem prefixTo768 :
    stoppedRun 736 initial 32 = some state768 :=
  stoppedRun_join (start:=736) (m:=28) (n:=4)
    prefixTo764 segment764To768

theorem checked : stoppedRun 736 initial 32 = some terminal :=
  prefixTo768

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace736To768
