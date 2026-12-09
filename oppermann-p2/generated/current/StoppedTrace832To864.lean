import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace832To864

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state832 : State := ⟨⟨(packedColumn% "boundary-0832.bin" 0), (packedColumn% "boundary-0832.bin" 1)⟩, ⟨(packedColumn% "boundary-0832.bin" 2), (packedColumn% "boundary-0832.bin" 3)⟩, (packedColumn% "boundary-0832.bin" 4)⟩
def state836 : State := ⟨⟨(packedColumn% "boundary-0836.bin" 0), (packedColumn% "boundary-0836.bin" 1)⟩, ⟨(packedColumn% "boundary-0836.bin" 2), (packedColumn% "boundary-0836.bin" 3)⟩, (packedColumn% "boundary-0836.bin" 4)⟩
def state840 : State := ⟨⟨(packedColumn% "boundary-0840.bin" 0), (packedColumn% "boundary-0840.bin" 1)⟩, ⟨(packedColumn% "boundary-0840.bin" 2), (packedColumn% "boundary-0840.bin" 3)⟩, (packedColumn% "boundary-0840.bin" 4)⟩
def state844 : State := ⟨⟨(packedColumn% "boundary-0844.bin" 0), (packedColumn% "boundary-0844.bin" 1)⟩, ⟨(packedColumn% "boundary-0844.bin" 2), (packedColumn% "boundary-0844.bin" 3)⟩, (packedColumn% "boundary-0844.bin" 4)⟩
def state848 : State := ⟨⟨(packedColumn% "boundary-0848.bin" 0), (packedColumn% "boundary-0848.bin" 1)⟩, ⟨(packedColumn% "boundary-0848.bin" 2), (packedColumn% "boundary-0848.bin" 3)⟩, (packedColumn% "boundary-0848.bin" 4)⟩
def state852 : State := ⟨⟨(packedColumn% "boundary-0852.bin" 0), (packedColumn% "boundary-0852.bin" 1)⟩, ⟨(packedColumn% "boundary-0852.bin" 2), (packedColumn% "boundary-0852.bin" 3)⟩, (packedColumn% "boundary-0852.bin" 4)⟩
def state856 : State := ⟨⟨(packedColumn% "boundary-0856.bin" 0), (packedColumn% "boundary-0856.bin" 1)⟩, ⟨(packedColumn% "boundary-0856.bin" 2), (packedColumn% "boundary-0856.bin" 3)⟩, (packedColumn% "boundary-0856.bin" 4)⟩
def state860 : State := ⟨⟨(packedColumn% "boundary-0860.bin" 0), (packedColumn% "boundary-0860.bin" 1)⟩, ⟨(packedColumn% "boundary-0860.bin" 2), (packedColumn% "boundary-0860.bin" 3)⟩, (packedColumn% "boundary-0860.bin" 4)⟩
def state864 : State := ⟨⟨(packedColumn% "boundary-0864.bin" 0), (packedColumn% "boundary-0864.bin" 1)⟩, ⟨(packedColumn% "boundary-0864.bin" 2), (packedColumn% "boundary-0864.bin" 3)⟩, (packedColumn% "boundary-0864.bin" 4)⟩
def initial : State := state832
def terminal : State := state864

theorem segment832To836 :
    stoppedRun 832 state832 4 = some state836 :=
  stoppedBatch%

theorem prefixTo836 :
    stoppedRun 832 initial 4 = some state836 :=
  segment832To836

theorem segment836To840 :
    stoppedRun 836 state836 4 = some state840 :=
  stoppedBatch%

theorem prefixTo840 :
    stoppedRun 832 initial 8 = some state840 :=
  stoppedRun_join (start:=832) (m:=4) (n:=4)
    prefixTo836 segment836To840

theorem segment840To844 :
    stoppedRun 840 state840 4 = some state844 :=
  stoppedBatch%

theorem prefixTo844 :
    stoppedRun 832 initial 12 = some state844 :=
  stoppedRun_join (start:=832) (m:=8) (n:=4)
    prefixTo840 segment840To844

theorem segment844To848 :
    stoppedRun 844 state844 4 = some state848 :=
  stoppedBatch%

theorem prefixTo848 :
    stoppedRun 832 initial 16 = some state848 :=
  stoppedRun_join (start:=832) (m:=12) (n:=4)
    prefixTo844 segment844To848

theorem segment848To852 :
    stoppedRun 848 state848 4 = some state852 :=
  stoppedBatch%

theorem prefixTo852 :
    stoppedRun 832 initial 20 = some state852 :=
  stoppedRun_join (start:=832) (m:=16) (n:=4)
    prefixTo848 segment848To852

theorem segment852To856 :
    stoppedRun 852 state852 4 = some state856 :=
  stoppedBatch%

theorem prefixTo856 :
    stoppedRun 832 initial 24 = some state856 :=
  stoppedRun_join (start:=832) (m:=20) (n:=4)
    prefixTo852 segment852To856

theorem segment856To860 :
    stoppedRun 856 state856 4 = some state860 :=
  stoppedBatch%

theorem prefixTo860 :
    stoppedRun 832 initial 28 = some state860 :=
  stoppedRun_join (start:=832) (m:=24) (n:=4)
    prefixTo856 segment856To860

theorem segment860To864 :
    stoppedRun 860 state860 4 = some state864 :=
  stoppedBatch%

theorem prefixTo864 :
    stoppedRun 832 initial 32 = some state864 :=
  stoppedRun_join (start:=832) (m:=28) (n:=4)
    prefixTo860 segment860To864

theorem checked : stoppedRun 832 initial 32 = some terminal :=
  prefixTo864

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace832To864
