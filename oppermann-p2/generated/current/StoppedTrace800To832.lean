import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace800To832

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state800 : State := ⟨⟨(packedColumn% "boundary-0800.bin" 0), (packedColumn% "boundary-0800.bin" 1)⟩, ⟨(packedColumn% "boundary-0800.bin" 2), (packedColumn% "boundary-0800.bin" 3)⟩, (packedColumn% "boundary-0800.bin" 4)⟩
def state804 : State := ⟨⟨(packedColumn% "boundary-0804.bin" 0), (packedColumn% "boundary-0804.bin" 1)⟩, ⟨(packedColumn% "boundary-0804.bin" 2), (packedColumn% "boundary-0804.bin" 3)⟩, (packedColumn% "boundary-0804.bin" 4)⟩
def state808 : State := ⟨⟨(packedColumn% "boundary-0808.bin" 0), (packedColumn% "boundary-0808.bin" 1)⟩, ⟨(packedColumn% "boundary-0808.bin" 2), (packedColumn% "boundary-0808.bin" 3)⟩, (packedColumn% "boundary-0808.bin" 4)⟩
def state812 : State := ⟨⟨(packedColumn% "boundary-0812.bin" 0), (packedColumn% "boundary-0812.bin" 1)⟩, ⟨(packedColumn% "boundary-0812.bin" 2), (packedColumn% "boundary-0812.bin" 3)⟩, (packedColumn% "boundary-0812.bin" 4)⟩
def state816 : State := ⟨⟨(packedColumn% "boundary-0816.bin" 0), (packedColumn% "boundary-0816.bin" 1)⟩, ⟨(packedColumn% "boundary-0816.bin" 2), (packedColumn% "boundary-0816.bin" 3)⟩, (packedColumn% "boundary-0816.bin" 4)⟩
def state820 : State := ⟨⟨(packedColumn% "boundary-0820.bin" 0), (packedColumn% "boundary-0820.bin" 1)⟩, ⟨(packedColumn% "boundary-0820.bin" 2), (packedColumn% "boundary-0820.bin" 3)⟩, (packedColumn% "boundary-0820.bin" 4)⟩
def state824 : State := ⟨⟨(packedColumn% "boundary-0824.bin" 0), (packedColumn% "boundary-0824.bin" 1)⟩, ⟨(packedColumn% "boundary-0824.bin" 2), (packedColumn% "boundary-0824.bin" 3)⟩, (packedColumn% "boundary-0824.bin" 4)⟩
def state828 : State := ⟨⟨(packedColumn% "boundary-0828.bin" 0), (packedColumn% "boundary-0828.bin" 1)⟩, ⟨(packedColumn% "boundary-0828.bin" 2), (packedColumn% "boundary-0828.bin" 3)⟩, (packedColumn% "boundary-0828.bin" 4)⟩
def state832 : State := ⟨⟨(packedColumn% "boundary-0832.bin" 0), (packedColumn% "boundary-0832.bin" 1)⟩, ⟨(packedColumn% "boundary-0832.bin" 2), (packedColumn% "boundary-0832.bin" 3)⟩, (packedColumn% "boundary-0832.bin" 4)⟩
def initial : State := state800
def terminal : State := state832

theorem segment800To804 :
    stoppedRun 800 state800 4 = some state804 :=
  stoppedBatch%

theorem prefixTo804 :
    stoppedRun 800 initial 4 = some state804 :=
  segment800To804

theorem segment804To808 :
    stoppedRun 804 state804 4 = some state808 :=
  stoppedBatch%

theorem prefixTo808 :
    stoppedRun 800 initial 8 = some state808 :=
  stoppedRun_join (start:=800) (m:=4) (n:=4)
    prefixTo804 segment804To808

theorem segment808To812 :
    stoppedRun 808 state808 4 = some state812 :=
  stoppedBatch%

theorem prefixTo812 :
    stoppedRun 800 initial 12 = some state812 :=
  stoppedRun_join (start:=800) (m:=8) (n:=4)
    prefixTo808 segment808To812

theorem segment812To816 :
    stoppedRun 812 state812 4 = some state816 :=
  stoppedBatch%

theorem prefixTo816 :
    stoppedRun 800 initial 16 = some state816 :=
  stoppedRun_join (start:=800) (m:=12) (n:=4)
    prefixTo812 segment812To816

theorem segment816To820 :
    stoppedRun 816 state816 4 = some state820 :=
  stoppedBatch%

theorem prefixTo820 :
    stoppedRun 800 initial 20 = some state820 :=
  stoppedRun_join (start:=800) (m:=16) (n:=4)
    prefixTo816 segment816To820

theorem segment820To824 :
    stoppedRun 820 state820 4 = some state824 :=
  stoppedBatch%

theorem prefixTo824 :
    stoppedRun 800 initial 24 = some state824 :=
  stoppedRun_join (start:=800) (m:=20) (n:=4)
    prefixTo820 segment820To824

theorem segment824To828 :
    stoppedRun 824 state824 4 = some state828 :=
  stoppedBatch%

theorem prefixTo828 :
    stoppedRun 800 initial 28 = some state828 :=
  stoppedRun_join (start:=800) (m:=24) (n:=4)
    prefixTo824 segment824To828

theorem segment828To832 :
    stoppedRun 828 state828 4 = some state832 :=
  stoppedBatch%

theorem prefixTo832 :
    stoppedRun 800 initial 32 = some state832 :=
  stoppedRun_join (start:=800) (m:=28) (n:=4)
    prefixTo828 segment828To832

theorem checked : stoppedRun 800 initial 32 = some terminal :=
  prefixTo832

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace800To832
