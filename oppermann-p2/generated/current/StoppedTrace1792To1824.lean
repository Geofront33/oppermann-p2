import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1792To1824

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1792 : State := ⟨⟨(packedColumn% "boundary-1792.bin" 0), (packedColumn% "boundary-1792.bin" 1)⟩, ⟨(packedColumn% "boundary-1792.bin" 2), (packedColumn% "boundary-1792.bin" 3)⟩, (packedColumn% "boundary-1792.bin" 4)⟩
def state1796 : State := ⟨⟨(packedColumn% "boundary-1796.bin" 0), (packedColumn% "boundary-1796.bin" 1)⟩, ⟨(packedColumn% "boundary-1796.bin" 2), (packedColumn% "boundary-1796.bin" 3)⟩, (packedColumn% "boundary-1796.bin" 4)⟩
def state1800 : State := ⟨⟨(packedColumn% "boundary-1800.bin" 0), (packedColumn% "boundary-1800.bin" 1)⟩, ⟨(packedColumn% "boundary-1800.bin" 2), (packedColumn% "boundary-1800.bin" 3)⟩, (packedColumn% "boundary-1800.bin" 4)⟩
def state1804 : State := ⟨⟨(packedColumn% "boundary-1804.bin" 0), (packedColumn% "boundary-1804.bin" 1)⟩, ⟨(packedColumn% "boundary-1804.bin" 2), (packedColumn% "boundary-1804.bin" 3)⟩, (packedColumn% "boundary-1804.bin" 4)⟩
def state1808 : State := ⟨⟨(packedColumn% "boundary-1808.bin" 0), (packedColumn% "boundary-1808.bin" 1)⟩, ⟨(packedColumn% "boundary-1808.bin" 2), (packedColumn% "boundary-1808.bin" 3)⟩, (packedColumn% "boundary-1808.bin" 4)⟩
def state1812 : State := ⟨⟨(packedColumn% "boundary-1812.bin" 0), (packedColumn% "boundary-1812.bin" 1)⟩, ⟨(packedColumn% "boundary-1812.bin" 2), (packedColumn% "boundary-1812.bin" 3)⟩, (packedColumn% "boundary-1812.bin" 4)⟩
def state1816 : State := ⟨⟨(packedColumn% "boundary-1816.bin" 0), (packedColumn% "boundary-1816.bin" 1)⟩, ⟨(packedColumn% "boundary-1816.bin" 2), (packedColumn% "boundary-1816.bin" 3)⟩, (packedColumn% "boundary-1816.bin" 4)⟩
def state1820 : State := ⟨⟨(packedColumn% "boundary-1820.bin" 0), (packedColumn% "boundary-1820.bin" 1)⟩, ⟨(packedColumn% "boundary-1820.bin" 2), (packedColumn% "boundary-1820.bin" 3)⟩, (packedColumn% "boundary-1820.bin" 4)⟩
def state1824 : State := ⟨⟨(packedColumn% "boundary-1824.bin" 0), (packedColumn% "boundary-1824.bin" 1)⟩, ⟨(packedColumn% "boundary-1824.bin" 2), (packedColumn% "boundary-1824.bin" 3)⟩, (packedColumn% "boundary-1824.bin" 4)⟩
def initial : State := state1792
def terminal : State := state1824

theorem segment1792To1796 :
    stoppedRun 1792 state1792 4 = some state1796 :=
  stoppedBatch%

theorem prefixTo1796 :
    stoppedRun 1792 initial 4 = some state1796 :=
  segment1792To1796

theorem segment1796To1800 :
    stoppedRun 1796 state1796 4 = some state1800 :=
  stoppedBatch%

theorem prefixTo1800 :
    stoppedRun 1792 initial 8 = some state1800 :=
  stoppedRun_join (start:=1792) (m:=4) (n:=4)
    prefixTo1796 segment1796To1800

theorem segment1800To1804 :
    stoppedRun 1800 state1800 4 = some state1804 :=
  stoppedBatch%

theorem prefixTo1804 :
    stoppedRun 1792 initial 12 = some state1804 :=
  stoppedRun_join (start:=1792) (m:=8) (n:=4)
    prefixTo1800 segment1800To1804

theorem segment1804To1808 :
    stoppedRun 1804 state1804 4 = some state1808 :=
  stoppedBatch%

theorem prefixTo1808 :
    stoppedRun 1792 initial 16 = some state1808 :=
  stoppedRun_join (start:=1792) (m:=12) (n:=4)
    prefixTo1804 segment1804To1808

theorem segment1808To1812 :
    stoppedRun 1808 state1808 4 = some state1812 :=
  stoppedBatch%

theorem prefixTo1812 :
    stoppedRun 1792 initial 20 = some state1812 :=
  stoppedRun_join (start:=1792) (m:=16) (n:=4)
    prefixTo1808 segment1808To1812

theorem segment1812To1816 :
    stoppedRun 1812 state1812 4 = some state1816 :=
  stoppedBatch%

theorem prefixTo1816 :
    stoppedRun 1792 initial 24 = some state1816 :=
  stoppedRun_join (start:=1792) (m:=20) (n:=4)
    prefixTo1812 segment1812To1816

theorem segment1816To1820 :
    stoppedRun 1816 state1816 4 = some state1820 :=
  stoppedBatch%

theorem prefixTo1820 :
    stoppedRun 1792 initial 28 = some state1820 :=
  stoppedRun_join (start:=1792) (m:=24) (n:=4)
    prefixTo1816 segment1816To1820

theorem segment1820To1824 :
    stoppedRun 1820 state1820 4 = some state1824 :=
  stoppedBatch%

theorem prefixTo1824 :
    stoppedRun 1792 initial 32 = some state1824 :=
  stoppedRun_join (start:=1792) (m:=28) (n:=4)
    prefixTo1820 segment1820To1824

theorem checked : stoppedRun 1792 initial 32 = some terminal :=
  prefixTo1824

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1792To1824
