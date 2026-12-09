import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1760To1792

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1760 : State := ⟨⟨(packedColumn% "boundary-1760.bin" 0), (packedColumn% "boundary-1760.bin" 1)⟩, ⟨(packedColumn% "boundary-1760.bin" 2), (packedColumn% "boundary-1760.bin" 3)⟩, (packedColumn% "boundary-1760.bin" 4)⟩
def state1764 : State := ⟨⟨(packedColumn% "boundary-1764.bin" 0), (packedColumn% "boundary-1764.bin" 1)⟩, ⟨(packedColumn% "boundary-1764.bin" 2), (packedColumn% "boundary-1764.bin" 3)⟩, (packedColumn% "boundary-1764.bin" 4)⟩
def state1768 : State := ⟨⟨(packedColumn% "boundary-1768.bin" 0), (packedColumn% "boundary-1768.bin" 1)⟩, ⟨(packedColumn% "boundary-1768.bin" 2), (packedColumn% "boundary-1768.bin" 3)⟩, (packedColumn% "boundary-1768.bin" 4)⟩
def state1772 : State := ⟨⟨(packedColumn% "boundary-1772.bin" 0), (packedColumn% "boundary-1772.bin" 1)⟩, ⟨(packedColumn% "boundary-1772.bin" 2), (packedColumn% "boundary-1772.bin" 3)⟩, (packedColumn% "boundary-1772.bin" 4)⟩
def state1776 : State := ⟨⟨(packedColumn% "boundary-1776.bin" 0), (packedColumn% "boundary-1776.bin" 1)⟩, ⟨(packedColumn% "boundary-1776.bin" 2), (packedColumn% "boundary-1776.bin" 3)⟩, (packedColumn% "boundary-1776.bin" 4)⟩
def state1780 : State := ⟨⟨(packedColumn% "boundary-1780.bin" 0), (packedColumn% "boundary-1780.bin" 1)⟩, ⟨(packedColumn% "boundary-1780.bin" 2), (packedColumn% "boundary-1780.bin" 3)⟩, (packedColumn% "boundary-1780.bin" 4)⟩
def state1784 : State := ⟨⟨(packedColumn% "boundary-1784.bin" 0), (packedColumn% "boundary-1784.bin" 1)⟩, ⟨(packedColumn% "boundary-1784.bin" 2), (packedColumn% "boundary-1784.bin" 3)⟩, (packedColumn% "boundary-1784.bin" 4)⟩
def state1788 : State := ⟨⟨(packedColumn% "boundary-1788.bin" 0), (packedColumn% "boundary-1788.bin" 1)⟩, ⟨(packedColumn% "boundary-1788.bin" 2), (packedColumn% "boundary-1788.bin" 3)⟩, (packedColumn% "boundary-1788.bin" 4)⟩
def state1792 : State := ⟨⟨(packedColumn% "boundary-1792.bin" 0), (packedColumn% "boundary-1792.bin" 1)⟩, ⟨(packedColumn% "boundary-1792.bin" 2), (packedColumn% "boundary-1792.bin" 3)⟩, (packedColumn% "boundary-1792.bin" 4)⟩
def initial : State := state1760
def terminal : State := state1792

theorem segment1760To1764 :
    stoppedRun 1760 state1760 4 = some state1764 :=
  stoppedBatch%

theorem prefixTo1764 :
    stoppedRun 1760 initial 4 = some state1764 :=
  segment1760To1764

theorem segment1764To1768 :
    stoppedRun 1764 state1764 4 = some state1768 :=
  stoppedBatch%

theorem prefixTo1768 :
    stoppedRun 1760 initial 8 = some state1768 :=
  stoppedRun_join (start:=1760) (m:=4) (n:=4)
    prefixTo1764 segment1764To1768

theorem segment1768To1772 :
    stoppedRun 1768 state1768 4 = some state1772 :=
  stoppedBatch%

theorem prefixTo1772 :
    stoppedRun 1760 initial 12 = some state1772 :=
  stoppedRun_join (start:=1760) (m:=8) (n:=4)
    prefixTo1768 segment1768To1772

theorem segment1772To1776 :
    stoppedRun 1772 state1772 4 = some state1776 :=
  stoppedBatch%

theorem prefixTo1776 :
    stoppedRun 1760 initial 16 = some state1776 :=
  stoppedRun_join (start:=1760) (m:=12) (n:=4)
    prefixTo1772 segment1772To1776

theorem segment1776To1780 :
    stoppedRun 1776 state1776 4 = some state1780 :=
  stoppedBatch%

theorem prefixTo1780 :
    stoppedRun 1760 initial 20 = some state1780 :=
  stoppedRun_join (start:=1760) (m:=16) (n:=4)
    prefixTo1776 segment1776To1780

theorem segment1780To1784 :
    stoppedRun 1780 state1780 4 = some state1784 :=
  stoppedBatch%

theorem prefixTo1784 :
    stoppedRun 1760 initial 24 = some state1784 :=
  stoppedRun_join (start:=1760) (m:=20) (n:=4)
    prefixTo1780 segment1780To1784

theorem segment1784To1788 :
    stoppedRun 1784 state1784 4 = some state1788 :=
  stoppedBatch%

theorem prefixTo1788 :
    stoppedRun 1760 initial 28 = some state1788 :=
  stoppedRun_join (start:=1760) (m:=24) (n:=4)
    prefixTo1784 segment1784To1788

theorem segment1788To1792 :
    stoppedRun 1788 state1788 4 = some state1792 :=
  stoppedBatch%

theorem prefixTo1792 :
    stoppedRun 1760 initial 32 = some state1792 :=
  stoppedRun_join (start:=1760) (m:=28) (n:=4)
    prefixTo1788 segment1788To1792

theorem checked : stoppedRun 1760 initial 32 = some terminal :=
  prefixTo1792

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1760To1792
