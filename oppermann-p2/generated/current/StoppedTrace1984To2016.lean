import WordCertificate
import StoppedBatchCheck

namespace OppermannP2.CoupledLattice.Packed.Trace1984To2016

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def laneCount : Nat := 1065
def state1984 : State := ⟨⟨(packedColumn% "boundary-1984.bin" 0), (packedColumn% "boundary-1984.bin" 1)⟩, ⟨(packedColumn% "boundary-1984.bin" 2), (packedColumn% "boundary-1984.bin" 3)⟩, (packedColumn% "boundary-1984.bin" 4)⟩
def state1988 : State := ⟨⟨(packedColumn% "boundary-1988.bin" 0), (packedColumn% "boundary-1988.bin" 1)⟩, ⟨(packedColumn% "boundary-1988.bin" 2), (packedColumn% "boundary-1988.bin" 3)⟩, (packedColumn% "boundary-1988.bin" 4)⟩
def state1992 : State := ⟨⟨(packedColumn% "boundary-1992.bin" 0), (packedColumn% "boundary-1992.bin" 1)⟩, ⟨(packedColumn% "boundary-1992.bin" 2), (packedColumn% "boundary-1992.bin" 3)⟩, (packedColumn% "boundary-1992.bin" 4)⟩
def state1996 : State := ⟨⟨(packedColumn% "boundary-1996.bin" 0), (packedColumn% "boundary-1996.bin" 1)⟩, ⟨(packedColumn% "boundary-1996.bin" 2), (packedColumn% "boundary-1996.bin" 3)⟩, (packedColumn% "boundary-1996.bin" 4)⟩
def state2000 : State := ⟨⟨(packedColumn% "boundary-2000.bin" 0), (packedColumn% "boundary-2000.bin" 1)⟩, ⟨(packedColumn% "boundary-2000.bin" 2), (packedColumn% "boundary-2000.bin" 3)⟩, (packedColumn% "boundary-2000.bin" 4)⟩
def state2004 : State := ⟨⟨(packedColumn% "boundary-2004.bin" 0), (packedColumn% "boundary-2004.bin" 1)⟩, ⟨(packedColumn% "boundary-2004.bin" 2), (packedColumn% "boundary-2004.bin" 3)⟩, (packedColumn% "boundary-2004.bin" 4)⟩
def state2008 : State := ⟨⟨(packedColumn% "boundary-2008.bin" 0), (packedColumn% "boundary-2008.bin" 1)⟩, ⟨(packedColumn% "boundary-2008.bin" 2), (packedColumn% "boundary-2008.bin" 3)⟩, (packedColumn% "boundary-2008.bin" 4)⟩
def state2012 : State := ⟨⟨(packedColumn% "boundary-2012.bin" 0), (packedColumn% "boundary-2012.bin" 1)⟩, ⟨(packedColumn% "boundary-2012.bin" 2), (packedColumn% "boundary-2012.bin" 3)⟩, (packedColumn% "boundary-2012.bin" 4)⟩
def state2016 : State := ⟨⟨(packedColumn% "boundary-2016.bin" 0), (packedColumn% "boundary-2016.bin" 1)⟩, ⟨(packedColumn% "boundary-2016.bin" 2), (packedColumn% "boundary-2016.bin" 3)⟩, (packedColumn% "boundary-2016.bin" 4)⟩
def initial : State := state1984
def terminal : State := state2016

theorem segment1984To1988 :
    stoppedRun 1984 state1984 4 = some state1988 :=
  stoppedBatch%

theorem prefixTo1988 :
    stoppedRun 1984 initial 4 = some state1988 :=
  segment1984To1988

theorem segment1988To1992 :
    stoppedRun 1988 state1988 4 = some state1992 :=
  stoppedBatch%

theorem prefixTo1992 :
    stoppedRun 1984 initial 8 = some state1992 :=
  stoppedRun_join (start:=1984) (m:=4) (n:=4)
    prefixTo1988 segment1988To1992

theorem segment1992To1996 :
    stoppedRun 1992 state1992 4 = some state1996 :=
  stoppedBatch%

theorem prefixTo1996 :
    stoppedRun 1984 initial 12 = some state1996 :=
  stoppedRun_join (start:=1984) (m:=8) (n:=4)
    prefixTo1992 segment1992To1996

theorem segment1996To2000 :
    stoppedRun 1996 state1996 4 = some state2000 :=
  stoppedBatch%

theorem prefixTo2000 :
    stoppedRun 1984 initial 16 = some state2000 :=
  stoppedRun_join (start:=1984) (m:=12) (n:=4)
    prefixTo1996 segment1996To2000

theorem segment2000To2004 :
    stoppedRun 2000 state2000 4 = some state2004 :=
  stoppedBatch%

theorem prefixTo2004 :
    stoppedRun 1984 initial 20 = some state2004 :=
  stoppedRun_join (start:=1984) (m:=16) (n:=4)
    prefixTo2000 segment2000To2004

theorem segment2004To2008 :
    stoppedRun 2004 state2004 4 = some state2008 :=
  stoppedBatch%

theorem prefixTo2008 :
    stoppedRun 1984 initial 24 = some state2008 :=
  stoppedRun_join (start:=1984) (m:=20) (n:=4)
    prefixTo2004 segment2004To2008

theorem segment2008To2012 :
    stoppedRun 2008 state2008 4 = some state2012 :=
  stoppedBatch%

theorem prefixTo2012 :
    stoppedRun 1984 initial 28 = some state2012 :=
  stoppedRun_join (start:=1984) (m:=24) (n:=4)
    prefixTo2008 segment2008To2012

theorem segment2012To2016 :
    stoppedRun 2012 state2012 4 = some state2016 :=
  stoppedBatch%

theorem prefixTo2016 :
    stoppedRun 1984 initial 32 = some state2016 :=
  stoppedRun_join (start:=1984) (m:=28) (n:=4)
    prefixTo2012 segment2012To2016

theorem checked : stoppedRun 1984 initial 32 = some terminal :=
  prefixTo2016

#print axioms checked
end OppermannP2.CoupledLattice.Packed.Trace1984To2016
