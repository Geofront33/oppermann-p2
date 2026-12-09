import Fixed800Lane3088End3168

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3088End3176

def state : State := ⟨⟨sharedWord% "Fixed800State3176-hard-up.bin", sharedWord% "Fixed800State3176-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3176-mark-up.bin", sharedWord% "Fixed800State3176-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3176-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3168 Fixed800Lane3088End3168.state 8 = some state :=
  packedCheck% "extended groups 3168–3176 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3088 Fixed800Anchor3088.state 88 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3088 80 8 Fixed800Anchor3088.state Fixed800Lane3088End3168.state state Fixed800Lane3088End3168.checked batch

end Fixed800Lane3088End3176
