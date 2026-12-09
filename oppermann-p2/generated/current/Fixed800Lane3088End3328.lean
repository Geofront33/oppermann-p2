import Fixed800Lane3088End3320

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Lane3088End3328

def state : State := ⟨⟨sharedWord% "Fixed800State3328-hard-up.bin", sharedWord% "Fixed800State3328-hard-neg.bin"⟩,
  ⟨sharedWord% "Fixed800State3328-mark-up.bin", sharedWord% "Fixed800State3328-mark-neg.bin"⟩,
  sharedWord% "Fixed800State3328-carry.bin"⟩

theorem batch :
    auditedRun quoteAudit800 reference lastLattice 0 3320 Fixed800Lane3088End3320.state 8 = some state :=
  packedCheck% "extended groups 3320–3328 and their shared quotes"

theorem checked :
    auditedRun quoteAudit800 reference lastLattice 0 3088 Fixed800Anchor3088.state 240 = some state :=
  @auditedRun_join quoteAudit800 reference lastLattice 0
    3088 232 8 Fixed800Anchor3088.state Fixed800Lane3088End3320.state state Fixed800Lane3088End3320.checked batch

end Fixed800Lane3088End3328
