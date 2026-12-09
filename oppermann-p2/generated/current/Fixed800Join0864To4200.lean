import Fixed800State0864
import Fixed800Lane0864End1136
import Fixed800Lane1136End1416
import Fixed800Lane1416End1696
import Fixed800Lane1696End1976
import Fixed800Lane1976End2248
import Fixed800Lane2248End2528
import Fixed800Lane2528End2808
import Fixed800Lane2808End3088
import Fixed800Lane3088End3360
import Fixed800Lane3360End3640
import Fixed800Lane3640End3920
import Fixed800Lane3920End4200

open OppermannP2.FiniteFeeChord.Zero800 (reference lastLattice)
open OppermannP2.FiniteFeeChord.Zero800.Fixed (quoteAudit800)
open OppermannP2.CoupledLattice.Packed.Extended (State auditedRun auditedRun_join seedState)

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 20000000
set_option Elab.async false

namespace Fixed800Join0864To4200

theorem through1136 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 1136 = some Fixed800Lane0864End1136.state := by
  have boundaryState : Fixed800State0864.state = Fixed800Anchor0864.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 864 Fixed800State0864.state 272 =
      some Fixed800Lane0864End1136.state := boundaryState.symm ▸ Fixed800Lane0864End1136.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 864 272
    Fixed800State0000.state Fixed800State0864.state Fixed800Lane0864End1136.state Fixed800State0864.checked next

theorem through1416 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 1416 = some Fixed800Lane1136End1416.state := by
  have boundaryState : Fixed800Lane0864End1136.state = Fixed800Anchor1136.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 1136 Fixed800Lane0864End1136.state 280 =
      some Fixed800Lane1136End1416.state := boundaryState.symm ▸ Fixed800Lane1136End1416.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 1136 280
    Fixed800State0000.state Fixed800Lane0864End1136.state Fixed800Lane1136End1416.state through1136 next

theorem through1696 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 1696 = some Fixed800Lane1416End1696.state := by
  have boundaryState : Fixed800Lane1136End1416.state = Fixed800Anchor1416.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 1416 Fixed800Lane1136End1416.state 280 =
      some Fixed800Lane1416End1696.state := boundaryState.symm ▸ Fixed800Lane1416End1696.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 1416 280
    Fixed800State0000.state Fixed800Lane1136End1416.state Fixed800Lane1416End1696.state through1416 next

theorem through1976 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 1976 = some Fixed800Lane1696End1976.state := by
  have boundaryState : Fixed800Lane1416End1696.state = Fixed800Anchor1696.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 1696 Fixed800Lane1416End1696.state 280 =
      some Fixed800Lane1696End1976.state := boundaryState.symm ▸ Fixed800Lane1696End1976.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 1696 280
    Fixed800State0000.state Fixed800Lane1416End1696.state Fixed800Lane1696End1976.state through1696 next

theorem through2248 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 2248 = some Fixed800Lane1976End2248.state := by
  have boundaryState : Fixed800Lane1696End1976.state = Fixed800Anchor1976.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 1976 Fixed800Lane1696End1976.state 272 =
      some Fixed800Lane1976End2248.state := boundaryState.symm ▸ Fixed800Lane1976End2248.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 1976 272
    Fixed800State0000.state Fixed800Lane1696End1976.state Fixed800Lane1976End2248.state through1976 next

theorem through2528 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 2528 = some Fixed800Lane2248End2528.state := by
  have boundaryState : Fixed800Lane1976End2248.state = Fixed800Anchor2248.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 2248 Fixed800Lane1976End2248.state 280 =
      some Fixed800Lane2248End2528.state := boundaryState.symm ▸ Fixed800Lane2248End2528.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 2248 280
    Fixed800State0000.state Fixed800Lane1976End2248.state Fixed800Lane2248End2528.state through2248 next

theorem through2808 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 2808 = some Fixed800Lane2528End2808.state := by
  have boundaryState : Fixed800Lane2248End2528.state = Fixed800Anchor2528.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 2528 Fixed800Lane2248End2528.state 280 =
      some Fixed800Lane2528End2808.state := boundaryState.symm ▸ Fixed800Lane2528End2808.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 2528 280
    Fixed800State0000.state Fixed800Lane2248End2528.state Fixed800Lane2528End2808.state through2528 next

theorem through3088 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 3088 = some Fixed800Lane2808End3088.state := by
  have boundaryState : Fixed800Lane2528End2808.state = Fixed800Anchor2808.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 2808 Fixed800Lane2528End2808.state 280 =
      some Fixed800Lane2808End3088.state := boundaryState.symm ▸ Fixed800Lane2808End3088.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 2808 280
    Fixed800State0000.state Fixed800Lane2528End2808.state Fixed800Lane2808End3088.state through2808 next

theorem through3360 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 3360 = some Fixed800Lane3088End3360.state := by
  have boundaryState : Fixed800Lane2808End3088.state = Fixed800Anchor3088.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 3088 Fixed800Lane2808End3088.state 272 =
      some Fixed800Lane3088End3360.state := boundaryState.symm ▸ Fixed800Lane3088End3360.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 3088 272
    Fixed800State0000.state Fixed800Lane2808End3088.state Fixed800Lane3088End3360.state through3088 next

theorem through3640 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 3640 = some Fixed800Lane3360End3640.state := by
  have boundaryState : Fixed800Lane3088End3360.state = Fixed800Anchor3360.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 3360 Fixed800Lane3088End3360.state 280 =
      some Fixed800Lane3360End3640.state := boundaryState.symm ▸ Fixed800Lane3360End3640.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 3360 280
    Fixed800State0000.state Fixed800Lane3088End3360.state Fixed800Lane3360End3640.state through3360 next

theorem through3920 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 3920 = some Fixed800Lane3640End3920.state := by
  have boundaryState : Fixed800Lane3360End3640.state = Fixed800Anchor3640.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 3640 Fixed800Lane3360End3640.state 280 =
      some Fixed800Lane3640End3920.state := boundaryState.symm ▸ Fixed800Lane3640End3920.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 3640 280
    Fixed800State0000.state Fixed800Lane3360End3640.state Fixed800Lane3640End3920.state through3640 next

theorem through4200 :
    auditedRun quoteAudit800 reference lastLattice 0 0 Fixed800State0000.state 4200 = some Fixed800Lane3920End4200.state := by
  have boundaryState : Fixed800Lane3640End3920.state = Fixed800Anchor3920.state := rfl
  have next : auditedRun quoteAudit800 reference lastLattice 0 3920 Fixed800Lane3640End3920.state 280 =
      some Fixed800Lane3920End4200.state := boundaryState.symm ▸ Fixed800Lane3920End4200.checked
  exact @auditedRun_join quoteAudit800 reference lastLattice 0 0 3920 280
    Fixed800State0000.state Fixed800Lane3640End3920.state Fixed800Lane3920End4200.state through3920 next

end Fixed800Join0864To4200
