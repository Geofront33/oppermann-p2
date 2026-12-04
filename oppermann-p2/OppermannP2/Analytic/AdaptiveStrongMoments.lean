import OppermannP2.Analytic.AdaptiveStrongMomentChecks1
import OppermannP2.Analytic.AdaptiveStrongMomentChecks2
import OppermannP2.Analytic.AdaptiveStrongMomentChecks3
import OppermannP2.Analytic.AdaptiveStrongMomentChecks4
import OppermannP2.Analytic.AdaptiveStrongMomentChecks5
import OppermannP2.Analytic.AdaptiveStrongMomentChecks6
import OppermannP2.Analytic.AdaptiveStrongMomentChecks7
import OppermannP2.Analytic.AdaptiveStrongMomentChecks8

/-! Finite moment readout and a computationally cheap replacement
for filtered prime enumeration in the profile replay. -/
namespace OppermannP2.AdaptiveStrongMoments

open AdaptiveFiniteMoments AdaptiveSmallMoments

def table : Array ℕ := #[
  37989539911, 71223931222, 154379902805, 277546120041,
  580509486051, 1112447664612, 2014881306047, 4446772740037,
  7840635877297, 16578162767051, 32325739651512, 61291125799930,
  125773441074567, 232989749647160, 484429792555184, 937851052849249,
  1808687238837813, 3663215798799984, 6976265644292793, 13865918977748004,
  27413855940153080, 53623628424408502, 106162535995714982, 207329440902384512,
  414615344312945563, 810405712294205949, 1587993688085148837, 3158999868488191768,
  6259598361436247934, 12151443550792529478, 24157120790827816013, 47349503006471624302,
  93459192743717672261, 185495054398934796870, 365718848290557030329, 722556442368383722866,
  1423782048508326656203, 2807260632061716406984, 5562693597328391822730, 10925832737622809593080,
  21642392250517827586690, 42803903676908315226626, 84191255802115184436807, 167196148543304633990317,
  329253338034986516327876, 652558774352197935698255, 1287028318646923829689418, 2552132295464453910782865
]

def proposal (v : ℕ) : ℕ := table[v-41]?.getD 0

private theorem proposal_checked {v : ℕ} (lo : 41 ≤ v) (hi : v ≤ 88) :
    bitmapFiniteMoment v true = proposal v := by
  interval_cases v
  · exact strong41
  · exact strong42
  · exact strong43
  · exact strong44
  · exact strong45
  · exact strong46
  · exact strong47
  · exact strong48
  · exact strong49
  · exact strong50
  · exact strong51
  · exact strong52
  · exact strong53
  · exact strong54
  · exact strong55
  · exact strong56
  · exact strong57
  · exact strong58
  · exact strong59
  · exact strong60
  · exact strong61
  · exact strong62
  · exact strong63
  · exact strong64
  · exact strong65
  · exact strong66
  · exact strong67
  · exact strong68
  · exact strong69
  · exact strong70
  · exact strong71
  · exact strong72
  · exact strong73
  · exact strong74
  · exact strong75
  · exact strong76
  · exact strong77
  · exact strong78
  · exact strong79
  · exact strong80
  · exact strong81
  · exact strong82
  · exact strong83
  · exact strong84
  · exact strong85
  · exact strong86
  · exact strong87
  · exact strong88

/-- Full-deficit mass word with exact certified finite moments. -/
def fastMass (v : ℕ) : ℕ :=
  if 40 < v ∧ v ≤ 88 then finiteWord v true (proposal v) else archiveMass v true

theorem fastMass_eq (v : ℕ) : fastMass v = archiveMass v true := by
  unfold fastMass
  split_ifs with hit
  · exact (archiveMass_eq_of_bitmap hit.1 hit.2 true (proposal_checked (by omega) hit.2)).symm
  · rfl

end OppermannP2.AdaptiveStrongMoments
