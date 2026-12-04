import OppermannP2.HalfGreavesSubpacketBound
import OppermannP2.HalfGreavesDescriptor4096

/-! One genuine cached column of row 37 checks both refined fee widths. -/

namespace OppermannP2.HalfGreaves.SubpacketBound.Row37Pilot

open DescriptorCache (descriptors4096 descriptors4096_verified)

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def row : FullExact.Row := ⟨11648, 11776, 12, 40⟩

def profile : CachedProfile.Profile 1 where
  row := fun _ => row
  bits := 12
  valid := fun _ => ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
  commonBits := fun _ => rfl
  span := fun _ => rfl

def bounds8 : Bounds 1 :=
  let fees : Array ℕ := #[185578083524, 185232440897, 184960053207, 184753367728]
  fun _ _ s => fees[s]?.getD 0

def bounds16 : Bounds 1 :=
  let fees : Array ℕ := #[185578083524, 184960053207]
  fun _ _ s => fees[s]?.getD 0

theorem column44_width8 : checkColumn profile descriptors4096 .eight bounds8 44 = true := by
  decide +kernel

theorem column44_width16 : checkColumn profile descriptors4096 .sixteen bounds16 44 = true := by
  decide +kernel

theorem column44_width8_readout {q : CachedProfile.Request 1} (member : q ∈ CachedProfile.column profile 44) :
    ∃ out, FullExact.packedRun (profile.row q.row) q.packet = some out ∧
      checkAt .eight (profile.row q.row) q.packet (bounds8 q.row q.packet) out = true :=
  column_sound descriptors4096_verified column44_width8 member

end OppermannP2.HalfGreaves.SubpacketBound.Row37Pilot
