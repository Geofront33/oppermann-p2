import OppermannP2.Analytic.AdaptiveD9SharedMark2335Through2347.Prices
import OppermannP2.Analytic.AdaptiveD9BandAxes

namespace OppermannP2.AdaptiveD9SharedMark2335Through2347

open Finset AdaptiveD9BandAxes

set_option Elab.async false
set_option maxHeartbeats 0

def firstPhysicalHeight (p : Fin 2) : Fin 12 := lift p (first (by decide) p)
def lastPhysicalHeight (p : Fin 2) : Fin 12 := lift p (last (by decide) p)

def firstMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 218649865814 else 217548955572
def lastMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 236418210504 else 235257569312

private noncomputable def physicalMarkPart (k : Fin 12) (start count : ℕ) : ℕ :=
  ∑ i∈Ico start (start+count), FineD9.markedBitWords (tables k 239) 0 239 (trim k) i

private theorem physicalMarkPart_split (k : Fin 12) (start left right : ℕ) :
    physicalMarkPart k start (left+right) =
      physicalMarkPart k start left+physicalMarkPart k (start+left) right := by
  unfold physicalMarkPart
  simpa only [Nat.add_assoc] using
    (sum_Ico_consecutive (fun i => FineD9.markedBitWords (tables k 239) 0 239 (trim k) i)
      (Nat.le_add_right start left) (Nat.le_add_right (start+left) right)).symm

private theorem markAt0Part263 :
    physicalMarkPart (⟨0,by decide⟩:Fin 12) 263 4 = 60073182891 := by decide +kernel

private theorem markAt0Part267 :
    physicalMarkPart (⟨0,by decide⟩:Fin 12) 267 4 = 53676771678 := by decide +kernel

private theorem markAt0Part271 :
    physicalMarkPart (⟨0,by decide⟩:Fin 12) 271 4 = 45692601056 := by decide +kernel

private theorem markAt0Part275 :
    physicalMarkPart (⟨0,by decide⟩:Fin 12) 275 4 = 35505733319 := by decide +kernel

private theorem markAt0Part279 :
    physicalMarkPart (⟨0,by decide⟩:Fin 12) 279 4 = 21080526178 := by decide +kernel

private theorem markAt0Part283 :
    physicalMarkPart (⟨0,by decide⟩:Fin 12) 283 2 = 2621050692 := by decide +kernel

private theorem markAt0Sound :
    (∑ i∈Icc 263 ((trim (⟨0,by decide⟩:Fin 12)-1)/4),
      FineD9.markedBitWords (tables (⟨0,by decide⟩:Fin 12) 239) 0 239 (trim (⟨0,by decide⟩:Fin 12)) i) ≤
      218649865814 := by
  rw [show Icc 263 ((trim (⟨0,by decide⟩:Fin 12)-1)/4)=Ico 263 (263+22) by decide +kernel]
  change physicalMarkPart (⟨0,by decide⟩:Fin 12) 263 22 ≤ _
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 12) 263 4 18]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 12) 267 4 14]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 12) 271 4 10]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 12) 275 4 6]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 12) 279 4 2]
  rw [markAt0Part263,markAt0Part267,markAt0Part271,markAt0Part275,markAt0Part279,markAt0Part283]

private theorem markAt1Part263 :
    physicalMarkPart (⟨1,by decide⟩:Fin 12) 263 4 = 59845965883 := by decide +kernel

private theorem markAt1Part267 :
    physicalMarkPart (⟨1,by decide⟩:Fin 12) 267 4 = 53446847564 := by decide +kernel

private theorem markAt1Part271 :
    physicalMarkPart (⟨1,by decide⟩:Fin 12) 271 4 = 45465210747 := by decide +kernel

private theorem markAt1Part275 :
    physicalMarkPart (⟨1,by decide⟩:Fin 12) 275 4 = 35280598104 := by decide +kernel

private theorem markAt1Part279 :
    physicalMarkPart (⟨1,by decide⟩:Fin 12) 279 4 = 20910943463 := by decide +kernel

private theorem markAt1Part283 :
    physicalMarkPart (⟨1,by decide⟩:Fin 12) 283 2 = 2599389811 := by decide +kernel

private theorem markAt1Sound :
    (∑ i∈Icc 263 ((trim (⟨1,by decide⟩:Fin 12)-1)/4),
      FineD9.markedBitWords (tables (⟨1,by decide⟩:Fin 12) 239) 0 239 (trim (⟨1,by decide⟩:Fin 12)) i) ≤
      217548955572 := by
  rw [show Icc 263 ((trim (⟨1,by decide⟩:Fin 12)-1)/4)=Ico 263 (263+22) by decide +kernel]
  change physicalMarkPart (⟨1,by decide⟩:Fin 12) 263 22 ≤ _
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 12) 263 4 18]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 12) 267 4 14]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 12) 271 4 10]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 12) 275 4 6]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 12) 279 4 2]
  rw [markAt1Part263,markAt1Part267,markAt1Part271,markAt1Part275,markAt1Part279,markAt1Part283]

private theorem markAt10Part263 :
    physicalMarkPart (⟨10,by decide⟩:Fin 12) 263 4 = 61273204814 := by decide +kernel

private theorem markAt10Part267 :
    physicalMarkPart (⟨10,by decide⟩:Fin 12) 267 4 = 55313373293 := by decide +kernel

private theorem markAt10Part271 :
    physicalMarkPart (⟨10,by decide⟩:Fin 12) 271 4 = 47963074185 := by decide +kernel

private theorem markAt10Part275 :
    physicalMarkPart (⟨10,by decide⟩:Fin 12) 275 4 = 38635495883 := by decide +kernel

private theorem markAt10Part279 :
    physicalMarkPart (⟨10,by decide⟩:Fin 12) 279 4 = 26047743537 := by decide +kernel

private theorem markAt10Part283 :
    physicalMarkPart (⟨10,by decide⟩:Fin 12) 283 3 = 7185318792 := by decide +kernel

private theorem markAt10Sound :
    (∑ i∈Icc 263 ((trim (⟨10,by decide⟩:Fin 12)-1)/4),
      FineD9.markedBitWords (tables (⟨10,by decide⟩:Fin 12) 239) 0 239 (trim (⟨10,by decide⟩:Fin 12)) i) ≤
      236418210504 := by
  rw [show Icc 263 ((trim (⟨10,by decide⟩:Fin 12)-1)/4)=Ico 263 (263+23) by decide +kernel]
  change physicalMarkPart (⟨10,by decide⟩:Fin 12) 263 23 ≤ _
  rw [physicalMarkPart_split (⟨10,by decide⟩:Fin 12) 263 4 19]
  rw [physicalMarkPart_split (⟨10,by decide⟩:Fin 12) 267 4 15]
  rw [physicalMarkPart_split (⟨10,by decide⟩:Fin 12) 271 4 11]
  rw [physicalMarkPart_split (⟨10,by decide⟩:Fin 12) 275 4 7]
  rw [physicalMarkPart_split (⟨10,by decide⟩:Fin 12) 279 4 3]
  rw [markAt10Part263,markAt10Part267,markAt10Part271,markAt10Part275,markAt10Part279,markAt10Part283]

private theorem markAt11Part263 :
    physicalMarkPart (⟨11,by decide⟩:Fin 12) 263 4 = 61049088516 := by decide +kernel

private theorem markAt11Part267 :
    physicalMarkPart (⟨11,by decide⟩:Fin 12) 267 4 = 55086207470 := by decide +kernel

private theorem markAt11Part271 :
    physicalMarkPart (⟨11,by decide⟩:Fin 12) 271 4 = 47737696485 := by decide +kernel

private theorem markAt11Part275 :
    physicalMarkPart (⟨11,by decide⟩:Fin 12) 275 4 = 38407138058 := by decide +kernel

private theorem markAt11Part279 :
    physicalMarkPart (⟨11,by decide⟩:Fin 12) 279 4 = 25859098581 := by decide +kernel

private theorem markAt11Part283 :
    physicalMarkPart (⟨11,by decide⟩:Fin 12) 283 3 = 7118340202 := by decide +kernel

private theorem markAt11Sound :
    (∑ i∈Icc 263 ((trim (⟨11,by decide⟩:Fin 12)-1)/4),
      FineD9.markedBitWords (tables (⟨11,by decide⟩:Fin 12) 239) 0 239 (trim (⟨11,by decide⟩:Fin 12)) i) ≤
      235257569312 := by
  rw [show Icc 263 ((trim (⟨11,by decide⟩:Fin 12)-1)/4)=Ico 263 (263+23) by decide +kernel]
  change physicalMarkPart (⟨11,by decide⟩:Fin 12) 263 23 ≤ _
  rw [physicalMarkPart_split (⟨11,by decide⟩:Fin 12) 263 4 19]
  rw [physicalMarkPart_split (⟨11,by decide⟩:Fin 12) 267 4 15]
  rw [physicalMarkPart_split (⟨11,by decide⟩:Fin 12) 271 4 11]
  rw [physicalMarkPart_split (⟨11,by decide⟩:Fin 12) 275 4 7]
  rw [physicalMarkPart_split (⟨11,by decide⟩:Fin 12) 279 4 3]
  rw [markAt11Part263,markAt11Part267,markAt11Part271,markAt11Part275,markAt11Part279,markAt11Part283]

theorem firstMarkPrice_sound (p : Fin 2) :
    let k := firstPhysicalHeight p
    (∑ i∈Icc 263 ((trim k-1)/4),
      FineD9.markedBitWords (tables k 239) 0 239 (trim k) i) ≤ firstMarkPrice p := by
  fin_cases p
  · exact markAt0Sound
  · exact markAt1Sound

theorem lastMarkPrice_sound (p : Fin 2) :
    let k := lastPhysicalHeight p
    (∑ i∈Icc 263 ((trim k-1)/4),
      FineD9.markedBitWords (tables k 239) 0 239 (trim k) i) ≤ lastMarkPrice p := by
  fin_cases p
  · exact markAt10Sound
  · exact markAt11Sound


end OppermannP2.AdaptiveD9SharedMark2335Through2347
