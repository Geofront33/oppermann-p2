import OppermannP2.Analytic.AdaptiveD9SharedMark2325Through2335.Prices
import OppermannP2.Analytic.AdaptiveD9BandAxes

namespace OppermannP2.AdaptiveD9SharedMark2325Through2335

open Finset AdaptiveD9BandAxes

set_option Elab.async false
set_option maxHeartbeats 0

def firstPhysicalHeight (p : Fin 2) : Fin 10 := lift p (first (by decide) p)
def lastPhysicalHeight (p : Fin 2) : Fin 10 := lift p (last (by decide) p)

def firstMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 201064837165 else 200025430611
def lastMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 215117041690 else 214028275709

private noncomputable def physicalMarkPart (k : Fin 10) (start count : ℕ) : ℕ :=
  ∑ i∈Ico start (start+count), FineD9.markedBitWords (tables k 239) 0 239 (trim k) i

private theorem physicalMarkPart_split (k : Fin 10) (start left right : ℕ) :
    physicalMarkPart k start (left+right) =
      physicalMarkPart k start left+physicalMarkPart k (start+left) right := by
  unfold physicalMarkPart
  simpa only [Nat.add_assoc] using
    (sum_Ico_consecutive (fun i => FineD9.markedBitWords (tables k 239) 0 239 (trim k) i)
      (Nat.le_add_right start left) (Nat.le_add_right (start+left) right)).symm

private theorem markAt0Part263 :
    physicalMarkPart (⟨0,by decide⟩:Fin 10) 263 4 = 58740063249 := by decide +kernel

private theorem markAt0Part267 :
    physicalMarkPart (⟨0,by decide⟩:Fin 10) 267 4 = 51849108662 := by decide +kernel

private theorem markAt0Part271 :
    physicalMarkPart (⟨0,by decide⟩:Fin 10) 271 4 = 43165390952 := by decide +kernel

private theorem markAt0Part275 :
    physicalMarkPart (⟨0,by decide⟩:Fin 10) 275 4 = 31921050820 := by decide +kernel

private theorem markAt0Part279 :
    physicalMarkPart (⟨0,by decide⟩:Fin 10) 279 4 = 15161077233 := by decide +kernel

private theorem markAt0Part283 :
    physicalMarkPart (⟨0,by decide⟩:Fin 10) 283 1 = 228146249 := by decide +kernel

private theorem markAt0Sound :
    (∑ i∈Icc 263 ((trim (⟨0,by decide⟩:Fin 10)-1)/4),
      FineD9.markedBitWords (tables (⟨0,by decide⟩:Fin 10) 239) 0 239 (trim (⟨0,by decide⟩:Fin 10)) i) ≤
      201064837165 := by
  rw [show Icc 263 ((trim (⟨0,by decide⟩:Fin 10)-1)/4)=Ico 263 (263+21) by decide +kernel]
  change physicalMarkPart (⟨0,by decide⟩:Fin 10) 263 21 ≤ _
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 10) 263 4 17]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 10) 267 4 13]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 10) 271 4 9]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 10) 275 4 5]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 10) 279 4 1]
  rw [markAt0Part263,markAt0Part267,markAt0Part271,markAt0Part275,markAt0Part279,markAt0Part283]

private theorem markAt1Part263 :
    physicalMarkPart (⟨1,by decide⟩:Fin 10) 263 4 = 58509765664 := by decide +kernel

private theorem markAt1Part267 :
    physicalMarkPart (⟨1,by decide⟩:Fin 10) 267 4 = 51617898420 := by decide +kernel

private theorem markAt1Part271 :
    physicalMarkPart (⟨1,by decide⟩:Fin 10) 271 4 = 42935199447 := by decide +kernel

private theorem markAt1Part275 :
    physicalMarkPart (⟨1,by decide⟩:Fin 10) 275 4 = 31702769991 := by decide +kernel

private theorem markAt1Part279 :
    physicalMarkPart (⟨1,by decide⟩:Fin 10) 279 4 = 15032235237 := by decide +kernel

private theorem markAt1Part283 :
    physicalMarkPart (⟨1,by decide⟩:Fin 10) 283 1 = 227561852 := by decide +kernel

private theorem markAt1Sound :
    (∑ i∈Icc 263 ((trim (⟨1,by decide⟩:Fin 10)-1)/4),
      FineD9.markedBitWords (tables (⟨1,by decide⟩:Fin 10) 239) 0 239 (trim (⟨1,by decide⟩:Fin 10)) i) ≤
      200025430611 := by
  rw [show Icc 263 ((trim (⟨1,by decide⟩:Fin 10)-1)/4)=Ico 263 (263+21) by decide +kernel]
  change physicalMarkPart (⟨1,by decide⟩:Fin 10) 263 21 ≤ _
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 10) 263 4 17]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 10) 267 4 13]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 10) 271 4 9]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 10) 275 4 5]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 10) 279 4 1]
  rw [markAt1Part263,markAt1Part267,markAt1Part271,markAt1Part275,markAt1Part279,markAt1Part283]

private theorem markAt8Part263 :
    physicalMarkPart (⟨8,by decide⟩:Fin 10) 263 4 = 59817597812 := by decide +kernel

private theorem markAt8Part267 :
    physicalMarkPart (⟨8,by decide⟩:Fin 10) 267 4 = 53327573873 := by decide +kernel

private theorem markAt8Part271 :
    physicalMarkPart (⟨8,by decide⟩:Fin 10) 271 4 = 45208704941 := by decide +kernel

private theorem markAt8Part275 :
    physicalMarkPart (⟨8,by decide⟩:Fin 10) 275 4 = 34826386252 := by decide +kernel

private theorem markAt8Part279 :
    physicalMarkPart (⟨8,by decide⟩:Fin 10) 279 4 = 19987156542 := by decide +kernel

private theorem markAt8Part283 :
    physicalMarkPart (⟨8,by decide⟩:Fin 10) 283 2 = 1949622270 := by decide +kernel

private theorem markAt8Sound :
    (∑ i∈Icc 263 ((trim (⟨8,by decide⟩:Fin 10)-1)/4),
      FineD9.markedBitWords (tables (⟨8,by decide⟩:Fin 10) 239) 0 239 (trim (⟨8,by decide⟩:Fin 10)) i) ≤
      215117041690 := by
  rw [show Icc 263 ((trim (⟨8,by decide⟩:Fin 10)-1)/4)=Ico 263 (263+22) by decide +kernel]
  change physicalMarkPart (⟨8,by decide⟩:Fin 10) 263 22 ≤ _
  rw [physicalMarkPart_split (⟨8,by decide⟩:Fin 10) 263 4 18]
  rw [physicalMarkPart_split (⟨8,by decide⟩:Fin 10) 267 4 14]
  rw [physicalMarkPart_split (⟨8,by decide⟩:Fin 10) 271 4 10]
  rw [physicalMarkPart_split (⟨8,by decide⟩:Fin 10) 275 4 6]
  rw [physicalMarkPart_split (⟨8,by decide⟩:Fin 10) 279 4 2]
  rw [markAt8Part263,markAt8Part267,markAt8Part271,markAt8Part275,markAt8Part279,markAt8Part283]

private theorem markAt9Part263 :
    physicalMarkPart (⟨9,by decide⟩:Fin 10) 263 4 = 59589780576 := by decide +kernel

private theorem markAt9Part267 :
    physicalMarkPart (⟨9,by decide⟩:Fin 10) 267 4 = 53097270412 := by decide +kernel

private theorem markAt9Part271 :
    physicalMarkPart (⟨9,by decide⟩:Fin 10) 271 4 = 44980456001 := by decide +kernel

private theorem markAt9Part275 :
    physicalMarkPart (⟨9,by decide⟩:Fin 10) 275 4 = 34603110106 := by decide +kernel

private theorem markAt9Part279 :
    physicalMarkPart (⟨9,by decide⟩:Fin 10) 279 4 = 19824057054 := by decide +kernel

private theorem markAt9Part283 :
    physicalMarkPart (⟨9,by decide⟩:Fin 10) 283 2 = 1933601560 := by decide +kernel

private theorem markAt9Sound :
    (∑ i∈Icc 263 ((trim (⟨9,by decide⟩:Fin 10)-1)/4),
      FineD9.markedBitWords (tables (⟨9,by decide⟩:Fin 10) 239) 0 239 (trim (⟨9,by decide⟩:Fin 10)) i) ≤
      214028275709 := by
  rw [show Icc 263 ((trim (⟨9,by decide⟩:Fin 10)-1)/4)=Ico 263 (263+22) by decide +kernel]
  change physicalMarkPart (⟨9,by decide⟩:Fin 10) 263 22 ≤ _
  rw [physicalMarkPart_split (⟨9,by decide⟩:Fin 10) 263 4 18]
  rw [physicalMarkPart_split (⟨9,by decide⟩:Fin 10) 267 4 14]
  rw [physicalMarkPart_split (⟨9,by decide⟩:Fin 10) 271 4 10]
  rw [physicalMarkPart_split (⟨9,by decide⟩:Fin 10) 275 4 6]
  rw [physicalMarkPart_split (⟨9,by decide⟩:Fin 10) 279 4 2]
  rw [markAt9Part263,markAt9Part267,markAt9Part271,markAt9Part275,markAt9Part279,markAt9Part283]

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
  · exact markAt8Sound
  · exact markAt9Sound


end OppermannP2.AdaptiveD9SharedMark2325Through2335
