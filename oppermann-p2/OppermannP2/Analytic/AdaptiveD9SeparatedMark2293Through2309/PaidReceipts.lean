import OppermannP2.Analytic.AdaptiveD9SeparatedMark2293Through2309.Prices
import OppermannP2.Analytic.AdaptiveD9BandAxes

namespace OppermannP2.AdaptiveD9SeparatedMark2293Through2309

open Finset AdaptiveD9BandAxes

set_option Elab.async false
set_option maxHeartbeats 0

def firstPhysicalHeight (p : Fin 2) : Fin 16 := lift p (first (by decide) p)
def lastPhysicalHeight (p : Fin 2) : Fin 16 := lift p (last (by decide) p)

def firstMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 146508035526 else 145675187199
def lastMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 170002147543 else 169076899692

private noncomputable def physicalMarkPart (k : Fin 16) (start count : ℕ) : ℕ :=
  ∑ i∈Ico start (start+count), FineD9.markedBitWords (tables k 239) 0 239 (trim k) i

private theorem physicalMarkPart_split (k : Fin 16) (start left right : ℕ) :
    physicalMarkPart k start (left+right) =
      physicalMarkPart k start left+physicalMarkPart k (start+left) right := by
  unfold physicalMarkPart
  simpa only [Nat.add_assoc] using
    (sum_Ico_consecutive (fun i => FineD9.markedBitWords (tables k 239) 0 239 (trim k) i)
      (Nat.le_add_right start left) (Nat.le_add_right (start+left) right)).symm

private theorem markAt0Part263 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 263 4 = 53385284770 := by decide +kernel

private theorem markAt0Part267 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 267 4 = 44434561895 := by decide +kernel

private theorem markAt0Part271 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 271 4 = 32852709942 := by decide +kernel

private theorem markAt0Part275 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 275 4 = 15600716932 := by decide +kernel

private theorem markAt0Part279 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 279 1 = 234761987 := by decide +kernel

private theorem markAt0Sound :
    (∑ i∈Icc 263 ((trim (⟨0,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨0,by decide⟩:Fin 16) 239) 0 239 (trim (⟨0,by decide⟩:Fin 16)) i) ≤
      146508035526 := by
  rw [show Icc 263 ((trim (⟨0,by decide⟩:Fin 16)-1)/4)=Ico 263 (263+17) by decide +kernel]
  change physicalMarkPart (⟨0,by decide⟩:Fin 16) 263 17 ≤ _
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 263 4 13]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 267 4 9]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 271 4 5]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 275 4 1]
  rw [markAt0Part263,markAt0Part267,markAt0Part271,markAt0Part275,markAt0Part279]

private theorem markAt1Part263 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 263 4 = 53147224859 := by decide +kernel

private theorem markAt1Part267 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 267 4 = 44197603222 := by decide +kernel

private theorem markAt1Part271 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 271 4 = 32628059065 := by decide +kernel

private theorem markAt1Part275 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 275 4 = 15468139445 := by decide +kernel

private theorem markAt1Part279 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 279 1 = 234160608 := by decide +kernel

private theorem markAt1Sound :
    (∑ i∈Icc 263 ((trim (⟨1,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨1,by decide⟩:Fin 16) 239) 0 239 (trim (⟨1,by decide⟩:Fin 16)) i) ≤
      145675187199 := by
  rw [show Icc 263 ((trim (⟨1,by decide⟩:Fin 16)-1)/4)=Ico 263 (263+17) by decide +kernel]
  change physicalMarkPart (⟨1,by decide⟩:Fin 16) 263 17 ≤ _
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 263 4 13]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 267 4 9]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 271 4 5]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 275 4 1]
  rw [markAt1Part263,markAt1Part267,markAt1Part271,markAt1Part275,markAt1Part279]

private theorem markAt14Part263 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 263 4 = 55957976553 := by decide +kernel

private theorem markAt14Part267 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 267 4 = 47997314629 := by decide +kernel

private theorem markAt14Part271 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 271 4 = 37878671538 := by decide +kernel

private theorem markAt14Part275 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 275 4 = 23828634301 := by decide +kernel

private theorem markAt14Part279 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 279 3 = 4339550522 := by decide +kernel

private theorem markAt14Sound :
    (∑ i∈Icc 263 ((trim (⟨14,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨14,by decide⟩:Fin 16) 239) 0 239 (trim (⟨14,by decide⟩:Fin 16)) i) ≤
      170002147543 := by
  rw [show Icc 263 ((trim (⟨14,by decide⟩:Fin 16)-1)/4)=Ico 263 (263+19) by decide +kernel]
  change physicalMarkPart (⟨14,by decide⟩:Fin 16) 263 19 ≤ _
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 263 4 15]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 267 4 11]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 271 4 7]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 275 4 3]
  rw [markAt14Part263,markAt14Part267,markAt14Part271,markAt14Part275,markAt14Part279]

private theorem markAt15Part263 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 263 4 = 55722398333 := by decide +kernel

private theorem markAt15Part267 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 267 4 = 47763862826 := by decide +kernel

private theorem markAt15Part271 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 271 4 = 37642956367 := by decide +kernel

private theorem markAt15Part275 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 275 4 = 23646149347 := by decide +kernel

private theorem markAt15Part279 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 279 3 = 4301532819 := by decide +kernel

private theorem markAt15Sound :
    (∑ i∈Icc 263 ((trim (⟨15,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨15,by decide⟩:Fin 16) 239) 0 239 (trim (⟨15,by decide⟩:Fin 16)) i) ≤
      169076899692 := by
  rw [show Icc 263 ((trim (⟨15,by decide⟩:Fin 16)-1)/4)=Ico 263 (263+19) by decide +kernel]
  change physicalMarkPart (⟨15,by decide⟩:Fin 16) 263 19 ≤ _
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 263 4 15]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 267 4 11]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 271 4 7]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 275 4 3]
  rw [markAt15Part263,markAt15Part267,markAt15Part271,markAt15Part275,markAt15Part279]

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
  · exact markAt14Sound
  · exact markAt15Sound


end OppermannP2.AdaptiveD9SeparatedMark2293Through2309
