import OppermannP2.Analytic.AdaptiveD9SharedMark2347Through2354.Prices
import OppermannP2.Analytic.AdaptiveD9BandAxes

namespace OppermannP2.AdaptiveD9SharedMark2347Through2354

open Finset AdaptiveD9BandAxes

set_option Elab.async false
set_option maxHeartbeats 0

def firstPhysicalHeight (p : Fin 2) : Fin 7 := lift p (first (by decide) p)
def lastPhysicalHeight (p : Fin 2) : Fin 7 := lift p (last (by decide) p)

def firstMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 239990765001 else 238818384401
def lastMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 250741533763 else 245956924459

private noncomputable def physicalMarkPart (k : Fin 7) (start count : ℕ) : ℕ :=
  ∑ i∈Ico start (start+count), FineD9.markedBitWords (tables k 239) 0 239 (trim k) i

private theorem physicalMarkPart_split (k : Fin 7) (start left right : ℕ) :
    physicalMarkPart k start (left+right) =
      physicalMarkPart k start left+physicalMarkPart k (start+left) right := by
  unfold physicalMarkPart
  simpa only [Nat.add_assoc] using
    (sum_Ico_consecutive (fun i => FineD9.markedBitWords (tables k 239) 0 239 (trim k) i)
      (Nat.le_add_right start left) (Nat.le_add_right (start+left) right)).symm

private theorem markAt0Part263 :
    physicalMarkPart (⟨0,by decide⟩:Fin 7) 263 4 = 61498268196 := by decide +kernel

private theorem markAt0Part267 :
    physicalMarkPart (⟨0,by decide⟩:Fin 7) 267 4 = 55620124497 := by decide +kernel

private theorem markAt0Part271 :
    physicalMarkPart (⟨0,by decide⟩:Fin 7) 271 4 = 48388578531 := by decide +kernel

private theorem markAt0Part275 :
    physicalMarkPart (⟨0,by decide⟩:Fin 7) 275 4 = 39216735398 := by decide +kernel

private theorem markAt0Part279 :
    physicalMarkPart (⟨0,by decide⟩:Fin 7) 279 4 = 26950215846 := by decide +kernel

private theorem markAt0Part283 :
    physicalMarkPart (⟨0,by decide⟩:Fin 7) 283 4 = 8316842533 := by decide +kernel

private theorem markAt0Sound :
    (∑ i∈Icc 263 ((trim (⟨0,by decide⟩:Fin 7)-1)/4),
      FineD9.markedBitWords (tables (⟨0,by decide⟩:Fin 7) 239) 0 239 (trim (⟨0,by decide⟩:Fin 7)) i) ≤
      239990765001 := by
  rw [show Icc 263 ((trim (⟨0,by decide⟩:Fin 7)-1)/4)=Ico 263 (263+24) by decide +kernel]
  change physicalMarkPart (⟨0,by decide⟩:Fin 7) 263 24 ≤ _
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 7) 263 4 20]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 7) 267 4 16]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 7) 271 4 12]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 7) 275 4 8]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 7) 279 4 4]
  rw [markAt0Part263,markAt0Part267,markAt0Part271,markAt0Part275,markAt0Part279,markAt0Part283]

private theorem markAt1Part263 :
    physicalMarkPart (⟨1,by decide⟩:Fin 7) 263 4 = 61274862579 := by decide +kernel

private theorem markAt1Part267 :
    physicalMarkPart (⟨1,by decide⟩:Fin 7) 267 4 = 55393472167 := by decide +kernel

private theorem markAt1Part271 :
    physicalMarkPart (⟨1,by decide⟩:Fin 7) 271 4 = 48163004083 := by decide +kernel

private theorem markAt1Part275 :
    physicalMarkPart (⟨1,by decide⟩:Fin 7) 275 4 = 38990084917 := by decide +kernel

private theorem markAt1Part279 :
    physicalMarkPart (⟨1,by decide⟩:Fin 7) 279 4 = 26756411937 := by decide +kernel

private theorem markAt1Part283 :
    physicalMarkPart (⟨1,by decide⟩:Fin 7) 283 4 = 8240548718 := by decide +kernel

private theorem markAt1Sound :
    (∑ i∈Icc 263 ((trim (⟨1,by decide⟩:Fin 7)-1)/4),
      FineD9.markedBitWords (tables (⟨1,by decide⟩:Fin 7) 239) 0 239 (trim (⟨1,by decide⟩:Fin 7)) i) ≤
      238818384401 := by
  rw [show Icc 263 ((trim (⟨1,by decide⟩:Fin 7)-1)/4)=Ico 263 (263+24) by decide +kernel]
  change physicalMarkPart (⟨1,by decide⟩:Fin 7) 263 24 ≤ _
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 7) 263 4 20]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 7) 267 4 16]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 7) 271 4 12]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 7) 275 4 8]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 7) 279 4 4]
  rw [markAt1Part263,markAt1Part267,markAt1Part271,markAt1Part275,markAt1Part279,markAt1Part283]

private theorem markAt5Part263 :
    physicalMarkPart (⟨5,by decide⟩:Fin 7) 263 4 = 61712170326 := by decide +kernel

private theorem markAt5Part267 :
    physicalMarkPart (⟨5,by decide⟩:Fin 7) 267 4 = 55989175818 := by decide +kernel

private theorem markAt5Part271 :
    physicalMarkPart (⟨5,by decide⟩:Fin 7) 271 4 = 48986013733 := by decide +kernel

private theorem markAt5Part275 :
    physicalMarkPart (⟨5,by decide⟩:Fin 7) 275 4 = 40120072165 := by decide +kernel

private theorem markAt5Part279 :
    physicalMarkPart (⟨5,by decide⟩:Fin 7) 279 4 = 28459143665 := by decide +kernel

private theorem markAt5Part283 :
    physicalMarkPart (⟨5,by decide⟩:Fin 7) 283 4 = 10690348752 := by decide +kernel

private theorem markAt5Sound :
    (∑ i∈Icc 263 ((trim (⟨5,by decide⟩:Fin 7)-1)/4),
      FineD9.markedBitWords (tables (⟨5,by decide⟩:Fin 7) 239) 0 239 (trim (⟨5,by decide⟩:Fin 7)) i) ≤
      245956924459 := by
  rw [show Icc 263 ((trim (⟨5,by decide⟩:Fin 7)-1)/4)=Ico 263 (263+24) by decide +kernel]
  change physicalMarkPart (⟨5,by decide⟩:Fin 7) 263 24 ≤ _
  rw [physicalMarkPart_split (⟨5,by decide⟩:Fin 7) 263 4 20]
  rw [physicalMarkPart_split (⟨5,by decide⟩:Fin 7) 267 4 16]
  rw [physicalMarkPart_split (⟨5,by decide⟩:Fin 7) 271 4 12]
  rw [physicalMarkPart_split (⟨5,by decide⟩:Fin 7) 275 4 8]
  rw [physicalMarkPart_split (⟨5,by decide⟩:Fin 7) 279 4 4]
  rw [markAt5Part263,markAt5Part267,markAt5Part271,markAt5Part275,markAt5Part279,markAt5Part283]

private theorem markAt6Part263 :
    physicalMarkPart (⟨6,by decide⟩:Fin 7) 263 4 = 62145426779 := by decide +kernel

private theorem markAt6Part267 :
    physicalMarkPart (⟨6,by decide⟩:Fin 7) 267 4 = 56502808951 := by decide +kernel

private theorem markAt6Part271 :
    physicalMarkPart (⟨6,by decide⟩:Fin 7) 271 4 = 49609059277 := by decide +kernel

private theorem markAt6Part275 :
    physicalMarkPart (⟨6,by decide⟩:Fin 7) 275 4 = 40891783582 := by decide +kernel

private theorem markAt6Part279 :
    physicalMarkPart (⟨6,by decide⟩:Fin 7) 279 4 = 29476201662 := by decide +kernel

private theorem markAt6Part283 :
    physicalMarkPart (⟨6,by decide⟩:Fin 7) 283 4 = 12116253512 := by decide +kernel

private theorem markAt6Sound :
    (∑ i∈Icc 263 ((trim (⟨6,by decide⟩:Fin 7)-1)/4),
      FineD9.markedBitWords (tables (⟨6,by decide⟩:Fin 7) 239) 0 239 (trim (⟨6,by decide⟩:Fin 7)) i) ≤
      250741533763 := by
  rw [show Icc 263 ((trim (⟨6,by decide⟩:Fin 7)-1)/4)=Ico 263 (263+24) by decide +kernel]
  change physicalMarkPart (⟨6,by decide⟩:Fin 7) 263 24 ≤ _
  rw [physicalMarkPart_split (⟨6,by decide⟩:Fin 7) 263 4 20]
  rw [physicalMarkPart_split (⟨6,by decide⟩:Fin 7) 267 4 16]
  rw [physicalMarkPart_split (⟨6,by decide⟩:Fin 7) 271 4 12]
  rw [physicalMarkPart_split (⟨6,by decide⟩:Fin 7) 275 4 8]
  rw [physicalMarkPart_split (⟨6,by decide⟩:Fin 7) 279 4 4]
  rw [markAt6Part263,markAt6Part267,markAt6Part271,markAt6Part275,markAt6Part279,markAt6Part283]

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
  · exact markAt6Sound
  · exact markAt5Sound


end OppermannP2.AdaptiveD9SharedMark2347Through2354
