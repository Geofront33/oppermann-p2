import OppermannP2.Analytic.AdaptiveD9SeparatedMark2309Through2325.Prices
import OppermannP2.Analytic.AdaptiveD9BandAxes

namespace OppermannP2.AdaptiveD9SeparatedMark2309Through2325

open Finset AdaptiveD9BandAxes

set_option Elab.async false
set_option maxHeartbeats 0

def firstPhysicalHeight (p : Fin 2) : Fin 16 := lift p (first (by decide) p)
def lastPhysicalHeight (p : Fin 2) : Fin 16 := lift p (last (by decide) p)

def firstMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 173410023646 else 172471808173
def lastMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 197573284902 else 196546307782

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
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 263 4 = 56294058403 := by decide +kernel

private theorem markAt0Part267 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 267 4 = 48463762175 := by decide +kernel

private theorem markAt0Part271 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 271 4 = 38519943099 := by decide +kernel

private theorem markAt0Part275 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 275 4 = 24848783070 := by decide +kernel

private theorem markAt0Part279 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 279 3 = 5283476899 := by decide +kernel

private theorem markAt0Sound :
    (∑ i∈Icc 263 ((trim (⟨0,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨0,by decide⟩:Fin 16) 239) 0 239 (trim (⟨0,by decide⟩:Fin 16)) i) ≤
      173410023646 := by
  rw [show Icc 263 ((trim (⟨0,by decide⟩:Fin 16)-1)/4)=Ico 263 (263+19) by decide +kernel]
  change physicalMarkPart (⟨0,by decide⟩:Fin 16) 263 19 ≤ _
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 263 4 15]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 267 4 11]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 271 4 7]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 275 4 3]
  rw [markAt0Part263,markAt0Part267,markAt0Part271,markAt0Part275,markAt0Part279]

private theorem markAt1Part263 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 263 4 = 56059066537 := by decide +kernel

private theorem markAt1Part267 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 267 4 = 48230800183 := by decide +kernel

private theorem markAt1Part271 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 271 4 = 38284758995 := by decide +kernel

private theorem markAt1Part275 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 275 4 = 24664743416 := by decide +kernel

private theorem markAt1Part279 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 279 3 = 5232439042 := by decide +kernel

private theorem markAt1Sound :
    (∑ i∈Icc 263 ((trim (⟨1,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨1,by decide⟩:Fin 16) 239) 0 239 (trim (⟨1,by decide⟩:Fin 16)) i) ≤
      172471808173 := by
  rw [show Icc 263 ((trim (⟨1,by decide⟩:Fin 16)-1)/4)=Ico 263 (263+19) by decide +kernel]
  change physicalMarkPart (⟨1,by decide⟩:Fin 16) 263 19 ≤ _
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 263 4 15]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 267 4 11]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 271 4 7]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 275 4 3]
  rw [markAt1Part263,markAt1Part267,markAt1Part271,markAt1Part275,markAt1Part279]

private theorem markAt14Part263 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 263 4 = 58456345850 := by decide +kernel

private theorem markAt14Part267 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 267 4 = 51458282304 := by decide +kernel

private theorem markAt14Part271 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 271 4 = 42627573560 := by decide +kernel

private theorem markAt14Part275 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 275 4 = 31136622929 := by decide +kernel

private theorem markAt14Part279 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 279 4 = 13836566777 := by decide +kernel

private theorem markAt14Part283 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 283 1 = 57893482 := by decide +kernel

private theorem markAt14Sound :
    (∑ i∈Icc 263 ((trim (⟨14,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨14,by decide⟩:Fin 16) 239) 0 239 (trim (⟨14,by decide⟩:Fin 16)) i) ≤
      197573284902 := by
  rw [show Icc 263 ((trim (⟨14,by decide⟩:Fin 16)-1)/4)=Ico 263 (263+21) by decide +kernel]
  change physicalMarkPart (⟨14,by decide⟩:Fin 16) 263 21 ≤ _
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 263 4 17]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 267 4 13]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 271 4 9]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 275 4 5]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 279 4 1]
  rw [markAt14Part263,markAt14Part267,markAt14Part271,markAt14Part275,markAt14Part279,markAt14Part283]

private theorem markAt15Part263 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 263 4 = 58225481443 := by decide +kernel

private theorem markAt15Part267 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 267 4 = 51226812788 := by decide +kernel

private theorem markAt15Part271 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 271 4 = 42396388015 := by decide +kernel

private theorem markAt15Part275 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 275 4 = 30922163751 := by decide +kernel

private theorem markAt15Part279 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 279 4 = 13717902163 := by decide +kernel

private theorem markAt15Part283 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 283 1 = 57559622 := by decide +kernel

private theorem markAt15Sound :
    (∑ i∈Icc 263 ((trim (⟨15,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨15,by decide⟩:Fin 16) 239) 0 239 (trim (⟨15,by decide⟩:Fin 16)) i) ≤
      196546307782 := by
  rw [show Icc 263 ((trim (⟨15,by decide⟩:Fin 16)-1)/4)=Ico 263 (263+21) by decide +kernel]
  change physicalMarkPart (⟨15,by decide⟩:Fin 16) 263 21 ≤ _
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 263 4 17]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 267 4 13]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 271 4 9]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 275 4 5]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 279 4 1]
  rw [markAt15Part263,markAt15Part267,markAt15Part271,markAt15Part275,markAt15Part279,markAt15Part283]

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


end OppermannP2.AdaptiveD9SeparatedMark2309Through2325
