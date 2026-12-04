import OppermannP2.Analytic.AdaptiveD9CompactBand2276Through2293.Prices
import OppermannP2.Analytic.AdaptiveD9BandAxes

namespace OppermannP2.AdaptiveD9CompactBand2276Through2293

open Finset AdaptiveD9BandAxes

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def firstPhysicalHeight (p : Fin 2) : Fin 17 := lift p (first (by decide) p)
def lastPhysicalHeight (p : Fin 2) : Fin 17 := lift p (last (by decide) p)

def firstMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 233850550994 else 232638690728
def lastMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 263566223669 else 258534343235

private noncomputable def physicalMarkPart (k : Fin 17) (start count : ℕ) : ℕ :=
  ∑ i∈Ico start (start+count), FineD9.markedBitWords (tables k 233) 0 233 (trim k) i

private theorem physicalMarkPart_split (k : Fin 17) (start left right : ℕ) :
    physicalMarkPart k start (left+right) =
      physicalMarkPart k start left+physicalMarkPart k (start+left) right := by
  unfold physicalMarkPart
  simpa only [Nat.add_assoc] using
    (sum_Ico_consecutive (fun i => FineD9.markedBitWords (tables k 233) 0 233 (trim k) i)
      (Nat.le_add_right start left) (Nat.le_add_right (start+left) right)).symm

private theorem markAt0Part256 :
    physicalMarkPart (⟨0,by decide⟩:Fin 17) 256 4 = 63111618755 := by decide +kernel

private theorem markAt0Part260 :
    physicalMarkPart (⟨0,by decide⟩:Fin 17) 260 4 = 56635537015 := by decide +kernel

private theorem markAt0Part264 :
    physicalMarkPart (⟨0,by decide⟩:Fin 17) 264 4 = 48555402987 := by decide +kernel

private theorem markAt0Part268 :
    physicalMarkPart (⟨0,by decide⟩:Fin 17) 268 4 = 38293092237 := by decide +kernel

private theorem markAt0Part272 :
    physicalMarkPart (⟨0,by decide⟩:Fin 17) 272 4 = 23641344168 := by decide +kernel

private theorem markAt0Part276 :
    physicalMarkPart (⟨0,by decide⟩:Fin 17) 276 2 = 3613555832 := by decide +kernel

private theorem markAt0Sound :
    (∑ i∈Icc 256 ((trim (⟨0,by decide⟩:Fin 17)-1)/4),
      FineD9.markedBitWords (tables (⟨0,by decide⟩:Fin 17) 233) 0 233 (trim (⟨0,by decide⟩:Fin 17)) i) ≤
      233850550994 := by
  rw [show Icc 256 ((trim (⟨0,by decide⟩:Fin 17)-1)/4)=Ico 256 (256+22) by decide +kernel]
  change physicalMarkPart (⟨0,by decide⟩:Fin 17) 256 22 ≤ _
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 17) 256 4 18]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 17) 260 4 14]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 17) 264 4 10]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 17) 268 4 6]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 17) 272 4 2]
  rw [markAt0Part256,markAt0Part260,markAt0Part264,markAt0Part268,markAt0Part272,markAt0Part276]

private theorem markAt1Part256 :
    physicalMarkPart (⟨1,by decide⟩:Fin 17) 256 4 = 62870269986 := by decide +kernel

private theorem markAt1Part260 :
    physicalMarkPart (⟨1,by decide⟩:Fin 17) 260 4 = 56390077581 := by decide +kernel

private theorem markAt1Part264 :
    physicalMarkPart (⟨1,by decide⟩:Fin 17) 264 4 = 48310334364 := by decide +kernel

private theorem markAt1Part268 :
    physicalMarkPart (⟨1,by decide⟩:Fin 17) 268 4 = 38042441250 := by decide +kernel

private theorem markAt1Part272 :
    physicalMarkPart (⟨1,by decide⟩:Fin 17) 272 4 = 23443727887 := by decide +kernel

private theorem markAt1Part276 :
    physicalMarkPart (⟨1,by decide⟩:Fin 17) 276 2 = 3581839660 := by decide +kernel

private theorem markAt1Sound :
    (∑ i∈Icc 256 ((trim (⟨1,by decide⟩:Fin 17)-1)/4),
      FineD9.markedBitWords (tables (⟨1,by decide⟩:Fin 17) 233) 0 233 (trim (⟨1,by decide⟩:Fin 17)) i) ≤
      232638690728 := by
  rw [show Icc 256 ((trim (⟨1,by decide⟩:Fin 17)-1)/4)=Ico 256 (256+22) by decide +kernel]
  change physicalMarkPart (⟨1,by decide⟩:Fin 17) 256 22 ≤ _
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 17) 256 4 18]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 17) 260 4 14]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 17) 264 4 10]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 17) 268 4 6]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 17) 272 4 2]
  rw [markAt1Part256,markAt1Part260,markAt1Part264,markAt1Part268,markAt1Part272,markAt1Part276]

private theorem markAt15Part256 :
    physicalMarkPart (⟨15,by decide⟩:Fin 17) 256 4 = 64493790646 := by decide +kernel

private theorem markAt15Part260 :
    physicalMarkPart (⟨15,by decide⟩:Fin 17) 260 4 = 58618233309 := by decide +kernel

private theorem markAt15Part264 :
    physicalMarkPart (⟨15,by decide⟩:Fin 17) 264 4 = 51413597226 := by decide +kernel

private theorem markAt15Part268 :
    physicalMarkPart (⟨15,by decide⟩:Fin 17) 268 4 = 42315856785 := by decide +kernel

private theorem markAt15Part272 :
    physicalMarkPart (⟨15,by decide⟩:Fin 17) 272 4 = 30232406811 := by decide +kernel

private theorem markAt15Part276 :
    physicalMarkPart (⟨15,by decide⟩:Fin 17) 276 4 = 11460458458 := by decide +kernel

private theorem markAt15Sound :
    (∑ i∈Icc 256 ((trim (⟨15,by decide⟩:Fin 17)-1)/4),
      FineD9.markedBitWords (tables (⟨15,by decide⟩:Fin 17) 233) 0 233 (trim (⟨15,by decide⟩:Fin 17)) i) ≤
      258534343235 := by
  rw [show Icc 256 ((trim (⟨15,by decide⟩:Fin 17)-1)/4)=Ico 256 (256+24) by decide +kernel]
  change physicalMarkPart (⟨15,by decide⟩:Fin 17) 256 24 ≤ _
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 17) 256 4 20]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 17) 260 4 16]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 17) 264 4 12]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 17) 268 4 8]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 17) 272 4 4]
  rw [markAt15Part256,markAt15Part260,markAt15Part264,markAt15Part268,markAt15Part272,markAt15Part276]

private theorem markAt16Part256 :
    physicalMarkPart (⟨16,by decide⟩:Fin 17) 256 4 = 64941179023 := by decide +kernel

private theorem markAt16Part260 :
    physicalMarkPart (⟨16,by decide⟩:Fin 17) 260 4 = 59150466819 := by decide +kernel

private theorem markAt16Part264 :
    physicalMarkPart (⟨16,by decide⟩:Fin 17) 264 4 = 52060762452 := by decide +kernel

private theorem markAt16Part268 :
    physicalMarkPart (⟨16,by decide⟩:Fin 17) 268 4 = 43117574598 := by decide +kernel

private theorem markAt16Part272 :
    physicalMarkPart (⟨16,by decide⟩:Fin 17) 272 4 = 31308354749 := by decide +kernel

private theorem markAt16Part276 :
    physicalMarkPart (⟨16,by decide⟩:Fin 17) 276 4 = 12987886028 := by decide +kernel

private theorem markAt16Sound :
    (∑ i∈Icc 256 ((trim (⟨16,by decide⟩:Fin 17)-1)/4),
      FineD9.markedBitWords (tables (⟨16,by decide⟩:Fin 17) 233) 0 233 (trim (⟨16,by decide⟩:Fin 17)) i) ≤
      263566223669 := by
  rw [show Icc 256 ((trim (⟨16,by decide⟩:Fin 17)-1)/4)=Ico 256 (256+24) by decide +kernel]
  change physicalMarkPart (⟨16,by decide⟩:Fin 17) 256 24 ≤ _
  rw [physicalMarkPart_split (⟨16,by decide⟩:Fin 17) 256 4 20]
  rw [physicalMarkPart_split (⟨16,by decide⟩:Fin 17) 260 4 16]
  rw [physicalMarkPart_split (⟨16,by decide⟩:Fin 17) 264 4 12]
  rw [physicalMarkPart_split (⟨16,by decide⟩:Fin 17) 268 4 8]
  rw [physicalMarkPart_split (⟨16,by decide⟩:Fin 17) 272 4 4]
  rw [markAt16Part256,markAt16Part260,markAt16Part264,markAt16Part268,markAt16Part272,markAt16Part276]

theorem firstMarkPrice_sound (p : Fin 2) :
    let k := firstPhysicalHeight p
    (∑ i∈Icc 256 ((trim k-1)/4),
      FineD9.markedBitWords (tables k 233) 0 233 (trim k) i) ≤ firstMarkPrice p := by
  fin_cases p
  · exact markAt0Sound
  · exact markAt1Sound

theorem lastMarkPrice_sound (p : Fin 2) :
    let k := lastPhysicalHeight p
    (∑ i∈Icc 256 ((trim k-1)/4),
      FineD9.markedBitWords (tables k 233) 0 233 (trim k) i) ≤ lastMarkPrice p := by
  fin_cases p
  · exact markAt16Sound
  · exact markAt15Sound



end OppermannP2.AdaptiveD9CompactBand2276Through2293
