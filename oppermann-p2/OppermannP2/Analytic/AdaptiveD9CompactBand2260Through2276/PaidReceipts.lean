import OppermannP2.Analytic.AdaptiveD9CompactBand2260Through2276.Prices
import OppermannP2.Analytic.AdaptiveD9BandAxes

namespace OppermannP2.AdaptiveD9CompactBand2260Through2276

open Finset AdaptiveD9BandAxes

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def firstPhysicalHeight (p : Fin 2) : Fin 16 := lift p (first (by decide) p)
def lastPhysicalHeight (p : Fin 2) : Fin 16 := lift p (last (by decide) p)

def firstMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 204563240853 else 203455015850
def lastMarkPrice (p : Fin 2) : ℕ := if p.val=0 then 230163060391 else 228963806843

private noncomputable def physicalMarkPart (k : Fin 16) (start count : ℕ) : ℕ :=
  ∑ i∈Ico start (start+count), FineD9.markedBitWords (tables k 233) 0 233 (trim k) i

private theorem physicalMarkPart_split (k : Fin 16) (start left right : ℕ) :
    physicalMarkPart k start (left+right) =
      physicalMarkPart k start left+physicalMarkPart k (start+left) right := by
  unfold physicalMarkPart
  simpa only [Nat.add_assoc] using
    (sum_Ico_consecutive (fun i => FineD9.markedBitWords (tables k 233) 0 233 (trim k) i)
      (Nat.le_add_right start left) (Nat.le_add_right (start+left) right)).symm

private theorem markAt0Part256 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 256 4 = 60938378586 := by decide +kernel

private theorem markAt0Part260 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 260 4 = 53621963295 := by decide +kernel

private theorem markAt0Part264 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 264 4 = 44400629964 := by decide +kernel

private theorem markAt0Part268 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 268 4 = 32233137298 := by decide +kernel

private theorem markAt0Part272 :
    physicalMarkPart (⟨0,by decide⟩:Fin 16) 272 4 = 13369131710 := by decide +kernel

private theorem markAt0Sound :
    (∑ i∈Icc 256 ((trim (⟨0,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨0,by decide⟩:Fin 16) 233) 0 233 (trim (⟨0,by decide⟩:Fin 16)) i) ≤
      204563240853 := by
  rw [show Icc 256 ((trim (⟨0,by decide⟩:Fin 16)-1)/4)=Ico 256 (256+20) by decide +kernel]
  change physicalMarkPart (⟨0,by decide⟩:Fin 16) 256 20 ≤ _
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 256 4 16]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 260 4 12]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 264 4 8]
  rw [physicalMarkPart_split (⟨0,by decide⟩:Fin 16) 268 4 4]
  rw [markAt0Part256,markAt0Part260,markAt0Part264,markAt0Part268,markAt0Part272]

private theorem markAt1Part256 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 256 4 = 60690364971 := by decide +kernel

private theorem markAt1Part260 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 260 4 = 53373343909 := by decide +kernel

private theorem markAt1Part264 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 264 4 = 44146559093 := by decide +kernel

private theorem markAt1Part268 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 268 4 = 32001308233 := by decide +kernel

private theorem markAt1Part272 :
    physicalMarkPart (⟨1,by decide⟩:Fin 16) 272 4 = 13243439644 := by decide +kernel

private theorem markAt1Sound :
    (∑ i∈Icc 256 ((trim (⟨1,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨1,by decide⟩:Fin 16) 233) 0 233 (trim (⟨1,by decide⟩:Fin 16)) i) ≤
      203455015850 := by
  rw [show Icc 256 ((trim (⟨1,by decide⟩:Fin 16)-1)/4)=Ico 256 (256+20) by decide +kernel]
  change physicalMarkPart (⟨1,by decide⟩:Fin 16) 256 20 ≤ _
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 256 4 16]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 260 4 12]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 264 4 8]
  rw [physicalMarkPart_split (⟨1,by decide⟩:Fin 16) 268 4 4]
  rw [markAt1Part256,markAt1Part260,markAt1Part264,markAt1Part268,markAt1Part272]

private theorem markAt14Part256 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 256 4 = 62859910902 := by decide +kernel

private theorem markAt14Part260 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 260 4 = 56288324673 := by decide +kernel

private theorem markAt14Part264 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 264 4 = 48073262294 := by decide +kernel

private theorem markAt14Part268 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 268 4 = 37614864359 := by decide +kernel

private theorem markAt14Part272 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 272 4 = 22525564297 := by decide +kernel

private theorem markAt14Part276 :
    physicalMarkPart (⟨14,by decide⟩:Fin 16) 276 2 = 2801133866 := by decide +kernel

private theorem markAt14Sound :
    (∑ i∈Icc 256 ((trim (⟨14,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨14,by decide⟩:Fin 16) 233) 0 233 (trim (⟨14,by decide⟩:Fin 16)) i) ≤
      230163060391 := by
  rw [show Icc 256 ((trim (⟨14,by decide⟩:Fin 16)-1)/4)=Ico 256 (256+22) by decide +kernel]
  change physicalMarkPart (⟨14,by decide⟩:Fin 16) 256 22 ≤ _
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 256 4 18]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 260 4 14]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 264 4 10]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 268 4 6]
  rw [physicalMarkPart_split (⟨14,by decide⟩:Fin 16) 272 4 2]
  rw [markAt14Part256,markAt14Part260,markAt14Part264,markAt14Part268,markAt14Part272,markAt14Part276]

private theorem markAt15Part256 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 256 4 = 62617656825 := by decide +kernel

private theorem markAt15Part260 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 260 4 = 56042380108 := by decide +kernel

private theorem markAt15Part264 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 264 4 = 47827302386 := by decide +kernel

private theorem markAt15Part268 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 268 4 = 37364436821 := by decide +kernel

private theorem markAt15Part272 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 272 4 = 22335797838 := by decide +kernel

private theorem markAt15Part276 :
    physicalMarkPart (⟨15,by decide⟩:Fin 16) 276 2 = 2776232865 := by decide +kernel

private theorem markAt15Sound :
    (∑ i∈Icc 256 ((trim (⟨15,by decide⟩:Fin 16)-1)/4),
      FineD9.markedBitWords (tables (⟨15,by decide⟩:Fin 16) 233) 0 233 (trim (⟨15,by decide⟩:Fin 16)) i) ≤
      228963806843 := by
  rw [show Icc 256 ((trim (⟨15,by decide⟩:Fin 16)-1)/4)=Ico 256 (256+22) by decide +kernel]
  change physicalMarkPart (⟨15,by decide⟩:Fin 16) 256 22 ≤ _
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 256 4 18]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 260 4 14]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 264 4 10]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 268 4 6]
  rw [physicalMarkPart_split (⟨15,by decide⟩:Fin 16) 272 4 2]
  rw [markAt15Part256,markAt15Part260,markAt15Part264,markAt15Part268,markAt15Part272,markAt15Part276]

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
  · exact markAt14Sound
  · exact markAt15Sound



end OppermannP2.AdaptiveD9CompactBand2260Through2276
