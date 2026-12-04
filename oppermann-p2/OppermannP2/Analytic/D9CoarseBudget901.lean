import OppermannP2.Analytic.D9CoarseProfiles901
import OppermannP2.Analytic.D9TerminalNumbers901

/-! The normalized spatial debit for both half windows at height 901. -/

namespace OppermannP2.D9Terminal.H901

open Finset LegendreP2 BrunBudget D9CoarseProfile
open DyadicBlockMachine.PriceWords
open DyadicPrimeMass (Theta4)
open HalfTable (halfTableVolume)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)

set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def densityWord (i r : ℕ) : ℕ :=
  supportWord physicalProfile ((level i+3)/4) (level i) r

noncomputable def spatial (i : ℕ) : ℕ :=
  markedWord anchor i (level i) (densityWord i) (methodRow i).method

theorem spatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^3604≤(n^2+2*n)^4) (hi : i∈Ico 91 421) :
    |halfTentRectangle n A (upperModuli 364 (level i)) (primesInBit anchor i) sieveSign (weight 1765)| ≤
      value (spatial i)*halfTableVolume n 364 := by
  obtain ⟨valid, choices⟩ := method_checked hi
  apply marked_sound theta (by decide : 160 ≤ anchor.cutoff) hn hA score (show i ∈ anchor.bits from hi)
    valid (densityWord i) (methodRow i).method ?_ choices
  intro r hr
  have live : r < (level i+3)/4-2 := by
    have h := (mem_Icc.mp hr).2
    unfold lastBit at h
    omega
  have upper : level i ≤ 4*((level i+3)/4) := by omega
  exact modulus_count anchor (by decide) live upper physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private noncomputable def spatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map spatial).sum

private theorem spatialGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),spatial i)=spatialGroup start count := by
  rw [spatialGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

private theorem append_spatial {first count a b : ℕ} (prior : (∑ i∈Ico (91:ℕ) first,spatial i)=a)
    (bound : (91:ℕ) ≤ first) (word : spatialGroup first count=b) :
    (∑ i∈Ico (91:ℕ) (first+count),spatial i)=a+b := by
  rw [← sum_Ico_consecutive spatial bound (Nat.le_add_right _ _),prior,spatialGroup_eq,word]


private theorem markedGroup0 : spatialGroup 91 16=829893704 := by decide +kernel
private theorem through0 : (∑ i∈Ico 91 107,spatial i)=829893704 :=
  @append_spatial 91 16 0 829893704 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 107 16=804158660 := by decide +kernel
private theorem through16 : (∑ i∈Ico 91 123,spatial i)=1634052364 :=
  @append_spatial 107 16 829893704 804158660 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 123 16=872027089 := by decide +kernel
private theorem through32 : (∑ i∈Ico 91 139,spatial i)=2506079453 :=
  @append_spatial 123 16 1634052364 872027089 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 139 16=1747422179 := by decide +kernel
private theorem through48 : (∑ i∈Ico 91 155,spatial i)=4253501632 :=
  @append_spatial 139 16 2506079453 1747422179 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 155 16=2474970794 := by decide +kernel
private theorem through64 : (∑ i∈Ico 91 171,spatial i)=6728472426 :=
  @append_spatial 155 16 4253501632 2474970794 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 171 16=3203120475 := by decide +kernel
private theorem through80 : (∑ i∈Ico 91 187,spatial i)=9931592901 :=
  @append_spatial 171 16 6728472426 3203120475 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 187 16=4316674434 := by decide +kernel
private theorem through96 : (∑ i∈Ico 91 203,spatial i)=14248267335 :=
  @append_spatial 187 16 9931592901 4316674434 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 203 16=5852214216 := by decide +kernel
private theorem through112 : (∑ i∈Ico 91 219,spatial i)=20100481551 :=
  @append_spatial 203 16 14248267335 5852214216 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 219 16=7000452411 := by decide +kernel
private theorem through128 : (∑ i∈Ico 91 235,spatial i)=27100933962 :=
  @append_spatial 219 16 20100481551 7000452411 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 235 16=6212526613 := by decide +kernel
private theorem through144 : (∑ i∈Ico 91 251,spatial i)=33313460575 :=
  @append_spatial 235 16 27100933962 6212526613 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 251 16=5356918616 := by decide +kernel
private theorem through160 : (∑ i∈Ico 91 267,spatial i)=38670379191 :=
  @append_spatial 251 16 33313460575 5356918616 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 267 16=5154173493 := by decide +kernel
private theorem through176 : (∑ i∈Ico 91 283,spatial i)=43824552684 :=
  @append_spatial 267 16 38670379191 5154173493 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 283 16=4777373742 := by decide +kernel
private theorem through192 : (∑ i∈Ico 91 299,spatial i)=48601926426 :=
  @append_spatial 283 16 43824552684 4777373742 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 299 16=5058930258 := by decide +kernel
private theorem through208 : (∑ i∈Ico 91 315,spatial i)=53660856684 :=
  @append_spatial 299 16 48601926426 5058930258 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 315 16=4614106159 := by decide +kernel
private theorem through224 : (∑ i∈Ico 91 331,spatial i)=58274962843 :=
  @append_spatial 315 16 53660856684 4614106159 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 331 16=4193690771 := by decide +kernel
private theorem through240 : (∑ i∈Ico 91 347,spatial i)=62468653614 :=
  @append_spatial 331 16 58274962843 4193690771 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 347 16=3864120498 := by decide +kernel
private theorem through256 : (∑ i∈Ico 91 363,spatial i)=66332774112 :=
  @append_spatial 347 16 62468653614 3864120498 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 363 16=6174180159 := by decide +kernel
private theorem through272 : (∑ i∈Ico 91 379,spatial i)=72506954271 :=
  @append_spatial 363 16 66332774112 6174180159 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 379 16=7813254246 := by decide +kernel
private theorem through288 : (∑ i∈Ico 91 395,spatial i)=80320208517 :=
  @append_spatial 379 16 72506954271 7813254246 through272 (by decide) markedGroup288

private theorem markedGroup304 : spatialGroup 395 16=10840211575 := by decide +kernel
private theorem through304 : (∑ i∈Ico 91 411,spatial i)=91160420092 :=
  @append_spatial 395 16 80320208517 10840211575 through288 (by decide) markedGroup304

private theorem markedGroup320 : spatialGroup 411 10=9406363120 := by decide +kernel
private theorem through320 : (∑ i∈Ico 91 421,spatial i)=100566783212 :=
  @append_spatial 411 10 91160420092 9406363120 through304 (by decide) markedGroup320

theorem spatial_total_exact : (∑ i∈Ico 91 421,spatial i)=100566783212 := through320

theorem spatial_total : (∑ i∈Ico 91 421,spatial i) ≤ spatialLimit 901 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H901
