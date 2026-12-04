import OppermannP2.Analytic.D9CoarseProfiles1108
import OppermannP2.Analytic.D9TerminalNumbers1108

/-! The normalized spatial debit for both half windows at height 1108. -/

namespace OppermannP2.D9Terminal.H1108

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
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^4428≤(n^2+2*n)^4) (hi : i∈Ico 111 525) :
    |halfTentRectangle n A (upperModuli 447 (level i)) (primesInBit anchor i) sieveSign (weight 2182)| ≤
      value (spatial i)*halfTableVolume n 447 := by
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

private theorem append_spatial {first count a b : ℕ} (prior : (∑ i∈Ico (111:ℕ) first,spatial i)=a)
    (bound : (111:ℕ) ≤ first) (word : spatialGroup first count=b) :
    (∑ i∈Ico (111:ℕ) (first+count),spatial i)=a+b := by
  rw [← sum_Ico_consecutive spatial bound (Nat.le_add_right _ _),prior,spatialGroup_eq,word]


private theorem markedGroup0 : spatialGroup 111 16=505983218 := by decide +kernel

private theorem through0 : (∑ i∈Ico 111 127,spatial i)=505983218 :=
  @append_spatial 111 16 0 505983218 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 127 16=512371694 := by decide +kernel

private theorem through16 : (∑ i∈Ico 111 143,spatial i)=1018354912 :=
  @append_spatial 127 16 505983218 512371694 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 143 16=704698633 := by decide +kernel

private theorem through32 : (∑ i∈Ico 111 159,spatial i)=1723053545 :=
  @append_spatial 143 16 1018354912 704698633 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 159 16=724717589 := by decide +kernel

private theorem through48 : (∑ i∈Ico 111 175,spatial i)=2447771134 :=
  @append_spatial 159 16 1723053545 724717589 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 175 16=1183752451 := by decide +kernel

private theorem through64 : (∑ i∈Ico 111 191,spatial i)=3631523585 :=
  @append_spatial 175 16 2447771134 1183752451 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 191 16=1557211799 := by decide +kernel

private theorem through80 : (∑ i∈Ico 111 207,spatial i)=5188735384 :=
  @append_spatial 191 16 3631523585 1557211799 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 207 16=1903475982 := by decide +kernel

private theorem through96 : (∑ i∈Ico 111 223,spatial i)=7092211366 :=
  @append_spatial 207 16 5188735384 1903475982 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 223 16=2416767727 := by decide +kernel

private theorem through112 : (∑ i∈Ico 111 239,spatial i)=9508979093 :=
  @append_spatial 223 16 7092211366 2416767727 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 239 16=3186635164 := by decide +kernel

private theorem through128 : (∑ i∈Ico 111 255,spatial i)=12695614257 :=
  @append_spatial 239 16 9508979093 3186635164 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 255 16=3886894270 := by decide +kernel

private theorem through144 : (∑ i∈Ico 111 271,spatial i)=16582508527 :=
  @append_spatial 255 16 12695614257 3886894270 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 271 16=4765807441 := by decide +kernel

private theorem through160 : (∑ i∈Ico 111 287,spatial i)=21348315968 :=
  @append_spatial 271 16 16582508527 4765807441 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 287 16=4631740763 := by decide +kernel

private theorem through176 : (∑ i∈Ico 111 303,spatial i)=25980056731 :=
  @append_spatial 287 16 21348315968 4631740763 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 303 16=3676909954 := by decide +kernel

private theorem through192 : (∑ i∈Ico 111 319,spatial i)=29656966685 :=
  @append_spatial 303 16 25980056731 3676909954 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 319 16=3460612797 := by decide +kernel

private theorem through208 : (∑ i∈Ico 111 335,spatial i)=33117579482 :=
  @append_spatial 319 16 29656966685 3460612797 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 335 16=3253153513 := by decide +kernel

private theorem through224 : (∑ i∈Ico 111 351,spatial i)=36370732995 :=
  @append_spatial 335 16 33117579482 3253153513 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 351 16=3404443290 := by decide +kernel

private theorem through240 : (∑ i∈Ico 111 367,spatial i)=39775176285 :=
  @append_spatial 351 16 36370732995 3404443290 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 367 16=3286779331 := by decide +kernel

private theorem through256 : (∑ i∈Ico 111 383,spatial i)=43061955616 :=
  @append_spatial 367 16 39775176285 3286779331 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 383 16=3055833207 := by decide +kernel

private theorem through272 : (∑ i∈Ico 111 399,spatial i)=46117788823 :=
  @append_spatial 383 16 43061955616 3055833207 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 399 16=2928187024 := by decide +kernel

private theorem through288 : (∑ i∈Ico 111 415,spatial i)=49045975847 :=
  @append_spatial 399 16 46117788823 2928187024 through272 (by decide) markedGroup288

private theorem markedGroup304 : spatialGroup 415 16=2920232416 := by decide +kernel

private theorem through304 : (∑ i∈Ico 111 431,spatial i)=51966208263 :=
  @append_spatial 415 16 49045975847 2920232416 through288 (by decide) markedGroup304

private theorem markedGroup320 : spatialGroup 431 16=2581555655 := by decide +kernel

private theorem through320 : (∑ i∈Ico 111 447,spatial i)=54547763918 :=
  @append_spatial 431 16 51966208263 2581555655 through304 (by decide) markedGroup320

private theorem markedGroup336 : spatialGroup 447 16=3820491961 := by decide +kernel

private theorem through336 : (∑ i∈Ico 111 463,spatial i)=58368255879 :=
  @append_spatial 447 16 54547763918 3820491961 through320 (by decide) markedGroup336

private theorem markedGroup352 : spatialGroup 463 16=4813278177 := by decide +kernel

private theorem through352 : (∑ i∈Ico 111 479,spatial i)=63181534056 :=
  @append_spatial 463 16 58368255879 4813278177 through336 (by decide) markedGroup352

private theorem markedGroup368 : spatialGroup 479 16=6112139040 := by decide +kernel

private theorem through368 : (∑ i∈Ico 111 495,spatial i)=69293673096 :=
  @append_spatial 479 16 63181534056 6112139040 through352 (by decide) markedGroup368

private theorem markedGroup384 : spatialGroup 495 16=8290728412 := by decide +kernel

private theorem through384 : (∑ i∈Ico 111 511,spatial i)=77584401508 :=
  @append_spatial 495 16 69293673096 8290728412 through368 (by decide) markedGroup384

private theorem markedGroup400 : spatialGroup 511 14=11188567061 := by decide +kernel

private theorem through400 : (∑ i∈Ico 111 525,spatial i)=88772968569 :=
  @append_spatial 511 14 77584401508 11188567061 through384 (by decide) markedGroup400

theorem spatial_total_exact : (∑ i∈Ico 111 525,spatial i)=88772968569 :=
  through400

theorem spatial_total : (∑ i∈Ico 111 525,spatial i) ≤ spatialLimit 1108 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H1108
