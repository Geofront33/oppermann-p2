import OppermannP2.Analytic.D9CoarseProfiles916
import OppermannP2.Analytic.D9TerminalNumbers916

/-! The normalized spatial debit for both half windows at height 916. -/

namespace OppermannP2.D9Terminal.H916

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
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^3664≤(n^2+2*n)^4) (hi : i∈Ico 92 428) :
    |halfTentRectangle n A (upperModuli 370 (level i)) (primesInBit anchor i) sieveSign (weight 1794)| ≤
      value (spatial i)*halfTableVolume n 370 := by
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

private theorem append_spatial {first count a b : ℕ} (prior : (∑ i∈Ico (92:ℕ) first,spatial i)=a)
    (bound : (92:ℕ) ≤ first) (word : spatialGroup first count=b) :
    (∑ i∈Ico (92:ℕ) (first+count),spatial i)=a+b := by
  rw [← sum_Ico_consecutive spatial bound (Nat.le_add_right _ _),prior,spatialGroup_eq,word]


private theorem markedGroup0 : spatialGroup 92 16=792089927 := by decide +kernel

private theorem through0 : (∑ i∈Ico 92 108,spatial i)=792089927 :=
  @append_spatial 92 16 0 792089927 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 108 16=796872432 := by decide +kernel

private theorem through16 : (∑ i∈Ico 92 124,spatial i)=1588962359 :=
  @append_spatial 108 16 792089927 796872432 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 124 16=820921451 := by decide +kernel

private theorem through32 : (∑ i∈Ico 92 140,spatial i)=2409883810 :=
  @append_spatial 124 16 1588962359 820921451 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 140 16=1592719011 := by decide +kernel

private theorem through48 : (∑ i∈Ico 92 156,spatial i)=4002602821 :=
  @append_spatial 140 16 2409883810 1592719011 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 156 16=2363601909 := by decide +kernel

private theorem through64 : (∑ i∈Ico 92 172,spatial i)=6366204730 :=
  @append_spatial 156 16 4002602821 2363601909 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 172 16=3035774187 := by decide +kernel

private theorem through80 : (∑ i∈Ico 92 188,spatial i)=9401978917 :=
  @append_spatial 172 16 6366204730 3035774187 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 188 16=4060345880 := by decide +kernel

private theorem through96 : (∑ i∈Ico 92 204,spatial i)=13462324797 :=
  @append_spatial 188 16 9401978917 4060345880 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 204 16=5347782382 := by decide +kernel

private theorem through112 : (∑ i∈Ico 92 220,spatial i)=18810107179 :=
  @append_spatial 204 16 13462324797 5347782382 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 220 16=6535504184 := by decide +kernel

private theorem through128 : (∑ i∈Ico 92 236,spatial i)=25345611363 :=
  @append_spatial 220 16 18810107179 6535504184 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 236 16=6137469003 := by decide +kernel

private theorem through144 : (∑ i∈Ico 92 252,spatial i)=31483080366 :=
  @append_spatial 236 16 25345611363 6137469003 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 252 16=5348088227 := by decide +kernel

private theorem through160 : (∑ i∈Ico 92 268,spatial i)=36831168593 :=
  @append_spatial 252 16 31483080366 5348088227 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 268 16=4968580175 := by decide +kernel

private theorem through176 : (∑ i∈Ico 92 284,spatial i)=41799748768 :=
  @append_spatial 268 16 36831168593 4968580175 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 284 16=4773314723 := by decide +kernel

private theorem through192 : (∑ i∈Ico 92 300,spatial i)=46573063491 :=
  @append_spatial 284 16 41799748768 4773314723 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 300 16=4573769665 := by decide +kernel

private theorem through208 : (∑ i∈Ico 92 316,spatial i)=51146833156 :=
  @append_spatial 300 16 46573063491 4573769665 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 316 16=4505068737 := by decide +kernel

private theorem through224 : (∑ i∈Ico 92 332,spatial i)=55651901893 :=
  @append_spatial 316 16 51146833156 4505068737 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 332 16=4366215517 := by decide +kernel

private theorem through240 : (∑ i∈Ico 92 348,spatial i)=60018117410 :=
  @append_spatial 332 16 55651901893 4366215517 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 348 16=3649617822 := by decide +kernel

private theorem through256 : (∑ i∈Ico 92 364,spatial i)=63667735232 :=
  @append_spatial 348 16 60018117410 3649617822 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 364 16=4869886662 := by decide +kernel

private theorem through272 : (∑ i∈Ico 92 380,spatial i)=68537621894 :=
  @append_spatial 364 16 63667735232 4869886662 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 380 16=6896923488 := by decide +kernel

private theorem through288 : (∑ i∈Ico 92 396,spatial i)=75434545382 :=
  @append_spatial 380 16 68537621894 6896923488 through272 (by decide) markedGroup288

private theorem markedGroup304 : spatialGroup 396 16=8985379537 := by decide +kernel

private theorem through304 : (∑ i∈Ico 92 412,spatial i)=84419924919 :=
  @append_spatial 396 16 75434545382 8985379537 through288 (by decide) markedGroup304

private theorem markedGroup320 : spatialGroup 412 16=13550909096 := by decide +kernel

private theorem through320 : (∑ i∈Ico 92 428,spatial i)=97970834015 :=
  @append_spatial 412 16 84419924919 13550909096 through304 (by decide) markedGroup320

theorem spatial_total_exact : (∑ i∈Ico 92 428,spatial i)=97970834015 :=
  through320

theorem spatial_total : (∑ i∈Ico 92 428,spatial i) ≤ spatialLimit 916 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H916
