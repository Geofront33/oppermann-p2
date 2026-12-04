import OppermannP2.Analytic.D9CoarseProfiles906
import OppermannP2.Analytic.D9TerminalNumbers906

/-! The normalized spatial debit for both half windows at height 906. -/

namespace OppermannP2.D9Terminal.H906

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
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^3624≤(n^2+2*n)^4) (hi : i∈Ico 91 423) :
    |halfTentRectangle n A (upperModuli 366 (level i)) (primesInBit anchor i) sieveSign (weight 1775)| ≤
      value (spatial i)*halfTableVolume n 366 := by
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


private theorem markedGroup0 : spatialGroup 91 16=806052544 := by decide +kernel

private theorem through0 : (∑ i∈Ico 91 107,spatial i)=806052544 :=
  @append_spatial 91 16 0 806052544 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 107 16=801983085 := by decide +kernel

private theorem through16 : (∑ i∈Ico 91 123,spatial i)=1608035629 :=
  @append_spatial 107 16 806052544 801983085 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 123 16=845326211 := by decide +kernel

private theorem through32 : (∑ i∈Ico 91 139,spatial i)=2453361840 :=
  @append_spatial 123 16 1608035629 845326211 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 139 16=1633251293 := by decide +kernel

private theorem through48 : (∑ i∈Ico 91 155,spatial i)=4086613133 :=
  @append_spatial 139 16 2453361840 1633251293 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 155 16=2392544048 := by decide +kernel

private theorem through64 : (∑ i∈Ico 91 171,spatial i)=6479157181 :=
  @append_spatial 155 16 4086613133 2392544048 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 171 16=3083968465 := by decide +kernel

private theorem through80 : (∑ i∈Ico 91 187,spatial i)=9563125646 :=
  @append_spatial 171 16 6479157181 3083968465 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 187 16=4251350776 := by decide +kernel

private theorem through96 : (∑ i∈Ico 91 203,spatial i)=13814476422 :=
  @append_spatial 187 16 9563125646 4251350776 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 203 16=5771467559 := by decide +kernel

private theorem through112 : (∑ i∈Ico 91 219,spatial i)=19585943981 :=
  @append_spatial 203 16 13814476422 5771467559 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 219 16=6598046281 := by decide +kernel

private theorem through128 : (∑ i∈Ico 91 235,spatial i)=26183990262 :=
  @append_spatial 219 16 19585943981 6598046281 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 235 16=6316498046 := by decide +kernel

private theorem through144 : (∑ i∈Ico 91 251,spatial i)=32500488308 :=
  @append_spatial 235 16 26183990262 6316498046 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 251 16=5198085543 := by decide +kernel

private theorem through160 : (∑ i∈Ico 91 267,spatial i)=37698573851 :=
  @append_spatial 251 16 32500488308 5198085543 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 267 16=5184764518 := by decide +kernel

private theorem through176 : (∑ i∈Ico 91 283,spatial i)=42883338369 :=
  @append_spatial 267 16 37698573851 5184764518 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 283 16=4975672621 := by decide +kernel

private theorem through192 : (∑ i∈Ico 91 299,spatial i)=47859010990 :=
  @append_spatial 283 16 42883338369 4975672621 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 299 16=4744060499 := by decide +kernel

private theorem through208 : (∑ i∈Ico 91 315,spatial i)=52603071489 :=
  @append_spatial 299 16 47859010990 4744060499 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 315 16=4342445259 := by decide +kernel

private theorem through224 : (∑ i∈Ico 91 331,spatial i)=56945516748 :=
  @append_spatial 315 16 52603071489 4342445259 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 331 16=4458007584 := by decide +kernel

private theorem through240 : (∑ i∈Ico 91 347,spatial i)=61403524332 :=
  @append_spatial 331 16 56945516748 4458007584 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 347 16=3983508452 := by decide +kernel

private theorem through256 : (∑ i∈Ico 91 363,spatial i)=65387032784 :=
  @append_spatial 347 16 61403524332 3983508452 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 363 16=5811967533 := by decide +kernel

private theorem through272 : (∑ i∈Ico 91 379,spatial i)=71199000317 :=
  @append_spatial 363 16 65387032784 5811967533 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 379 16=7317376425 := by decide +kernel

private theorem through288 : (∑ i∈Ico 91 395,spatial i)=78516376742 :=
  @append_spatial 379 16 71199000317 7317376425 through272 (by decide) markedGroup288

private theorem markedGroup304 : spatialGroup 395 16=10178797770 := by decide +kernel

private theorem through304 : (∑ i∈Ico 91 411,spatial i)=88695174512 :=
  @append_spatial 395 16 78516376742 10178797770 through288 (by decide) markedGroup304

private theorem markedGroup320 : spatialGroup 411 12=10735650783 := by decide +kernel

private theorem through320 : (∑ i∈Ico 91 423,spatial i)=99430825295 :=
  @append_spatial 411 12 88695174512 10735650783 through304 (by decide) markedGroup320

theorem spatial_total_exact : (∑ i∈Ico 91 423,spatial i)=99430825295 :=
  through320

theorem spatial_total : (∑ i∈Ico 91 423,spatial i) ≤ spatialLimit 906 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H906
