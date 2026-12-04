import OppermannP2.Analytic.D9CoarseProfiles1096
import OppermannP2.Analytic.D9TerminalNumbers1096

/-! The normalized spatial debit for both half windows at height 1096. -/

namespace OppermannP2.D9Terminal.H1096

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
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^4384≤(n^2+2*n)^4) (hi : i∈Ico 110 519) :
    |halfTentRectangle n A (upperModuli 443 (level i)) (primesInBit anchor i) sieveSign (weight 2160)| ≤
      value (spatial i)*halfTableVolume n 443 := by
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

private theorem append_spatial {first count a b : ℕ} (prior : (∑ i∈Ico (110:ℕ) first,spatial i)=a)
    (bound : (110:ℕ) ≤ first) (word : spatialGroup first count=b) :
    (∑ i∈Ico (110:ℕ) (first+count),spatial i)=a+b := by
  rw [← sum_Ico_consecutive spatial bound (Nat.le_add_right _ _),prior,spatialGroup_eq,word]


private theorem markedGroup0 : spatialGroup 110 16=517841273 := by decide +kernel

private theorem through0 : (∑ i∈Ico 110 126,spatial i)=517841273 :=
  @append_spatial 110 16 0 517841273 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 126 16=700930182 := by decide +kernel

private theorem through16 : (∑ i∈Ico 110 142,spatial i)=1218771455 :=
  @append_spatial 126 16 517841273 700930182 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 142 16=711215606 := by decide +kernel

private theorem through32 : (∑ i∈Ico 110 158,spatial i)=1929987061 :=
  @append_spatial 142 16 1218771455 711215606 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 158 16=783469472 := by decide +kernel

private theorem through48 : (∑ i∈Ico 110 174,spatial i)=2713456533 :=
  @append_spatial 158 16 1929987061 783469472 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 174 16=1264357771 := by decide +kernel

private theorem through64 : (∑ i∈Ico 110 190,spatial i)=3977814304 :=
  @append_spatial 174 16 2713456533 1264357771 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 190 16=1572199889 := by decide +kernel

private theorem through80 : (∑ i∈Ico 110 206,spatial i)=5550014193 :=
  @append_spatial 190 16 3977814304 1572199889 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 206 16=1991520196 := by decide +kernel

private theorem through96 : (∑ i∈Ico 110 222,spatial i)=7541534389 :=
  @append_spatial 206 16 5550014193 1991520196 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 222 16=2603091590 := by decide +kernel

private theorem through112 : (∑ i∈Ico 110 238,spatial i)=10144625979 :=
  @append_spatial 222 16 7541534389 2603091590 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 238 16=3152922834 := by decide +kernel

private theorem through128 : (∑ i∈Ico 110 254,spatial i)=13297548813 :=
  @append_spatial 238 16 10144625979 3152922834 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 254 16=4195069873 := by decide +kernel

private theorem through144 : (∑ i∈Ico 110 270,spatial i)=17492618686 :=
  @append_spatial 254 16 13297548813 4195069873 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 270 16=4529321512 := by decide +kernel

private theorem through160 : (∑ i∈Ico 110 286,spatial i)=22021940198 :=
  @append_spatial 270 16 17492618686 4529321512 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 286 16=4495956760 := by decide +kernel

private theorem through176 : (∑ i∈Ico 110 302,spatial i)=26517896958 :=
  @append_spatial 286 16 22021940198 4495956760 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 302 16=3577991257 := by decide +kernel

private theorem through192 : (∑ i∈Ico 110 318,spatial i)=30095888215 :=
  @append_spatial 302 16 26517896958 3577991257 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 318 16=3620689211 := by decide +kernel

private theorem through208 : (∑ i∈Ico 110 334,spatial i)=33716577426 :=
  @append_spatial 318 16 30095888215 3620689211 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 334 16=3522171689 := by decide +kernel

private theorem through224 : (∑ i∈Ico 110 350,spatial i)=37238749115 :=
  @append_spatial 334 16 33716577426 3522171689 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 350 16=3291466202 := by decide +kernel

private theorem through240 : (∑ i∈Ico 110 366,spatial i)=40530215317 :=
  @append_spatial 350 16 37238749115 3291466202 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 366 16=3296787573 := by decide +kernel

private theorem through256 : (∑ i∈Ico 110 382,spatial i)=43827002890 :=
  @append_spatial 366 16 40530215317 3296787573 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 382 16=3063905592 := by decide +kernel

private theorem through272 : (∑ i∈Ico 110 398,spatial i)=46890908482 :=
  @append_spatial 382 16 43827002890 3063905592 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 398 16=3036941382 := by decide +kernel

private theorem through288 : (∑ i∈Ico 110 414,spatial i)=49927849864 :=
  @append_spatial 398 16 46890908482 3036941382 through272 (by decide) markedGroup288

private theorem markedGroup304 : spatialGroup 414 16=2975430869 := by decide +kernel

private theorem through304 : (∑ i∈Ico 110 430,spatial i)=52903280733 :=
  @append_spatial 414 16 49927849864 2975430869 through288 (by decide) markedGroup304

private theorem markedGroup320 : spatialGroup 430 16=2775909378 := by decide +kernel

private theorem through320 : (∑ i∈Ico 110 446,spatial i)=55679190111 :=
  @append_spatial 430 16 52903280733 2775909378 through304 (by decide) markedGroup320

private theorem markedGroup336 : spatialGroup 446 16=4213760725 := by decide +kernel

private theorem through336 : (∑ i∈Ico 110 462,spatial i)=59892950836 :=
  @append_spatial 446 16 55679190111 4213760725 through320 (by decide) markedGroup336

private theorem markedGroup352 : spatialGroup 462 16=5021495987 := by decide +kernel

private theorem through352 : (∑ i∈Ico 110 478,spatial i)=64914446823 :=
  @append_spatial 462 16 59892950836 5021495987 through336 (by decide) markedGroup352

private theorem markedGroup368 : spatialGroup 478 16=6601360636 := by decide +kernel

private theorem through368 : (∑ i∈Ico 110 494,spatial i)=71515807459 :=
  @append_spatial 478 16 64914446823 6601360636 through352 (by decide) markedGroup368

private theorem markedGroup384 : spatialGroup 494 16=9539693910 := by decide +kernel

private theorem through384 : (∑ i∈Ico 110 510,spatial i)=81055501369 :=
  @append_spatial 494 16 71515807459 9539693910 through368 (by decide) markedGroup384

private theorem markedGroup400 : spatialGroup 510 9=7769766263 := by decide +kernel

private theorem through400 : (∑ i∈Ico 110 519,spatial i)=88825267632 :=
  @append_spatial 510 9 81055501369 7769766263 through384 (by decide) markedGroup400

theorem spatial_total_exact : (∑ i∈Ico 110 519,spatial i)=88825267632 :=
  through400

theorem spatial_total : (∑ i∈Ico 110 519,spatial i) ≤ spatialLimit 1096 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H1096
