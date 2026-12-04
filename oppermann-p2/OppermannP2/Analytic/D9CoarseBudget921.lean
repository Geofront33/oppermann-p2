import OppermannP2.Analytic.D9CoarseProfiles921
import OppermannP2.Analytic.D9TerminalNumbers921

/-! The normalized spatial debit for both half windows at height 921. -/

namespace OppermannP2.D9Terminal.H921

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
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^3684≤(n^2+2*n)^4) (hi : i∈Ico 93 430) :
    |halfTentRectangle n A (upperModuli 372 (level i)) (primesInBit anchor i) sieveSign (weight 1804)| ≤
      value (spatial i)*halfTableVolume n 372 := by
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

private theorem append_spatial {first count a b : ℕ} (prior : (∑ i∈Ico (93:ℕ) first,spatial i)=a)
    (bound : (93:ℕ) ≤ first) (word : spatialGroup first count=b) :
    (∑ i∈Ico (93:ℕ) (first+count),spatial i)=a+b := by
  rw [← sum_Ico_consecutive spatial bound (Nat.le_add_right _ _),prior,spatialGroup_eq,word]


private theorem markedGroup0 : spatialGroup 93 16=818646067 := by decide +kernel

private theorem through0 : (∑ i∈Ico 93 109,spatial i)=818646067 :=
  @append_spatial 93 16 0 818646067 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 109 16=793639120 := by decide +kernel

private theorem through16 : (∑ i∈Ico 93 125,spatial i)=1612285187 :=
  @append_spatial 109 16 818646067 793639120 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 125 16=821297597 := by decide +kernel

private theorem through32 : (∑ i∈Ico 93 141,spatial i)=2433582784 :=
  @append_spatial 125 16 1612285187 821297597 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 141 16=1622871423 := by decide +kernel

private theorem through48 : (∑ i∈Ico 93 157,spatial i)=4056454207 :=
  @append_spatial 141 16 2433582784 1622871423 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 157 16=2287638333 := by decide +kernel

private theorem through64 : (∑ i∈Ico 93 173,spatial i)=6344092540 :=
  @append_spatial 157 16 4056454207 2287638333 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 173 16=2937723101 := by decide +kernel

private theorem through80 : (∑ i∈Ico 93 189,spatial i)=9281815641 :=
  @append_spatial 173 16 6344092540 2937723101 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 189 16=3932128303 := by decide +kernel

private theorem through96 : (∑ i∈Ico 93 205,spatial i)=13213943944 :=
  @append_spatial 189 16 9281815641 3932128303 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 205 16=5473788529 := by decide +kernel

private theorem through112 : (∑ i∈Ico 93 221,spatial i)=18687732473 :=
  @append_spatial 205 16 13213943944 5473788529 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 221 16=6521157106 := by decide +kernel

private theorem through128 : (∑ i∈Ico 93 237,spatial i)=25208889579 :=
  @append_spatial 221 16 18687732473 6521157106 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 237 16=6423903571 := by decide +kernel

private theorem through144 : (∑ i∈Ico 93 253,spatial i)=31632793150 :=
  @append_spatial 237 16 25208889579 6423903571 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 253 16=4922427220 := by decide +kernel

private theorem through160 : (∑ i∈Ico 93 269,spatial i)=36555220370 :=
  @append_spatial 253 16 31632793150 4922427220 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 269 16=5117484921 := by decide +kernel

private theorem through176 : (∑ i∈Ico 93 285,spatial i)=41672705291 :=
  @append_spatial 269 16 36555220370 5117484921 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 285 16=4911843970 := by decide +kernel

private theorem through192 : (∑ i∈Ico 93 301,spatial i)=46584549261 :=
  @append_spatial 285 16 41672705291 4911843970 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 301 16=4533923578 := by decide +kernel

private theorem through208 : (∑ i∈Ico 93 317,spatial i)=51118472839 :=
  @append_spatial 301 16 46584549261 4533923578 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 317 16=4309598493 := by decide +kernel

private theorem through224 : (∑ i∈Ico 93 333,spatial i)=55428071332 :=
  @append_spatial 317 16 51118472839 4309598493 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 333 16=4349249100 := by decide +kernel

private theorem through240 : (∑ i∈Ico 93 349,spatial i)=59777320432 :=
  @append_spatial 333 16 55428071332 4349249100 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 349 16=3823160359 := by decide +kernel

private theorem through256 : (∑ i∈Ico 93 365,spatial i)=63600480791 :=
  @append_spatial 349 16 59777320432 3823160359 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 365 16=4804121212 := by decide +kernel

private theorem through272 : (∑ i∈Ico 93 381,spatial i)=68404602003 :=
  @append_spatial 365 16 63600480791 4804121212 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 381 16=6908138791 := by decide +kernel

private theorem through288 : (∑ i∈Ico 93 397,spatial i)=75312740794 :=
  @append_spatial 381 16 68404602003 6908138791 through272 (by decide) markedGroup288

private theorem markedGroup304 : spatialGroup 397 16=8654347931 := by decide +kernel

private theorem through304 : (∑ i∈Ico 93 413,spatial i)=83967088725 :=
  @append_spatial 397 16 75312740794 8654347931 through288 (by decide) markedGroup304

private theorem markedGroup320 : spatialGroup 413 16=12860607278 := by decide +kernel

private theorem through320 : (∑ i∈Ico 93 429,spatial i)=96827696003 :=
  @append_spatial 413 16 83967088725 12860607278 through304 (by decide) markedGroup320

private theorem markedGroup336 : spatialGroup 429 1=1041781665 := by decide +kernel

private theorem through336 : (∑ i∈Ico 93 430,spatial i)=97869477668 :=
  @append_spatial 429 1 96827696003 1041781665 through320 (by decide) markedGroup336

theorem spatial_total_exact : (∑ i∈Ico 93 430,spatial i)=97869477668 :=
  through336

theorem spatial_total : (∑ i∈Ico 93 430,spatial i) ≤ spatialLimit 921 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H921
