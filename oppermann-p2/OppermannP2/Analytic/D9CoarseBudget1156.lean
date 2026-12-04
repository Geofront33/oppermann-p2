import OppermannP2.Analytic.D9CoarseProfiles1156
import OppermannP2.Analytic.D9TerminalNumbers1156

/-! The normalized spatial debit for both half windows at height 1156. -/

namespace OppermannP2.D9Terminal.H1156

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
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^4624≤(n^2+2*n)^4) (hi : i∈Ico 116 549) :
    |halfTentRectangle n A (upperModuli 467 (level i)) (primesInBit anchor i) sieveSign (weight 2280)| ≤
      value (spatial i)*halfTableVolume n 467 := by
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

private theorem append_spatial {first count a b : ℕ} (prior : (∑ i∈Ico (116:ℕ) first,spatial i)=a)
    (bound : (116:ℕ) ≤ first) (word : spatialGroup first count=b) :
    (∑ i∈Ico (116:ℕ) (first+count),spatial i)=a+b := by
  rw [← sum_Ico_consecutive spatial bound (Nat.le_add_right _ _),prior,spatialGroup_eq,word]


private theorem markedGroup0 : spatialGroup 116 16=495588228 := by decide +kernel

private theorem through0 : (∑ i∈Ico 116 132,spatial i)=495588228 :=
  @append_spatial 116 16 0 495588228 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 132 16=502208693 := by decide +kernel

private theorem through16 : (∑ i∈Ico 116 148,spatial i)=997796921 :=
  @append_spatial 132 16 495588228 502208693 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 148 16=491122100 := by decide +kernel

private theorem through32 : (∑ i∈Ico 116 164,spatial i)=1488919021 :=
  @append_spatial 148 16 997796921 491122100 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 164 16=515774072 := by decide +kernel

private theorem through48 : (∑ i∈Ico 116 180,spatial i)=2004693093 :=
  @append_spatial 164 16 1488919021 515774072 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 180 16=994563118 := by decide +kernel

private theorem through64 : (∑ i∈Ico 116 196,spatial i)=2999256211 :=
  @append_spatial 180 16 2004693093 994563118 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 196 16=1329905005 := by decide +kernel

private theorem through80 : (∑ i∈Ico 116 212,spatial i)=4329161216 :=
  @append_spatial 196 16 2999256211 1329905005 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 212 16=1619378153 := by decide +kernel

private theorem through96 : (∑ i∈Ico 116 228,spatial i)=5948539369 :=
  @append_spatial 212 16 4329161216 1619378153 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 228 16=2044653440 := by decide +kernel

private theorem through112 : (∑ i∈Ico 116 244,spatial i)=7993192809 :=
  @append_spatial 228 16 5948539369 2044653440 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 244 16=2600644650 := by decide +kernel

private theorem through128 : (∑ i∈Ico 116 260,spatial i)=10593837459 :=
  @append_spatial 244 16 7993192809 2600644650 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 260 16=3331907316 := by decide +kernel

private theorem through144 : (∑ i∈Ico 116 276,spatial i)=13925744775 :=
  @append_spatial 260 16 10593837459 3331907316 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 276 16=4114136343 := by decide +kernel

private theorem through160 : (∑ i∈Ico 116 292,spatial i)=18039881118 :=
  @append_spatial 276 16 13925744775 4114136343 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 292 16=4325302636 := by decide +kernel

private theorem through176 : (∑ i∈Ico 116 308,spatial i)=22365183754 :=
  @append_spatial 292 16 18039881118 4325302636 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 308 16=3737527648 := by decide +kernel

private theorem through192 : (∑ i∈Ico 116 324,spatial i)=26102711402 :=
  @append_spatial 308 16 22365183754 3737527648 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 324 16=3263526231 := by decide +kernel

private theorem through208 : (∑ i∈Ico 116 340,spatial i)=29366237633 :=
  @append_spatial 324 16 26102711402 3263526231 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 340 16=3192500266 := by decide +kernel

private theorem through224 : (∑ i∈Ico 116 356,spatial i)=32558737899 :=
  @append_spatial 340 16 29366237633 3192500266 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 356 16=2999391720 := by decide +kernel

private theorem through240 : (∑ i∈Ico 116 372,spatial i)=35558129619 :=
  @append_spatial 356 16 32558737899 2999391720 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 372 16=3027125225 := by decide +kernel

private theorem through256 : (∑ i∈Ico 116 388,spatial i)=38585254844 :=
  @append_spatial 372 16 35558129619 3027125225 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 388 16=2934697538 := by decide +kernel

private theorem through272 : (∑ i∈Ico 116 404,spatial i)=41519952382 :=
  @append_spatial 388 16 38585254844 2934697538 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 404 16=2828727094 := by decide +kernel

private theorem through288 : (∑ i∈Ico 116 420,spatial i)=44348679476 :=
  @append_spatial 404 16 41519952382 2828727094 through272 (by decide) markedGroup288

private theorem markedGroup304 : spatialGroup 420 16=2708105827 := by decide +kernel

private theorem through304 : (∑ i∈Ico 116 436,spatial i)=47056785303 :=
  @append_spatial 420 16 44348679476 2708105827 through288 (by decide) markedGroup304

private theorem markedGroup320 : spatialGroup 436 16=2593474908 := by decide +kernel

private theorem through320 : (∑ i∈Ico 116 452,spatial i)=49650260211 :=
  @append_spatial 436 16 47056785303 2593474908 through304 (by decide) markedGroup320

private theorem markedGroup336 : spatialGroup 452 16=2410675137 := by decide +kernel

private theorem through336 : (∑ i∈Ico 116 468,spatial i)=52060935348 :=
  @append_spatial 452 16 49650260211 2410675137 through320 (by decide) markedGroup336

private theorem markedGroup352 : spatialGroup 468 16=3481015265 := by decide +kernel

private theorem through352 : (∑ i∈Ico 116 484,spatial i)=55541950613 :=
  @append_spatial 468 16 52060935348 3481015265 through336 (by decide) markedGroup352

private theorem markedGroup368 : spatialGroup 484 16=4478239408 := by decide +kernel

private theorem through368 : (∑ i∈Ico 116 500,spatial i)=60020190021 :=
  @append_spatial 484 16 55541950613 4478239408 through352 (by decide) markedGroup368

private theorem markedGroup384 : spatialGroup 500 16=5441136238 := by decide +kernel

private theorem through384 : (∑ i∈Ico 116 516,spatial i)=65461326259 :=
  @append_spatial 500 16 60020190021 5441136238 through368 (by decide) markedGroup384

private theorem markedGroup400 : spatialGroup 516 16=7177046966 := by decide +kernel

private theorem through400 : (∑ i∈Ico 116 532,spatial i)=72638373225 :=
  @append_spatial 516 16 65461326259 7177046966 through384 (by decide) markedGroup400

private theorem markedGroup416 : spatialGroup 532 16=11311023896 := by decide +kernel

private theorem through416 : (∑ i∈Ico 116 548,spatial i)=83949397121 :=
  @append_spatial 532 16 72638373225 11311023896 through400 (by decide) markedGroup416

private theorem markedGroup432 : spatialGroup 548 1=942940624 := by decide +kernel

private theorem through432 : (∑ i∈Ico 116 549,spatial i)=84892337745 :=
  @append_spatial 548 1 83949397121 942940624 through416 (by decide) markedGroup432

theorem spatial_total_exact : (∑ i∈Ico 116 549,spatial i)=84892337745 :=
  through432

theorem spatial_total : (∑ i∈Ico 116 549,spatial i) ≤ spatialLimit 1156 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H1156
