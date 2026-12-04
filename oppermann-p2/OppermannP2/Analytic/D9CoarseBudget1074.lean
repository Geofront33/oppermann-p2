import OppermannP2.Analytic.D9CoarseProfiles1074
import OppermannP2.Analytic.D9TerminalNumbers1074

/-! The normalized spatial debit for both half windows at height 1074. -/

namespace OppermannP2.D9Terminal.H1074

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
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^4296≤(n^2+2*n)^4) (hi : i∈Ico 108 508) :
    |halfTentRectangle n A (upperModuli 434 (level i)) (primesInBit anchor i) sieveSign (weight 2116)| ≤
      value (spatial i)*halfTableVolume n 434 := by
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

private theorem append_spatial {first count a b : ℕ} (prior : (∑ i∈Ico (108:ℕ) first,spatial i)=a)
    (bound : (108:ℕ) ≤ first) (word : spatialGroup first count=b) :
    (∑ i∈Ico (108:ℕ) (first+count),spatial i)=a+b := by
  rw [← sum_Ico_consecutive spatial bound (Nat.le_add_right _ _),prior,spatialGroup_eq,word]


private theorem markedGroup0 : spatialGroup 108 16=727203673 := by decide +kernel

private theorem through0 : (∑ i∈Ico 108 124,spatial i)=727203673 :=
  @append_spatial 108 16 0 727203673 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 124 16=734090612 := by decide +kernel

private theorem through16 : (∑ i∈Ico 108 140,spatial i)=1461294285 :=
  @append_spatial 124 16 727203673 734090612 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 140 16=717689079 := by decide +kernel

private theorem through32 : (∑ i∈Ico 108 156,spatial i)=2178983364 :=
  @append_spatial 140 16 1461294285 717689079 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 156 16=852874907 := by decide +kernel

private theorem through48 : (∑ i∈Ico 108 172,spatial i)=3031858271 :=
  @append_spatial 156 16 2178983364 852874907 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 172 16=1319361729 := by decide +kernel

private theorem through64 : (∑ i∈Ico 108 188,spatial i)=4351220000 :=
  @append_spatial 172 16 3031858271 1319361729 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 188 16=1704482287 := by decide +kernel

private theorem through80 : (∑ i∈Ico 108 204,spatial i)=6055702287 :=
  @append_spatial 188 16 4351220000 1704482287 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 204 16=2154177978 := by decide +kernel

private theorem through96 : (∑ i∈Ico 108 220,spatial i)=8209880265 :=
  @append_spatial 204 16 6055702287 2154177978 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 220 16=2760049340 := by decide +kernel

private theorem through112 : (∑ i∈Ico 108 236,spatial i)=10969929605 :=
  @append_spatial 220 16 8209880265 2760049340 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 236 16=3548721887 := by decide +kernel

private theorem through128 : (∑ i∈Ico 108 252,spatial i)=14518651492 :=
  @append_spatial 236 16 10969929605 3548721887 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 252 16=4435617921 := by decide +kernel

private theorem through144 : (∑ i∈Ico 108 268,spatial i)=18954269413 :=
  @append_spatial 252 16 14518651492 4435617921 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 268 16=4997602286 := by decide +kernel

private theorem through160 : (∑ i∈Ico 108 284,spatial i)=23951871699 :=
  @append_spatial 268 16 18954269413 4997602286 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 284 16=4511497499 := by decide +kernel

private theorem through176 : (∑ i∈Ico 108 300,spatial i)=28463369198 :=
  @append_spatial 284 16 23951871699 4511497499 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 300 16=3872876168 := by decide +kernel

private theorem through192 : (∑ i∈Ico 108 316,spatial i)=32336245366 :=
  @append_spatial 300 16 28463369198 3872876168 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 316 16=3641227089 := by decide +kernel

private theorem through208 : (∑ i∈Ico 108 332,spatial i)=35977472455 :=
  @append_spatial 316 16 32336245366 3641227089 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 332 16=3417635880 := by decide +kernel

private theorem through224 : (∑ i∈Ico 108 348,spatial i)=39395108335 :=
  @append_spatial 332 16 35977472455 3417635880 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 348 16=3565380395 := by decide +kernel

private theorem through240 : (∑ i∈Ico 108 364,spatial i)=42960488730 :=
  @append_spatial 348 16 39395108335 3565380395 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 364 16=3423380060 := by decide +kernel

private theorem through256 : (∑ i∈Ico 108 380,spatial i)=46383868790 :=
  @append_spatial 364 16 42960488730 3423380060 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 380 16=3160780414 := by decide +kernel

private theorem through272 : (∑ i∈Ico 108 396,spatial i)=49544649204 :=
  @append_spatial 380 16 46383868790 3160780414 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 396 16=3113957171 := by decide +kernel

private theorem through288 : (∑ i∈Ico 108 412,spatial i)=52658606375 :=
  @append_spatial 396 16 49544649204 3113957171 through272 (by decide) markedGroup288

private theorem markedGroup304 : spatialGroup 412 16=2958973512 := by decide +kernel

private theorem through304 : (∑ i∈Ico 108 428,spatial i)=55617579887 :=
  @append_spatial 412 16 52658606375 2958973512 through288 (by decide) markedGroup304

private theorem markedGroup320 : spatialGroup 428 16=3428433155 := by decide +kernel

private theorem through320 : (∑ i∈Ico 108 444,spatial i)=59046013042 :=
  @append_spatial 428 16 55617579887 3428433155 through304 (by decide) markedGroup320

private theorem markedGroup336 : spatialGroup 444 16=4944992311 := by decide +kernel

private theorem through336 : (∑ i∈Ico 108 460,spatial i)=63991005353 :=
  @append_spatial 444 16 59046013042 4944992311 through320 (by decide) markedGroup336

private theorem markedGroup352 : spatialGroup 460 16=6144161632 := by decide +kernel

private theorem through352 : (∑ i∈Ico 108 476,spatial i)=70135166985 :=
  @append_spatial 460 16 63991005353 6144161632 through336 (by decide) markedGroup352

private theorem markedGroup368 : spatialGroup 476 16=8107625902 := by decide +kernel

private theorem through368 : (∑ i∈Ico 108 492,spatial i)=78242792887 :=
  @append_spatial 476 16 70135166985 8107625902 through352 (by decide) markedGroup368

private theorem markedGroup384 : spatialGroup 492 16=12535693456 := by decide +kernel

private theorem through384 : (∑ i∈Ico 108 508,spatial i)=90778486343 :=
  @append_spatial 492 16 78242792887 12535693456 through368 (by decide) markedGroup384

theorem spatial_total_exact : (∑ i∈Ico 108 508,spatial i)=90778486343 :=
  through384

theorem spatial_total : (∑ i∈Ico 108 508,spatial i) ≤ spatialLimit 1074 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H1074
