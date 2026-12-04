import OppermannP2.Analytic.D9CoarseProfiles1085
import OppermannP2.Analytic.D9TerminalNumbers1085

/-! The normalized spatial debit for both half windows at height 1085. -/

namespace OppermannP2.D9Terminal.H1085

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
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^4340≤(n^2+2*n)^4) (hi : i∈Ico 109 514) :
    |halfTentRectangle n A (upperModuli 438 (level i)) (primesInBit anchor i) sieveSign (weight 2138)| ≤
      value (spatial i)*halfTableVolume n 438 := by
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

private theorem append_spatial {first count a b : ℕ} (prior : (∑ i∈Ico (109:ℕ) first,spatial i)=a)
    (bound : (109:ℕ) ≤ first) (word : spatialGroup first count=b) :
    (∑ i∈Ico (109:ℕ) (first+count),spatial i)=a+b := by
  rw [← sum_Ico_consecutive spatial bound (Nat.le_add_right _ _),prior,spatialGroup_eq,word]


private theorem markedGroup0 : spatialGroup 109 16=638586220 := by decide +kernel

private theorem through0 : (∑ i∈Ico 109 125,spatial i)=638586220 :=
  @append_spatial 109 16 0 638586220 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 125 16=727095866 := by decide +kernel

private theorem through16 : (∑ i∈Ico 109 141,spatial i)=1365682086 :=
  @append_spatial 125 16 638586220 727095866 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 141 16=710912256 := by decide +kernel

private theorem through32 : (∑ i∈Ico 109 157,spatial i)=2076594342 :=
  @append_spatial 141 16 1365682086 710912256 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 157 16=762025977 := by decide +kernel

private theorem through48 : (∑ i∈Ico 109 173,spatial i)=2838620319 :=
  @append_spatial 157 16 2076594342 762025977 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 173 16=1265870136 := by decide +kernel

private theorem through64 : (∑ i∈Ico 109 189,spatial i)=4104490455 :=
  @append_spatial 173 16 2838620319 1265870136 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 189 16=1635481095 := by decide +kernel

private theorem through80 : (∑ i∈Ico 109 205,spatial i)=5739971550 :=
  @append_spatial 189 16 4104490455 1635481095 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 205 16=2063149465 := by decide +kernel

private theorem through96 : (∑ i∈Ico 109 221,spatial i)=7803121015 :=
  @append_spatial 205 16 5739971550 2063149465 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 221 16=2636868512 := by decide +kernel

private theorem through112 : (∑ i∈Ico 109 237,spatial i)=10439989527 :=
  @append_spatial 221 16 7803121015 2636868512 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 237 16=3375579708 := by decide +kernel

private theorem through128 : (∑ i∈Ico 109 253,spatial i)=13815569235 :=
  @append_spatial 237 16 10439989527 3375579708 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 253 16=4365799542 := by decide +kernel

private theorem through144 : (∑ i∈Ico 109 269,spatial i)=18181368777 :=
  @append_spatial 253 16 13815569235 4365799542 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 269 16=4819080148 := by decide +kernel

private theorem through160 : (∑ i∈Ico 109 285,spatial i)=23000448925 :=
  @append_spatial 269 16 18181368777 4819080148 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 285 16=4619939052 := by decide +kernel

private theorem through176 : (∑ i∈Ico 109 301,spatial i)=27620387977 :=
  @append_spatial 285 16 23000448925 4619939052 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 301 16=3587560240 := by decide +kernel

private theorem through192 : (∑ i∈Ico 109 317,spatial i)=31207948217 :=
  @append_spatial 301 16 27620387977 3587560240 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 317 16=3629754370 := by decide +kernel

private theorem through208 : (∑ i∈Ico 109 333,spatial i)=34837702587 :=
  @append_spatial 317 16 31207948217 3629754370 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 333 16=3647883079 := by decide +kernel

private theorem through224 : (∑ i∈Ico 109 349,spatial i)=38485585666 :=
  @append_spatial 333 16 34837702587 3647883079 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 349 16=3413684162 := by decide +kernel

private theorem through240 : (∑ i∈Ico 109 365,spatial i)=41899269828 :=
  @append_spatial 349 16 38485585666 3413684162 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 365 16=3184294048 := by decide +kernel

private theorem through256 : (∑ i∈Ico 109 381,spatial i)=45083563876 :=
  @append_spatial 365 16 41899269828 3184294048 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 381 16=3279506179 := by decide +kernel

private theorem through272 : (∑ i∈Ico 109 397,spatial i)=48363070055 :=
  @append_spatial 381 16 45083563876 3279506179 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 397 16=3116665404 := by decide +kernel

private theorem through288 : (∑ i∈Ico 109 413,spatial i)=51479735459 :=
  @append_spatial 397 16 48363070055 3116665404 through272 (by decide) markedGroup288

private theorem markedGroup304 : spatialGroup 413 16=2863052026 := by decide +kernel

private theorem through304 : (∑ i∈Ico 109 429,spatial i)=54342787485 :=
  @append_spatial 413 16 51479735459 2863052026 through288 (by decide) markedGroup304

private theorem markedGroup320 : spatialGroup 429 16=3231644564 := by decide +kernel

private theorem through320 : (∑ i∈Ico 109 445,spatial i)=57574432049 :=
  @append_spatial 429 16 54342787485 3231644564 through304 (by decide) markedGroup320

private theorem markedGroup336 : spatialGroup 445 16=4704442662 := by decide +kernel

private theorem through336 : (∑ i∈Ico 109 461,spatial i)=62278874711 :=
  @append_spatial 445 16 57574432049 4704442662 through320 (by decide) markedGroup336

private theorem markedGroup352 : spatialGroup 461 16=5454497869 := by decide +kernel

private theorem through352 : (∑ i∈Ico 109 477,spatial i)=67733372580 :=
  @append_spatial 461 16 62278874711 5454497869 through336 (by decide) markedGroup352

private theorem markedGroup368 : spatialGroup 477 16=7184974092 := by decide +kernel

private theorem through368 : (∑ i∈Ico 109 493,spatial i)=74918346672 :=
  @append_spatial 477 16 67733372580 7184974092 through352 (by decide) markedGroup368

private theorem markedGroup384 : spatialGroup 493 16=10591180617 := by decide +kernel

private theorem through384 : (∑ i∈Ico 109 509,spatial i)=85509527289 :=
  @append_spatial 493 16 74918346672 10591180617 through368 (by decide) markedGroup384

private theorem markedGroup400 : spatialGroup 509 5=4747093416 := by decide +kernel

private theorem through400 : (∑ i∈Ico 109 514,spatial i)=90256620705 :=
  @append_spatial 509 5 85509527289 4747093416 through384 (by decide) markedGroup400

theorem spatial_total_exact : (∑ i∈Ico 109 514,spatial i)=90256620705 :=
  through400

theorem spatial_total : (∑ i∈Ico 109 514,spatial i) ≤ spatialLimit 1085 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H1085
