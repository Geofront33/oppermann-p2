import OppermannP2.Analytic.D9CoarseProfiles829
import OppermannP2.Analytic.D9TerminalNumbers829

/-! The normalized spatial debit for both half windows at height 829. -/

namespace OppermannP2.D9Terminal.H829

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
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^3316≤(n^2+2*n)^4) (hi : i∈Ico 84 386) :
    |halfTentRectangle n A (upperModuli 336 (level i)) (primesInBit anchor i) sieveSign (weight 1628)| ≤
      value (spatial i)*halfTableVolume n 336 := by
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

private theorem append_spatial {first count a b : ℕ} (prior : (∑ i∈Ico (84:ℕ) first,spatial i)=a)
    (bound : (84:ℕ) ≤ first) (word : spatialGroup first count=b) :
    (∑ i∈Ico (84:ℕ) (first+count),spatial i)=a+b := by
  rw [← sum_Ico_consecutive spatial bound (Nat.le_add_right _ _),prior,spatialGroup_eq,word]


private theorem markedGroup0 : spatialGroup 84 16=628075325 := by decide +kernel

private theorem through0 : (∑ i∈Ico 84 100,spatial i)=628075325 :=
  @append_spatial 84 16 0 628075325 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 100 16=607504702 := by decide +kernel

private theorem through16 : (∑ i∈Ico 84 116,spatial i)=1235580027 :=
  @append_spatial 100 16 628075325 607504702 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 116 16=713160448 := by decide +kernel

private theorem through32 : (∑ i∈Ico 84 132,spatial i)=1948740475 :=
  @append_spatial 116 16 1235580027 713160448 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 132 16=1184819539 := by decide +kernel

private theorem through48 : (∑ i∈Ico 84 148,spatial i)=3133560014 :=
  @append_spatial 132 16 1948740475 1184819539 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 148 16=1580347851 := by decide +kernel

private theorem through64 : (∑ i∈Ico 84 164,spatial i)=4713907865 :=
  @append_spatial 148 16 3133560014 1580347851 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 164 16=2268087051 := by decide +kernel

private theorem through80 : (∑ i∈Ico 84 180,spatial i)=6981994916 :=
  @append_spatial 164 16 4713907865 2268087051 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 180 16=3016816854 := by decide +kernel

private theorem through96 : (∑ i∈Ico 84 196,spatial i)=9998811770 :=
  @append_spatial 180 16 6981994916 3016816854 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 196 16=3816044264 := by decide +kernel

private theorem through112 : (∑ i∈Ico 84 212,spatial i)=13814856034 :=
  @append_spatial 196 16 9998811770 3816044264 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 212 16=3581693996 := by decide +kernel

private theorem through128 : (∑ i∈Ico 84 228,spatial i)=17396550030 :=
  @append_spatial 212 16 13814856034 3581693996 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 228 16=2938605243 := by decide +kernel

private theorem through144 : (∑ i∈Ico 84 244,spatial i)=20335155273 :=
  @append_spatial 228 16 17396550030 2938605243 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 244 16=2724010330 := by decide +kernel

private theorem through160 : (∑ i∈Ico 84 260,spatial i)=23059165603 :=
  @append_spatial 244 16 20335155273 2724010330 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 260 16=2785715930 := by decide +kernel

private theorem through176 : (∑ i∈Ico 84 276,spatial i)=25844881533 :=
  @append_spatial 260 16 23059165603 2785715930 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 276 16=2638087996 := by decide +kernel

private theorem through192 : (∑ i∈Ico 84 292,spatial i)=28482969529 :=
  @append_spatial 276 16 25844881533 2638087996 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 292 16=2390475968 := by decide +kernel

private theorem through208 : (∑ i∈Ico 84 308,spatial i)=30873445497 :=
  @append_spatial 292 16 28482969529 2390475968 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 308 16=2224983810 := by decide +kernel

private theorem through224 : (∑ i∈Ico 84 324,spatial i)=33098429307 :=
  @append_spatial 308 16 30873445497 2224983810 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 324 16=2881241744 := by decide +kernel

private theorem through240 : (∑ i∈Ico 84 340,spatial i)=35979671051 :=
  @append_spatial 324 16 33098429307 2881241744 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 340 16=4328786650 := by decide +kernel

private theorem through256 : (∑ i∈Ico 84 356,spatial i)=40308457701 :=
  @append_spatial 340 16 35979671051 4328786650 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 356 16=5986511812 := by decide +kernel

private theorem through272 : (∑ i∈Ico 84 372,spatial i)=46294969513 :=
  @append_spatial 356 16 40308457701 5986511812 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 372 14=7699834392 := by decide +kernel

private theorem through288 : (∑ i∈Ico 84 386,spatial i)=53994803905 :=
  @append_spatial 372 14 46294969513 7699834392 through272 (by decide) markedGroup288

theorem spatial_total_exact : (∑ i∈Ico 84 386,spatial i)=53994803905 :=
  through288

theorem spatial_total : (∑ i∈Ico 84 386,spatial i) ≤ spatialLimit 829 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H829
