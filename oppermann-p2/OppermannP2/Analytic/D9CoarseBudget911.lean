import OppermannP2.Analytic.D9CoarseProfiles911
import OppermannP2.Analytic.D9TerminalNumbers911

/-! The normalized spatial debit for both half windows at height 911. -/

namespace OppermannP2.D9Terminal.H911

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
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^3644≤(n^2+2*n)^4) (hi : i∈Ico 92 426) :
    |halfTentRectangle n A (upperModuli 368 (level i)) (primesInBit anchor i) sieveSign (weight 1785)| ≤
      value (spatial i)*halfTableVolume n 368 := by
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


private theorem markedGroup0 : spatialGroup 92 16=823970173 := by decide +kernel

private theorem through0 : (∑ i∈Ico 92 108,spatial i)=823970173 :=
  @append_spatial 92 16 0 823970173 (by simp only [Ico_self,sum_empty]) (by decide) markedGroup0

private theorem markedGroup16 : spatialGroup 108 16=798690636 := by decide +kernel

private theorem through16 : (∑ i∈Ico 92 124,spatial i)=1622660809 :=
  @append_spatial 108 16 823970173 798690636 through0 (by decide) markedGroup16

private theorem markedGroup32 : spatialGroup 124 16=846804962 := by decide +kernel

private theorem through32 : (∑ i∈Ico 92 140,spatial i)=2469465771 :=
  @append_spatial 124 16 1622660809 846804962 through16 (by decide) markedGroup32

private theorem markedGroup48 : spatialGroup 140 16=1661130493 := by decide +kernel

private theorem through48 : (∑ i∈Ico 92 156,spatial i)=4130596264 :=
  @append_spatial 140 16 2469465771 1661130493 through32 (by decide) markedGroup48

private theorem markedGroup64 : spatialGroup 156 16=2376019106 := by decide +kernel

private theorem through64 : (∑ i∈Ico 92 172,spatial i)=6506615370 :=
  @append_spatial 156 16 4130596264 2376019106 through48 (by decide) markedGroup64

private theorem markedGroup80 : spatialGroup 172 16=3155702350 := by decide +kernel

private theorem through80 : (∑ i∈Ico 92 188,spatial i)=9662317720 :=
  @append_spatial 172 16 6506615370 3155702350 through64 (by decide) markedGroup80

private theorem markedGroup96 : spatialGroup 188 16=4240845365 := by decide +kernel

private theorem through96 : (∑ i∈Ico 92 204,spatial i)=13903163085 :=
  @append_spatial 188 16 9662317720 4240845365 through80 (by decide) markedGroup96

private theorem markedGroup112 : spatialGroup 204 16=5741816249 := by decide +kernel

private theorem through112 : (∑ i∈Ico 92 220,spatial i)=19644979334 :=
  @append_spatial 204 16 13903163085 5741816249 through96 (by decide) markedGroup112

private theorem markedGroup128 : spatialGroup 220 16=6949556431 := by decide +kernel

private theorem through128 : (∑ i∈Ico 92 236,spatial i)=26594535765 :=
  @append_spatial 220 16 19644979334 6949556431 through112 (by decide) markedGroup128

private theorem markedGroup144 : spatialGroup 236 16=6297719725 := by decide +kernel

private theorem through144 : (∑ i∈Ico 92 252,spatial i)=32892255490 :=
  @append_spatial 236 16 26594535765 6297719725 through128 (by decide) markedGroup144

private theorem markedGroup160 : spatialGroup 252 16=5324495540 := by decide +kernel

private theorem through160 : (∑ i∈Ico 92 268,spatial i)=38216751030 :=
  @append_spatial 252 16 32892255490 5324495540 through144 (by decide) markedGroup160

private theorem markedGroup176 : spatialGroup 268 16=5141717180 := by decide +kernel

private theorem through176 : (∑ i∈Ico 92 284,spatial i)=43358468210 :=
  @append_spatial 268 16 38216751030 5141717180 through160 (by decide) markedGroup176

private theorem markedGroup192 : spatialGroup 284 16=4937603065 := by decide +kernel

private theorem through192 : (∑ i∈Ico 92 300,spatial i)=48296071275 :=
  @append_spatial 284 16 43358468210 4937603065 through176 (by decide) markedGroup192

private theorem markedGroup208 : spatialGroup 300 16=4718921761 := by decide +kernel

private theorem through208 : (∑ i∈Ico 92 316,spatial i)=53014993036 :=
  @append_spatial 300 16 48296071275 4718921761 through192 (by decide) markedGroup208

private theorem markedGroup224 : spatialGroup 316 16=4627055802 := by decide +kernel

private theorem through224 : (∑ i∈Ico 92 332,spatial i)=57642048838 :=
  @append_spatial 316 16 53014993036 4627055802 through208 (by decide) markedGroup224

private theorem markedGroup240 : spatialGroup 332 16=4305689764 := by decide +kernel

private theorem through240 : (∑ i∈Ico 92 348,spatial i)=61947738602 :=
  @append_spatial 332 16 57642048838 4305689764 through224 (by decide) markedGroup240

private theorem markedGroup256 : spatialGroup 348 16=3766455742 := by decide +kernel

private theorem through256 : (∑ i∈Ico 92 364,spatial i)=65714194344 :=
  @append_spatial 348 16 61947738602 3766455742 through240 (by decide) markedGroup256

private theorem markedGroup272 : spatialGroup 364 16=5421940398 := by decide +kernel

private theorem through272 : (∑ i∈Ico 92 380,spatial i)=71136134742 :=
  @append_spatial 364 16 65714194344 5421940398 through256 (by decide) markedGroup272

private theorem markedGroup288 : spatialGroup 380 16=7147561790 := by decide +kernel

private theorem through288 : (∑ i∈Ico 92 396,spatial i)=78283696532 :=
  @append_spatial 380 16 71136134742 7147561790 through272 (by decide) markedGroup288

private theorem markedGroup304 : spatialGroup 396 16=9796823266 := by decide +kernel

private theorem through304 : (∑ i∈Ico 92 412,spatial i)=88080519798 :=
  @append_spatial 396 16 78283696532 9796823266 through288 (by decide) markedGroup304

private theorem markedGroup320 : spatialGroup 412 14=12573294332 := by decide +kernel

private theorem through320 : (∑ i∈Ico 92 426,spatial i)=100653814130 :=
  @append_spatial 412 14 88080519798 12573294332 through304 (by decide) markedGroup320

theorem spatial_total_exact : (∑ i∈Ico 92 426,spatial i)=100653814130 :=
  through320

theorem spatial_total : (∑ i∈Ico 92 426,spatial i) ≤ spatialLimit 911 := by
  rw [spatial_total_exact]
  decide +kernel


#print axioms spatial_sound
#print axioms spatial_total

end OppermannP2.D9Terminal.H911
