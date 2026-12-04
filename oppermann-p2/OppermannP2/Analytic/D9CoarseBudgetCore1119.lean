import OppermannP2.Analytic.D9CoarseProfiles1119
import OppermannP2.Analytic.D9TerminalNumbers1119

/-! The normalized spatial debit for both half windows at height 1119. -/

namespace OppermannP2.D9Terminal.H1119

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
  markedWordWithEarly anchor i (level i) (skip i) (densityWord i) (methodAt i)

theorem spatial_sound {n A i : ℕ} (theta : Theta4) (hn : 1999 ≤ n)
    (hA : A=n^2 ∨ A=n*(n+1)) (score : (2:ℕ)^4476≤(n^2+2*n)^4) (hi : i∈Ico 113 531) :
    |halfTentRectangle n A (upperModuli 452 (level i)) (primesInBit anchor i) sieveSign (weight 2206)| ≤
      value (spatial i)*halfTableVolume n 452 := by
  rw [spatial, markedWordWithEarly_eq (skip_fits i) (fun _ inside => methodAt_early inside)]
  obtain ⟨valid, choices⟩ := method_checked hi
  apply marked_sound theta (by decide : 160 ≤ anchor.cutoff) hn hA score (show i ∈ anchor.bits from hi)
    valid (densityWord i) (methodAt i) ?_ choices
  intro r hr
  have live : r < (level i+3)/4-2 := by
    have h := (mem_Icc.mp hr).2
    unfold lastBit at h
    omega
  have upper : level i ≤ 4*((level i+3)/4) := by omega
  exact modulus_count anchor (by decide) live upper physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

noncomputable def spatialGroup (start count : ℕ) : ℕ :=
  ((List.range' start count).map spatial).sum

theorem spatialGroup_eq (start count : ℕ) :
    (∑ i∈Ico start (start+count),spatial i)=spatialGroup start count := by
  rw [spatialGroup,←List.sum_toFinset _ List.nodup_range',List.toFinset_range'_1]

theorem join_spatial_words {start mid stop x y : ℕ}
    (left : start ≤ mid) (right : mid ≤ stop)
    (low : (∑ i∈Ico start mid,spatial i)=x) (high : (∑ i∈Ico mid stop,spatial i)=y) :
    (∑ i∈Ico start stop,spatial i)=x+y := by
  rw [← sum_Ico_consecutive spatial left right,low,high]

theorem append_spatial_words {start mid count x y : ℕ}
    (left : start ≤ mid) (low : (∑ i∈Ico start mid,spatial i)=x)
    (high : spatialGroup mid count=y) : (∑ i∈Ico start (mid+count),spatial i)=x+y :=
  join_spatial_words left (Nat.le_add_right _ _) low ((spatialGroup_eq mid count).trans high)

#print axioms spatial_sound

end OppermannP2.D9Terminal.H1119
