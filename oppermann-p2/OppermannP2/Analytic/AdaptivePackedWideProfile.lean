import OppermannP2.Analytic.AdaptivePackedWideProfileData

namespace OppermannP2.AdaptivePackedWideProfile

open Finset
open HalfTable.Packed (Rows read)
open AdaptivePackedWidePlan (orders mask masksCorrect)
open AdaptiveProfileSeeds (ordinary ordinaryCoefficients)
open AdaptivePackedAdvance (packSeed packSeed_get)

noncomputable def table (k : ℕ) : Rows :=
  (#[
    (0,0),
    Slack01.row190, Slack02.row190, Slack03.row190,
    Slack04.row190, Slack05.row190, Slack06.row190,
    Slack07.row190, Slack08.row190, Slack09.row190,
    Slack10.row190, Slack11.row190, Slack12.row190,
    Slack13.row190, Slack14.row190, Slack15.row190] : Array Rows)[k]?.getD (0,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem seeds_checked :
    ∀ k : Fin 15, (packSeed 833 (ordinary (k.val+1))).isSome = true := by
  decide +kernel

private theorem terminal_at {k : ℕ} {row : Rows}
    (initial : (packSeed 833 (ordinary k)).isSome)
    (checked : AdaptivePackedAdvance.advance 833 (mask 833) ordinaryCoefficients outputKind 0 190 (input k) =
      some row) (b : Bool) {j : ℕ} (inside : j < 833) :
    AdaptiveProfiles.profile orders ordinaryCoefficients (ordinary k) 190 b j = read row b j := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp initial
  have source : ∀ b i, i < 833 →
      read (input k) b i = AdaptiveProfiles.profile orders ordinaryCoefficients (ordinary k) 0 b i := by
    intro sign i fit
    simpa only [input, hw, Option.getD_some, AdaptiveProfiles.profile] using packSeed_get hw sign fit
  exact (AdaptivePackedAdvance.profile_sound checked source
    (fun _ lo hi sign order _ fit => masksCorrect lo hi fit sign order) b j inside).symm

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem agrees {k j : ℕ} (slack : k ∈ Icc 1 15) (b : Bool) (inside : j < 833) :
    AdaptiveProfiles.profile orders ordinaryCoefficients (ordinary k) 190 b j =
      read (table k) b j := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp slack
  have initial : (packSeed 833 (ordinary k)).isSome := by
    simpa only [Nat.sub_add_cancel lo] using seeds_checked ⟨k-1, by omega⟩
  interval_cases k
  · exact terminal_at initial Slack01.replay_checked b inside
  · exact terminal_at initial Slack02.replay_checked b inside
  · exact terminal_at initial Slack03.replay_checked b inside
  · exact terminal_at initial Slack04.replay_checked b inside
  · exact terminal_at initial Slack05.replay_checked b inside
  · exact terminal_at initial Slack06.replay_checked b inside
  · exact terminal_at initial Slack07.replay_checked b inside
  · exact terminal_at initial Slack08.replay_checked b inside
  · exact terminal_at initial Slack09.replay_checked b inside
  · exact terminal_at initial Slack10.replay_checked b inside
  · exact terminal_at initial Slack11.replay_checked b inside
  · exact terminal_at initial Slack12.replay_checked b inside
  · exact terminal_at initial Slack13.replay_checked b inside
  · exact terminal_at initial Slack14.replay_checked b inside
  · exact terminal_at initial Slack15.replay_checked b inside

theorem support (root : ExplicitPrimeEstimates.ThetaRoot) {k j : ℕ}
    (slack : k ∈ Icc 1 15) (b : Bool) (inside : j < 833) :
    AdaptiveSupport.profileWeight (fun p => (p:ℝ)⁻¹) (DeficitSupport.slackPrice 0 k) j
      (AdaptiveReplay.rows orders 190 b j) ≤ AdaptiveWords.profileValue (read (table k) b j) := by
  have h := AdaptiveProfileSeeds.ordinary_profile root orders k (by decide : 190 ≤ 248) b j
  rwa [agrees slack b inside] at h

end OppermannP2.AdaptivePackedWideProfile
