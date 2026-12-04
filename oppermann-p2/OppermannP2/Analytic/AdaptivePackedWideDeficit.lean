import OppermannP2.Analytic.AdaptivePackedWideDeficitData
import OppermannP2.Analytic.AdaptiveLaneDensity

namespace OppermannP2.AdaptivePackedWideDeficit

open Finset Real LegendreP2
open LegendreP2.BlockSieve (divisor)
open LegendreP2.FiniteSieve.SimdWords (digit)
open HalfTable (quarterPrefix)
open HalfTable.Packed (read)
open AdaptivePackedWidePlan (orders masksCorrect)
open AdaptiveProfileSeeds (deficit rate)
open AdaptivePackedAdvance (packSeed packSeed_get)
open AdaptiveSupport (profileWeight)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem seed_exists : (packSeed 833 (deficit true 2)).isSome = true := by decide +kernel

/-- All columns use exactly the same certified cubic moments and wide plan. -/
theorem agrees (b : Bool) {j : ℕ} (inside : j < 833) :
    AdaptiveProfiles.profile orders (AdaptiveProfileSeeds.deficitCoefficients true) (deficit true 2)
      190 b j = read row190 b j := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp seed_exists
  have source : ∀ b i, i < 833 →
      read input b i = AdaptiveProfiles.profile orders coefficients (deficit true 2) 0 b i := by
    intro sign i fit
    simpa only [input,hw,Option.getD_some,AdaptiveProfiles.profile] using packSeed_get hw sign fit
  have replay := AdaptivePackedAdvance.profile_sound replay_checked source
    (fun _ lo hi sign order _ fit => masksCorrect lo hi fit sign order) b j inside
  rw [coefficients_eq] at replay
  exact replay.symm

theorem support (root : ExplicitPrimeEstimates.ThetaRoot) (b : Bool) {j : ℕ} (inside : j < 833) :
    profileWeight (AdaptiveMoments.weight true) (DeficitSupport.slackPrice (rate true) 2) j
      (AdaptiveReplay.rows orders 190 b j) ≤ AdaptiveWords.profileValue (read row190 b j) := by
  have h := AdaptiveProfileSeeds.deficit_profile root orders true 2 (by decide : 190 ≤ 248) b j
  rwa [agrees b inside] at h

/-- The power-of-two conversion for slack two and deficit rate one.
The integer word is the only quantity needed by the marked geometry. -/
theorem density (root : ExplicitPrimeEstimates.ThetaRoot) (b : Bool) {j B : ℕ}
    (inside : j < 833) (hk : 2 ≤ B) (level : j ≤ 4*B) :
    ((AdaptiveLaneDensity.bin (AdaptiveReplay.rows orders 190 b j) (B-2)).card:ℝ) ≤
      BrunBudget.value (read row190 b j <<< 8) * ((2^(B-2):ℕ):ℝ) := by
  let rows := AdaptiveReplay.rows orders 190
  let D := AdaptiveLaneDensity.bin (rows b j) (B-2)
  have brackets : AdaptiveSupport.Brackets (quarterPrefix 190) rows := by
    have h := AdaptiveReplay.brackets root orders (by decide : 190 ≤ 248)
    rw [AdaptiveReplay.prefix_eq_primesBelow (by decide : 4 < 190)] at h
    exact h
  have prime (S : Finset ℕ) (hs : S ∈ rows b j) (p : ℕ) (hp : p ∈ S) : p.Prime :=
    (HalfTable.mem_quarterPrefix.mp ((brackets.supported b j S hs).1 hp)).1
  have score (S : Finset ℕ) (hs : S ∈ rows b j) :
      ∑ p ∈ S, CompletePrimes.score p ≤ j := (brackets.supported b j S hs).2
  have sub : D ⊆ (rows b j).image divisor := fun _ h => (mem_filter.mp h).1
  have box (d : ℕ) (hd : d∈D) : 2^(B-2) ≤ d ∧ d < 2^(B-2+1) := by
    have log : d.log2 = B-2 := (mem_filter.mp hd).2
    have positive : 0 < d := by
      obtain ⟨S,hs,rfl⟩ := mem_image.mp (sub hd)
      exact Finset.prod_pos (fun p hp => (prime S hs p hp).pos)
    exact ⟨log ▸ Nat.log2_self_le positive.ne_zero,
      log ▸ (Nat.log2_lt positive.ne_zero).mp (Nat.lt_succ_self _)⟩
  have raw := support root b inside
  have rateEq : rate true = (1:ℝ) := by norm_num [rate,AdaptiveMoments.degree]
  have weightEq : AdaptiveMoments.weight true =
      (fun p : ℕ => (p:ℝ)⁻¹ * (2:ℝ)^(-(1:ℝ)*DeficitSupport.primeDeficit p)) := by
    funext p
    norm_num [AdaptiveMoments.weight,AdaptiveMoments.degree]
  rw [rateEq,weightEq] at raw
  have profile :
      profileWeight (fun p => (p:ℝ)⁻¹ * (2:ℝ)^(-(1:ℝ)*DeficitSupport.primeDeficit p))
        (DeficitSupport.slackPrice 1 2) j (rows b j) ≤ AdaptiveWords.profileValue (read row190 b j) := by
    exact raw
  have compared := AdaptiveWords.densityWord_sound hk level (μ := 1) (by norm_num) prime score D sub box
    (read row190 b j) profile
  have head : (2:ℝ)^(4*(1:ℝ)*(2:ℕ)) * AdaptiveWords.profileValue (read row190 b j) =
      AdaptiveWords.profileValue (read row190 b j <<< 8) := by
    rw [show (4:ℝ)*1*((2:ℕ):ℝ) = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast,Nat.shiftLeft_eq]
    unfold AdaptiveWords.profileValue
    push_cast
    ring
  rw [head] at compared
  have scaled := (div_le_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^(B-2:ℕ))).mp compared
  simpa only [D,rows,AdaptiveWords.profileValue,BrunBudget.value,BrunBudget.unit,
    Nat.cast_pow,Nat.cast_ofNat] using scaled

set_option maxRecDepth 30000 in
theorem sample_words :
    read row190 true 828 = 6305 ∧
    read row190 true 832 <<< 8 = 1545472 ∧ read row190 true 492 <<< 8 = 64565504 := by
  decide +kernel

end OppermannP2.AdaptivePackedWideDeficit
