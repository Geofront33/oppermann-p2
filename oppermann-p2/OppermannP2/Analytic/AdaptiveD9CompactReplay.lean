import OppermannP2.Analytic.AdaptiveD9CompactPackets
import OppermannP2.Analytic.AdaptiveD9IntegratedSample

/-! The compact reciprocal prices control the same order plans for
signed errors and ordinary support. -/

namespace OppermannP2.AdaptiveD9CompactReplay

open Finset LegendreP2 Rosser.Groups DyadicRosserSchedule BlockSieve
open AdaptiveReplay (Orders choose rows primePrefix prefix_disjoint)
open AdaptiveSupport AdaptiveBracket AdaptiveWords
open AdaptivePackedStep (Masks MasksCorrect Output)
open AdaptivePackedAdvance (advance)
open HalfTable.Packed (Rows read)
open AdaptiveProfileSeeds (ordinary_seed)
open AdaptiveD9IntegratedBrackets (verified_brackets skip_iff)
open AdaptiveD9CompactPackets (sound_and_skip)
open private AdaptiveD9IntegratedSample.same_packet from OppermannP2.Analytic.AdaptiveD9IntegratedSample
open private prefix_succ prefix_zero mem_prefix from OppermannP2.Analytic.AdaptiveReplay
open private advance_sound rowWord_agrees from OppermannP2.Analytic.AdaptivePackedAdvance

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

abbrev limit : ℕ := 280

def coefficient (v : ℕ) : ℕ → ℕ := (AdaptiveD9CompactPackets.packet v).ell

def errorKind (v : ℕ) : Output := .error (AdaptiveD9CompactPackets.packet v).rho (AdaptiveD9CompactPackets.packet v).fail

theorem same_packet {v : ℕ} (hi : v ≤ 100) :
    AdaptiveD9CompactPackets.packet v = DyadicRosserSchedule.packet v := by
  unfold AdaptiveD9CompactPackets.packet
  rw [ite_eq_right (by omega : ¬(101 ≤ v ∧ v ≤ 112))]
  exact AdaptiveD9IntegratedSample.same_packet hi

noncomputable section

def stepError (orders : Orders) (v : ℕ) (prev : Bool → ℕ → ℕ) (b : Bool) (j : ℕ) : ℕ :=
  if (packet v).ell 1 = 0 then prev b j else
    match choose orders v b j with
    | none => unit
    | some order => errorWord (AdaptiveD9CompactPackets.packet v).ell prev (AdaptiveD9CompactPackets.packet v).rho ((AdaptiveD9CompactPackets.packet v).fail (order+1)) v b j order

def error (orders : Orders) : ℕ → Bool → ℕ → ℕ
  | 0 => fun _ _ => 0
  | v+1 => stepError orders (v+1) (error orders v)

theorem error_sound (orders : Orders) {v : ℕ} (cap : v ≤ limit)
    (b : Bool) (j : ℕ) :
    direction b * (AdaptiveSupport.harmonic (rows orders v b j) - V (primePrefix v)) ≤
      V (primePrefix v) * value (error orders v b j) := by
  change v ≤ 280 at cap
  induction v generalizing b j with
  | zero => simp [prefix_zero, rows, error, value, AdaptiveSupport.harmonic, divisor, V]
  | succ v ih =>
    have old := verified_brackets orders (show v ≤ 280 by omega)
    rw [rows,error,stepError,prefix_succ v]
    by_cases skip : (packet (v+1)).ell 1 = 0
    · simp only [ite_eq_left skip, (skip_iff TailPrimeInputsRH.rh CompactThetaCount.theta4 cap).mp skip, union_empty]
      exact ih b j (by omega)
    · simp only [ite_eq_right skip]
      have spec := AdaptiveReplay.choose_sound orders (v+1) b j
      cases selected : choose orders (v+1) b j with
      | none =>
        have down : b = false := by simpa only [selected] using spec
        subst b
        simp [chosenUpdate, selected, AdaptiveSupport.harmonic, value, direction]
      | some order =>
        have valid : validOrder b order ∧ order*(v+1) ≤ j ∧ order < 18 := by
          simpa only [selected] using spec
        have cert := (sound_and_skip (show v+1 ≤ 280 by omega)).1
        have mass : ∀ i ∈ range (order+1), coeff (bucket (v+1)) i ≤ value ((AdaptiveD9CompactPackets.packet (v+1)).ell i) :=
          fun i hi => cert.coeff i (by have := mem_range.mp hi; omega)
        have rho := cert.product
        have failure := cert.failure order valid.2.2
        simpa only [chosenUpdate, selected] using
          errorWord_sound (v := v+1) (level := j) (prefix_disjoint v)
            (fun _ h => (mem_prefix.mp h).1) (fun _ h => ((in_bucket (Nat.succ_pos v)).mp h).1)
            valid.1 old (AdaptiveD9CompactPackets.packet (v+1)).ell (error orders v) (AdaptiveD9CompactPackets.packet (v+1)).rho
            ((AdaptiveD9CompactPackets.packet (v+1)).fail (order+1)) mass rho failure (fun next i => ih next i (by omega))

theorem error_readout {K start count : ℕ} {masks : ℕ → Masks} {orders : Orders} {input output : Rows}
    (checked : advance K masks coefficient errorKind start count input = some output)
    (initial : ∀ b i, i < K → read input b i = error orders start b i)
    (correct : ∀ v, start < v → v ≤ start+count → MasksCorrect K v orders (masks v)) :
    ∀ b i, i < K → read output b i = error orders (start+count) b i := by
  apply advance_sound checked initial
  intro v hv top old out last agrees b i inside
  have expand : error orders v = stepError orders v (error orders (v-1)) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
    rfl
  rw [AdaptivePackedStep.step_get last inside (by omega) b (correct v hv top),expand]
  by_cases skip : (packet v).ell 1 = 0
  · simpa only [stepError,skip,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true] using agrees b i inside
  · have active : ((packet v).ell 1 != 0) = true := bne_iff_ne.mpr skip
    simp only [stepError,ite_eq_right skip,ite_eq_left active]
    cases choose orders v b i with
    | none => rfl
    | some order =>
      exact congrArg
        (fun w => AdaptiveWords.mulWord (w + (AdaptiveD9CompactPackets.packet v).fail (order+1)) (AdaptiveD9CompactPackets.packet v).rho)
        (rowWord_agrees (v := v) (b := b) (order := order) (coeff := (AdaptiveD9CompactPackets.packet v).ell) inside agrees)

theorem ordinary_support (orders : Orders)
    (k : ℕ) {v : ℕ} (cap : v ≤ limit) (b : Bool) (j : ℕ) :
    profileWeight (fun p => (p:ℝ)⁻¹) (DeficitSupport.slackPrice 0 k) j (rows orders v b j) ≤
      profileValue (AdaptiveProfiles.profile orders coefficient (AdaptiveProfileSeeds.ordinary k) v b j) := by
  change v ≤ 280 at cap
  induction v generalizing b j with
  | zero => simpa [rows,AdaptiveProfiles.profile,profileWeight] using ordinary_seed k b j
  | succ v ih =>
    rw [rows,AdaptiveProfiles.profile,AdaptiveProfiles.stepProfile]
    by_cases skip : (packet (v+1)).ell 1 = 0
    · simpa only [ite_eq_left skip] using ih b j (by omega)
    · simp only [ite_eq_right skip]
      have spec := AdaptiveReplay.choose_sound orders (v+1) b j
      cases selected : choose orders (v+1) b j with
      | none => simp [chosenUpdate,selected,profileWeight,profileValue]
      | some order =>
        have legal : validOrder b order ∧ order*(v+1) ≤ j ∧ order < 18 := by
          simpa only [selected] using spec
        simpa only [chosenUpdate,selected] using
          supportWord_sound (v := v+1) (level := j) (up := b) (order := order)
            (prefix_disjoint v) (fun _ hp => ((in_bucket (Nat.succ_pos v)).mp hp).2)
            (verified_brackets orders (show v ≤ 280 by omega))
            (fun p => inv_nonneg.mpr (Nat.cast_nonneg p)) (DeficitSupport.slackPrice_nonneg 0 k)
            (coefficient (v+1)) (AdaptiveProfiles.profile orders coefficient (AdaptiveProfileSeeds.ordinary k) v)
            (fun i hi => by
              change Elementary.e _ _ _ ≤ _
              rw [←Elementary.coeff_eq]
              exact ((sound_and_skip (by omega : v+1 ≤ 280)).1).coeff i (by
                have bound := mem_range.mp hi
                omega)) (fun next i => ih next i (by omega))

#print axioms error_sound
#print axioms error_readout
#print axioms ordinary_support

end

end OppermannP2.AdaptiveD9CompactReplay
