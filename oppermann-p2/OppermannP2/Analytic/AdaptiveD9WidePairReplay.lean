import OppermannP2.Analytic.AdaptiveD9OuterCoefficients
import OppermannP2.Analytic.AdaptivePackedAdvance
import OppermannP2.Analytic.AdaptiveProfileSeeds

/-! Directed harmonic errors and ordinary support continue through pair
cutoff 280 using the global D4 prime packets after 248. -/

namespace OppermannP2.AdaptiveD9WidePairReplay

open Finset LegendreP2 Rosser.Groups DyadicRosserSchedule BlockSieve
open AdaptiveReplay (Orders choose rows primePrefix prefix_disjoint)
open AdaptiveSupport AdaptiveBracket AdaptiveWords
open AdaptivePackedStep (Masks MasksCorrect Output)
open AdaptivePackedAdvance (advance)
open HalfTable.Packed (Rows read)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open private empty_of_zero prefix_succ prefix_zero mem_prefix from OppermannP2.Analytic.AdaptiveReplay
open private advance_sound rowWord_agrees from OppermannP2.Analytic.AdaptivePackedAdvance
open AdaptiveProfileSeeds (ordinary_seed)

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000

abbrev limit : ℕ := 280

def coefficient (v : ℕ) : ℕ → ℕ := (widePacket v).ell

def errorKind (v : ℕ) : Output := .error (widePacket v).rho (widePacket v).fail

theorem advance_agrees {K start count : ℕ} {leftMask rightMask : ℕ → Masks}
    {leftCoeff rightCoeff : AdaptiveProfiles.Coefficients} {leftKind rightKind : ℕ → Output}
    (input : Rows)
    (same : ∀ v, start < v → v ≤ start+count →
      leftMask v = rightMask v ∧ leftCoeff v = rightCoeff v ∧ leftKind v = rightKind v) :
    advance K leftMask leftCoeff leftKind start count input =
      advance K rightMask rightCoeff rightKind start count input := by
  induction count with
  | zero => rfl
  | succ count ih =>
    obtain ⟨hMask,hCoeff,hKind⟩ := same (start+count+1) (by omega) (by omega)
    rw [advance.eq_2,advance.eq_2,ih (fun v hv top => same v hv (by omega))]
    simp only [hMask,hCoeff,hKind]

private theorem outer_active : ∀ t : Fin 32, (packet (249+t.val)).ell 1 ≠ 0 := by
  decide +kernel

private theorem empty_of_gate (root : ThetaRoot) {v : ℕ} (hv : 0 < v) (cap : v ≤ limit)
    (empty : (packet v).ell 1 = 0) : bucket v = ∅ := by
  change v ≤ 280 at cap
  by_cases early : v ≤ 248
  · exact empty_of_zero root hv early empty
  · have live := outer_active ⟨v-249, by omega⟩
    rw [show 249+(v-249)=v by omega] at live
    exact (live empty).elim

theorem brackets (root : ThetaRoot) (orders : Orders) {v : ℕ} (cap : v ≤ limit) :
    Brackets (primePrefix v) (rows orders v) := by
  induction v with
  | zero => simpa only [prefix_zero,rows] using initial_brackets
  | succ v ih =>
    have prev := ih (by omega)
    rw [rows,prefix_succ v]
    split_ifs with skip
    · simpa only [empty_of_gate root (Nat.succ_pos _) cap skip,union_empty] using prev
    · apply chosenUpdate_sound (prefix_disjoint v)
        (fun _ h => (mem_prefix.mp h).1) (fun _ h => ((in_bucket (Nat.succ_pos v)).mp h).1)
        (fun _ h => ((in_bucket (Nat.succ_pos v)).mp h).2) prev
      intro b j
      have spec := AdaptiveReplay.choose_sound orders (v+1) b j
      cases h : choose orders (v+1) b j with
      | none => simpa only [h] using spec
      | some order =>
        rw [h] at spec
        exact ⟨spec.1,spec.2.1⟩

def stepError (orders : Orders) (v : ℕ) (prev : Bool → ℕ → ℕ) (b : Bool) (j : ℕ) : ℕ :=
  if (packet v).ell 1 = 0 then prev b j else
    match choose orders v b j with
    | none => unit
    | some order => errorWord (widePacket v).ell prev (widePacket v).rho ((widePacket v).fail (order+1)) v b j order

def error (orders : Orders) : ℕ → Bool → ℕ → ℕ
  | 0 => fun _ _ => 0
  | v+1 => stepError orders (v+1) (error orders v)

theorem error_sound (theta : Theta4) (root : ThetaRoot) (orders : Orders) {v : ℕ} (cap : v ≤ limit)
    (b : Bool) (j : ℕ) :
    direction b * (AdaptiveSupport.harmonic (rows orders v b j) - V (primePrefix v)) ≤
      V (primePrefix v) * value (error orders v b j) := by
  change v ≤ 280 at cap
  induction v generalizing b j with
  | zero => simp [prefix_zero, rows, error, value, AdaptiveSupport.harmonic, divisor, V]
  | succ v ih =>
    have old := brackets root orders (show v ≤ 280 by omega)
    rw [rows,error,stepError,prefix_succ v]
    by_cases skip : (packet (v+1)).ell 1 = 0
    · simp only [ite_eq_left skip, empty_of_gate root (Nat.succ_pos _) cap skip, union_empty]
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
        obtain ⟨mass, rho, failure⟩ := AdaptiveD9OuterCoefficients.step_coefficients theta root (by omega : v+1 ≤ 386) valid.2.2
        simpa only [chosenUpdate, selected] using
          errorWord_sound (v := v+1) (level := j) (prefix_disjoint v)
            (fun _ h => (mem_prefix.mp h).1) (fun _ h => ((in_bucket (Nat.succ_pos v)).mp h).1)
            valid.1 old (widePacket (v+1)).ell (error orders v) (widePacket (v+1)).rho
            ((widePacket (v+1)).fail (order+1)) mass rho failure (fun next i => ih next i (by omega))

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
        (fun w => AdaptiveWords.mulWord (w + (widePacket v).fail (order+1)) (widePacket v).rho)
        (rowWord_agrees (v := v) (b := b) (order := order) (coeff := (widePacket v).ell) inside agrees)

theorem ordinary_support (theta : Theta4) (root : ThetaRoot) (orders : Orders)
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
            (brackets root orders (show v ≤ 280 by omega))
            (fun p => inv_nonneg.mpr (Nat.cast_nonneg p)) (DeficitSupport.slackPrice_nonneg 0 k)
            (coefficient (v+1)) (AdaptiveProfiles.profile orders coefficient (AdaptiveProfileSeeds.ordinary k) v)
            (fun i hi => by
              change Elementary.e _ _ _ ≤ _
              rw [←Elementary.coeff_eq]
              exact (AdaptiveD9OuterCoefficients.packet_sound theta root (by omega : v+1 ≤ 386)).coeff i (by
                have bound := mem_range.mp hi
                omega)) (fun next i => ih next i (by omega))

#print axioms error_sound
#print axioms ordinary_support

end OppermannP2.AdaptiveD9WidePairReplay
