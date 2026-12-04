import OppermannP2.Analytic.TailA8NoPsiPackets
import OppermannP2.Analytic.AdaptiveD9WidePairReplay

/-! The integrated Chebyshev packets preserve the active prime groups of the
adaptive D9 support. Their analytic words can be used for a new replay. -/

namespace OppermannP2.AdaptiveD9IntegratedBrackets

open Finset LegendreP2 DyadicRosserSchedule DyadicBlockMachine BlockSieve Rosser.Groups
open LegendreP2.DyadicPrimeMass (Theta4)
open AdaptiveReplay (Orders choose rows primePrefix prefix_disjoint)
open AdaptiveBracket AdaptiveSupport AdaptiveWords
open TailA8Repriced.NoFinitePsi (hybridPacket packet_and_skip)
open private prefix_zero prefix_succ mem_prefix from OppermannP2.Analytic.AdaptiveReplay

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

private theorem active_checks : ∀ v : Fin 281,
    ((hybridPacket v).ell 1 = 0) ↔ ((packet v).ell 1 = 0) := by decide +kernel

theorem skip_iff (rh : RiemannHypothesis) (theta : Theta4) {v : ℕ} (cap : v ≤ 280) :
    (packet v).ell 1 = 0 ↔ bucket v = ∅ := by
  have gates := active_checks ⟨v,by omega⟩
  have correct := (packet_and_skip rh theta (by omega : v ≤ 8192)).2
  rw [←block_set,List.toFinset_eq_empty_iff]
  exact gates.symm.trans correct

theorem brackets (rh : RiemannHypothesis) (theta : Theta4) (orders : Orders) {v : ℕ} (cap : v ≤ 280) :
    Brackets (primePrefix v) (rows orders v) := by
  induction v with
  | zero => simpa only [prefix_zero,rows] using initial_brackets
  | succ v ih =>
    have prev := ih (by omega)
    rw [rows,prefix_succ v]
    split_ifs with skip
    · simpa only [(skip_iff rh theta cap).mp skip,union_empty] using prev
    · apply chosenUpdate_sound (prefix_disjoint v)
        (fun _ h => (mem_prefix.mp h).1) (fun _ h => ((in_bucket (Nat.succ_pos v)).mp h).1)
        (fun _ h => ((in_bucket (Nat.succ_pos v)).mp h).2) prev
      intro b j
      have spec := AdaptiveReplay.choose_sound orders (v+1) b j
      cases selected : choose orders (v+1) b j with
      | none => simpa only [selected] using spec
      | some order =>
        rw [selected] at spec
        exact ⟨spec.1,spec.2.1⟩

theorem original_packets_through100 (rh : RiemannHypothesis) (theta : Theta4)
    {v : ℕ} (cap : v ≤ 100) : (packet v).Sound (bucket v) := by
  have sound := (packet_and_skip rh theta (by omega : v ≤ 8192)).1
  simpa only [hybridPacket,ite_eq_right (by omega : ¬(101 ≤ v ∧ v ≤ 248)),
    widePacket,ite_eq_left (by omega : v ≤ 248)] using sound

theorem step_coefficients (rh : RiemannHypothesis) (theta : Theta4) {v order : ℕ}
    (cap : v ≤ 280) (legal : order < 18) :
    (∀ i ∈ range (order+1), coeff (bucket v) i ≤ value ((hybridPacket v).ell i)) ∧
    (V (bucket v))⁻¹ ≤ value (hybridPacket v).rho ∧
    (-1:ℝ)^order * (partialSum (bucket v) order - V (bucket v)) ≤
      value ((hybridPacket v).fail (order+1)) := by
  have sound := (packet_and_skip rh theta (by omega : v ≤ 8192)).1
  exact ⟨fun i hi => sound.coeff i (by have := mem_range.mp hi; omega),
    sound.product, sound.failure order legal⟩

theorem first_repriced_words :
    (packet 101).ell 1 = 2809703375241 ∧
    (hybridPacket 101).ell 1 = 2877313814877 := by
  decide +kernel

theorem first_repriced_coefficient (rh : RiemannHypothesis) (theta : Theta4) :
    coeff (bucket 101) 1 ≤ value 2877313814877 := by
  have signed := ((packet_and_skip rh theta (by decide : 101 ≤ 8192)).1).coeff 1 (by decide)
  exact Eq.mp (congrArg (fun word => coeff (bucket 101) 1 ≤ value word) first_repriced_words.2) signed

#print axioms brackets
#print axioms original_packets_through100
#print axioms first_repriced_coefficient

end OppermannP2.AdaptiveD9IntegratedBrackets
