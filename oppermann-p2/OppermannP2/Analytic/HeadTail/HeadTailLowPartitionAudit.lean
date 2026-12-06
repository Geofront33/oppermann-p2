import OppermannP2.Analytic.HeadTail.HeadTailRemainderBridgeAudit

/-! Partition the actual low-mark contribution once. Every shared shift
uses a subfamily of the boxes occupied at shift zero. -/

namespace OppermannP2.HeadTailLowPartition

open Finset TentTailCount ScoreSievePhysical ScoreSievePhysicalAxes ScoreSieveShiftedAssembly
open ScoreSieveShiftedMass (triangularMean shiftWidth)
open HeadTailHighMarkSupport (selected High)
open HeadTailHighMarkRemainder (payoff)
open HeadTailRemainderBridge (lowContribution)
open LegendreP2.FullScore (Cell)
open private mean_sum from OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
open scoped Classical

noncomputable section

def source (n s : ℕ) (terminal : ℕ → ℤ) : Finset MarkedAxes :=
  (selected n s terminal).filter (fun a => ¬ High (reference n) a.1)

theorem source_sub_zero (n s : ℕ) (terminal : ℕ → ℤ) : source n s terminal ⊆ source n 0 terminal := by
  intro a ha
  obtain ⟨member, low⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨?_, low⟩
  rw [selected, mem_supportAt] at member ⊢
  refine ⟨member.1, accepted_moduli_mono ?_ member.2.1, member.2.2⟩
  unfold capAt
  split <;> simpa only [Nat.sub_zero] using (Nat.sub_le _ s)

def boxIndex (a : MarkedAxes) : Cell := ((encode a).2.log2, (encode a).1.log2)

def boxes (n : ℕ) (terminal : ℕ → ℤ) : Finset Cell := (source n 0 terminal).image boxIndex

def boxSource (n s : ℕ) (terminal : ℕ → ℤ) (k : Cell) : Finset MarkedAxes :=
  (source n s terminal).filter (fun a => boxIndex a = k)

def boxContribution (n A B s : ℕ) (terminal : ℕ → ℤ) (k : Cell) : ℝ :=
  ∑ a ∈ boxSource n s terminal k, payoff n A B terminal a

theorem low_eq_sum_boxes (n A B s : ℕ) (terminal : ℕ → ℤ) :
    lowContribution n A B s terminal = ∑ k ∈ boxes n terminal, boxContribution n A B s terminal k := by
  exact (sum_fiberwise_of_maps_to
    (fun a ha => mem_image_of_mem boxIndex ((source_sub_zero n s terminal) ha))
    (payoff n A B terminal)).symm

theorem abs_mean_le_sum (n A B : ℕ) (terminal : ℕ → ℤ) :
    |triangularMean (shiftWidth (logReference n)) (fun s => lowContribution n A B s terminal)| ≤
      ∑ k ∈ boxes n terminal,
        |triangularMean (shiftWidth (logReference n)) (fun s => boxContribution n A B s terminal k)| := by
  rw [funext (fun s => low_eq_sum_boxes n A B s terminal), mean_sum]
  exact abs_sum_le_sum_abs _ _

#print axioms source_sub_zero
#print axioms low_eq_sum_boxes
#print axioms abs_mean_le_sum

end
end OppermannP2.HeadTailLowPartition
