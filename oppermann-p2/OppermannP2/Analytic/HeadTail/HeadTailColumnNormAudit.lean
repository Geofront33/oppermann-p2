import OppermannP2.Analytic.HeadTail.HeadTailLowPartitionAudit
import OppermannP2.Analytic.HeadTail.HeadTailDisjointAudit
import OppermannP2.Analytic.ScoreSievePhysicalPackets

/-! In a fixed dyadic rectangle, mark and middle parity are properties
of the physical column. They stay disjoint after division by a fixed fold. -/

namespace OppermannP2.HeadTailColumnNorm

open Finset Real TentTailCount ScoreSievePhysicalAxes ScoreSievePhysicalPackets
open ScoreSieveShiftedAssembly ScoreSieveCoprime HeadTailDisjointAudit

noncomputable section

def columnTag (n c : ℕ) : Bool × Bool :=
  (markChecked (mark n c), decide ((columnWord n c).length % 2 = 0))

theorem columnTag_encode {n s : ℕ} {terminal : ℕ → ℤ} {a : MarkedAxes}
    (large : 3 ≤ cutoff n) (ha : a ∈ HeadTailLowPartition.source n s terminal) :
    columnTag n (encode a).2 = (markChecked a.1, decide ((primeWord a.2.2).length % 2 = 0)) := by
  have valid := admissible_at large (mem_filter.mp ha).1
  have recovered := decode_encode valid (ordinarySet_primes _)
  have mark_read := congrArg Prod.fst recovered
  have middle_read := congrArg (fun x : MarkedAxes => x.2.2) recovered
  change mark n (encode a).2 = a.1 at mark_read
  have middle_word : columnWord n (encode a).2 = primeWord a.2.2 := congrArg primeWord middle_read
  rw [columnTag, mark_read, middle_word]

theorem quotient_label {ι : Type*} [DecidableEq ι] {columns : Finset ℕ} {label : ℕ → ι}
    {e j : ℕ} {g : ι} (ep : 0 < e)
    (member : j ∈ dividedAxis (columns.filter fun c => label c = g) e) :
    j ∈ dividedAxis columns e ∧ label (e*j) = g := by
  have hit := (mem_dividedAxis ep).mp member
  obtain ⟨base, tag⟩ := mem_filter.mp hit
  exact ⟨(mem_dividedAxis ep).mpr base, tag⟩

theorem tail_norm (n : ℕ) (columns : Finset ℕ) {e : ℕ} (ep : 0 < e) {scale : ℝ} (scale0 : 0 ≤ scale) :
    (∑ g : Bool × Bool, modeWeight g.1 * sqrt (scale *
      ∑ x ∈ dividedAxis (columns.filter fun c => columnTag n c = g) e, 1/(x:ℝ)^2)) ≤
      1.644 * sqrt (scale * ∑ x ∈ dividedAxis columns e, 1/(x:ℝ)^2) :=
  grouped_reciprocal_norm (dividedAxis columns e)
    (fun g => dividedAxis (columns.filter fun c => columnTag n c = g) e)
    (fun j => columnTag n (e*j)) scale0 (fun _ _ => quotient_label ep)

theorem head_norm (n : ℕ) (columns : Finset ℕ) {e : ℕ} (ep : 0 < e) {scale : ℝ} (scale0 : 0 ≤ scale) :
    (∑ b : Bool, modeWeight b * sqrt (scale *
      ∑ x ∈ dividedAxis (columns.filter fun c => (columnTag n c).1 = b) e, 1/(x:ℝ)^2)) ≤
      1.162075 * sqrt (scale * ∑ x ∈ dividedAxis columns e, 1/(x:ℝ)^2) := by
  have norm := labelled_quadratic_norm (univ : Finset Bool) (dividedAxis columns e)
    (fun b => dividedAxis (columns.filter fun c => (columnTag n c).1 = b) e)
    (fun j => (columnTag n (e*j)).1) (fun j => 1/(j:ℝ)^2) modeWeight scale0 (fun _ _ => by positivity)
    (fun _ _ _ => quotient_label ep)
  refine norm.trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  apply (sqrt_le_left (by norm_num)).mpr
  simp [modeWeight]
  norm_num

#print axioms columnTag_encode
#print axioms tail_norm
#print axioms head_norm

end
end OppermannP2.HeadTailColumnNorm
