import OppermannP2.Analytic.HeadTail.PrefixPhysicalAudit
import OppermannP2.Analytic.HeadTail.PrefixFootprintAudit
import OppermannP2.Analytic.ScoreSieveDyadicPartition
import OppermannP2.Analytic.ScoreSieveShiftedCount

/-! Partition the actual shifted remainder on a fixed set of dyadic boxes.
The support used for each score assignment is independent of the shift. -/

namespace OppermannP2.PrefixAssembly

open Finset Real TentTailCount ScoreSieveFirstLayer ScoreSievePhysicalAxes ScoreSievePhysical
open ScoreSieveShiftedAssembly ScoreSieveShiftedMass ScoreSieveDyadicBudget
open ScoreSieveAverage
open ScoreSieveWordMasks (actualKey)
open PrefixPhysical
open LegendreP2.FullScore (Cell)

noncomputable section

inductive Branch
  | crossed | pure | small
  deriving DecidableEq

instance : Fintype Branch := ⟨{.crossed, .pure, .small}, by intro b; cases b <;> simp⟩

def target (n : ℕ) : ℝ := (7 / 80 : ℝ) * logReference n

def source (n : ℕ) (terminal : ℕ → ℤ) (s : ℕ) : Finset MarkedAxes :=
  supportAt (reference n) terminal (ScoreSieveLevels.base (logReference n) - s)
    (fun p => ScoreSieveLevels.marked (logReference n) p - s)
    (prefixSelector (target n)) (actualKey terminal)

def support (n : ℕ) (terminal : ℕ → ℤ) (s : ℕ) : Finset Cell :=
  physicalSupport (source n terminal s)

def branchOf (n : ℕ) (p : Cell) : Branch := by
  classical
  exact if (p.2.log2 : ℝ) * log 2 < (1 / 10 : ℝ) * logReference n then .small
    else if target n ≤ ((primeWord (decode (ordinarySet (reference n)) p).2.1).map cost).sum then
      .crossed else .pure

def branchSupport (n : ℕ) (terminal : ℕ → ℤ) (s : ℕ) (b : Branch) : Finset Cell :=
  (support n terminal s).filter (fun p => branchOf n p = b)

def boxes (n : ℕ) (terminal : ℕ → ℤ) (b : Branch) : Finset Cell :=
  occupied (branchSupport n terminal 0 b)

def payoff (n A B : ℕ) (terminal : ℕ → ℤ) (m c : ℕ) : ℝ :=
  weightAt (reference n) (prefixSelector (target n)) (actualKey terminal)
    (decode (ordinarySet (reference n)) (m,c)) * ScoreSieveOddTent.discrepancy (B - A) A (m*c)

def boxPiece (n A B : ℕ) (terminal : ℕ → ℤ) (s : ℕ) (b : Branch) (k : Cell) : ℝ :=
  ∑ m ∈ oddAxis k.1, ∑ c ∈ oddAxis k.2,
    if (m,c) ∈ branchSupport n terminal s b then payoff n A B terminal m c else 0

theorem source_subset (n : ℕ) (terminal : ℕ → ℤ) (s : ℕ) :
    source n terminal s ⊆ source n terminal 0 := by
  intro a ha
  obtain ⟨mark, level, axes⟩ := mem_supportAt.mp ha
  apply mem_supportAt.mpr ⟨mark, ?_, axes⟩
  apply accepted_moduli_mono _ level
  by_cases h : a.1 = 1 <;> simp [capAt, h]

theorem branch_subset (n : ℕ) (terminal : ℕ → ℤ) (s : ℕ) (b : Branch) :
    branchSupport n terminal s b ⊆ branchSupport n terminal 0 b := by
  intro p hp
  obtain ⟨hs, hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨image_subset_image (source_subset n terminal s) hs, hb⟩

theorem in_box {p k : Cell} (hm : p.1 ∈ oddAxis k.1) (hc : p.2 ∈ oddAxis k.2) : dyadicIndex p = k :=
  Prod.ext (mem_oddAxis.mp hm).1 (mem_oddAxis.mp hc).1

theorem support_odd {n s : ℕ} {terminal : ℕ → ℤ} (large : 3 ≤ cutoff n) :
    ∀ p ∈ support n terminal s, Odd p.1 ∧ Odd p.2 := by
  exact physicalSupport_odd (fun _ ha => admissible_at large (by exact ha)) (ordinarySet_odd _)

theorem local_of_support {n s : ℕ} {terminal : ℕ → ℤ} {p : Cell} (large : 3 ≤ cutoff n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ EulerScoreLaw.law q)
    (hit : p ∈ support n terminal s) :
    LocalPair n terminal (ScoreSieveLevels.base (logReference n) - s)
      (fun q => ScoreSieveLevels.marked (logReference n) q - s) (target n)
      (decode (ordinarySet (reference n)) p) ∧ Squarefree p.1 ∧ Squarefree p.2 := by
  have hm := physical_support_iff_local (n := n) (k := p) (target := target n)
    (baseCap := ScoreSieveLevels.base (logReference n) - s)
    (markCap := fun q => ScoreSieveLevels.marked (logReference n) q - s) large choices
  dsimp only at hm
  obtain ⟨readback, encodeEq⟩ := hm.mp hit
  exact ⟨readback, (encode_decode_iff_squarefree _ p).mp encodeEq⟩

/-- The scalar moments charge only occupied boxes. A pure box above the
small-axis cutoff has a genuine prime mark throughout its support. -/
theorem geometry_of_boxes {n : ℕ} {terminal : ℕ → ℤ} {b : Branch} {k : Cell}
    (large : 3 ≤ cutoff n) (height : 1000 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ EulerScoreLaw.law q)
    (hit : k ∈ boxes n terminal b) :
    let L := logReference n
    let j := (k.1 : ℝ) * log 2
    let i := (k.2 : ℝ) * log 2
    i + j ≤ gross * L ∧ j ≤ 2 * target n ∧
      match b with
      | .crossed => 1749 / 20000 * L - log 2 ≤ j ∧ L / 10 ≤ i
      | .pure => 2 * i + j ≤ 2 * beta * L ∧ j ≤ target n ∧ 0.123 * L ≤ i
      | .small => i < (1 / 10 : ℝ) * L := by
  dsimp only
  obtain ⟨⟨m,c⟩, hp, rfl⟩ := mem_image.mp hit
  obtain ⟨hm, hb⟩ := mem_filter.mp hp
  obtain ⟨readback, sm, sc⟩ := local_of_support large choices hm
  have geom := PrefixFootprint.occupied_box height sm sc choices readback
  dsimp only at geom
  simp only [log_pow] at geom
  let L := logReference n
  let i := (c.log2 : ℝ) * log 2
  let j := (m.log2 : ℝ) * log 2
  let a := decode (ordinarySet (reference n)) (m,c)
  let score := ((primeWord a.2.1).map cost).sum
  change (if i < (1/10:ℝ)*L then Branch.small else
    if target n ≤ score then Branch.crossed else Branch.pure) = b at hb
  refine ⟨geom.1, geom.2.1, ?_⟩
  by_cases hSmall : i < (1/10:ℝ)*L
  · rw [ite_eq_left hSmall] at hb
    subst b
    exact hSmall
  rw [ite_eq_right hSmall] at hb
  by_cases crossed : target n ≤ score
  · rw [ite_eq_left crossed] at hb
    subst b
    have lower : (1749 / 20000 : ℝ) * L - log 2 ≤ j := by
      rcases geom.2.2 with h | h
      · exact h.2
      · exact (h.1.not_ge crossed).elim
    refine ⟨lower, ?_⟩
    change L/10 ≤ i
    linarith only [le_of_not_gt hSmall]
  · rw [ite_eq_right crossed] at hb
    subst b
    obtain ⟨_, markEq, markedArea, short⟩ := geom.2.2.resolve_left (fun h => crossed h.1)
    have neq : c ≠ 1 := by
      intro unit
      apply hSmall
      dsimp only [i]
      rw [unit, show Nat.log2 1 = 0 by decide, Nat.cast_zero, zero_mul]
      change 1000 ≤ L at height
      linarith only [height]
    have marked : c ∈ markedPrimes L := by
      have legal : a.1 ∈ insert 1 (markedPrimes L) := readback.1
      rw [markEq] at legal
      exact (mem_insert.mp legal).resolve_left neq
    have cLower := (log_le_log (exp_pos _) (mem_markedPrimes.mp marked).2.1)
    rw [log_exp] at cLower
    rw [show ScoreSieveMarked.ordinaryHeight = (0.124:ℝ) by
      norm_num [ScoreSieveMarked.ordinaryHeight]] at cLower
    have cUpper : log (c:ℝ) ≤ i + log 2 := by
      have cpos : (0:ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero sc.ne_zero
      have bound : (c:ℝ) ≤ 2 * (2:ℝ)^c.log2 := by
        exact_mod_cast (ScoreSievePhysicalFootprint.log2_box (Nat.pos_of_ne_zero sc.ne_zero)).2.le
      have h := log_le_log cpos bound
      rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity), log_pow] at h
      linarith only [h]
    have logBase := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    refine ⟨markedArea, short, ?_⟩
    change (0.123:ℝ)*L ≤ i
    change 1000 ≤ L at height
    linarith only [cLower, cUpper, logBase, height]

theorem boxes_eq_sum (n A B : ℕ) (terminal : ℕ → ℤ) (s : ℕ) (b : Branch) (large : 3 ≤ cutoff n) :
    (∑ p ∈ branchSupport n terminal s b, payoff n A B terminal p.1 p.2) =
      ∑ k ∈ boxes n terminal b, boxPiece n A B terminal s b k := by
  have odds : ∀ p ∈ branchSupport n terminal s b, Odd p.1 ∧ Odd p.2 :=
    fun p hp => support_odd large p (mem_filter.mp hp).1
  rw [odd_fibres (branchSupport n terminal s b) odds (payoff n A B terminal)]
  apply sum_subset (image_subset_image (branch_subset n terminal s b))
  intro k _ missing
  apply sum_eq_zero
  intro m hm
  apply sum_eq_zero
  intro c hc
  refine ite_eq_right fun hit => missing ?_
  have box := mem_image_of_mem dyadicIndex hit
  rwa [in_box (p := (m,c)) hm hc] at box

theorem residue_partition (n A B : ℕ) (terminal : ℕ → ℤ) (s : ℕ) (large : 3 ≤ cutoff n) :
    residue n A B s terminal = ∑ b : Branch, ∑ k ∈ boxes n terminal b,
      boxPiece n A B terminal s b k := by
  change remainderAt n A B _ _ terminal = _
  rw [fixed_remainder n A B _ _ terminal (target n) large]
  change (∑ p ∈ support n terminal s, payoff n A B terminal p.1 p.2) = _
  simp_rw [← boxes_eq_sum n A B terminal s _ large]
  exact (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) (fun p : Cell => payoff n A B terminal p.1 p.2)).symm

private theorem mean_sum {ι : Type*} (W : ℕ) (indices : Finset ι) (f : ι → ℕ → ℝ) :
    triangularMean W (fun s => ∑ i ∈ indices, f i s) = ∑ i ∈ indices, triangularMean W (f i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [triangularMean]
  | @insert i rest hi ih => simp only [sum_insert hi, mean_add, ih]

/-- Average shifts after fixing the terminal assignment. In this order
the independent shift distribution can pay one comparison per box. -/
theorem commute_averages {law : Law} {primes : List ℕ} (mass : NormalizedOn law primes)
    (W : ℕ) (f : ℕ → (ℕ → ℤ) → ℝ) :
    triangularMean W (fun s => average law primes (f s)) =
      average law primes (fun terminal => triangularMean W (fun s => f s terminal)) := by
  simp_rw [triangularMean, div_eq_inv_mul, average_mul, average_sum mass]

def averagedBox (n A B : ℕ) (terminal : ℕ → ℤ) (b : Branch) (k : Cell) : ℝ :=
  triangularMean (shiftWidth (logReference n)) (fun s => boxPiece n A B terminal s b k)

theorem averaged_partition (n A B : ℕ) (terminal : ℕ → ℤ) (large : 3 ≤ cutoff n) :
    triangularMean (shiftWidth (logReference n)) (fun s => residue n A B s terminal) =
      ∑ b : Branch, ∑ k ∈ boxes n terminal b, averagedBox n A B terminal b k := by
  simp only [residue_partition n A B terminal _ large]
  rw [mean_sum]
  exact sum_congr rfl fun b _ => mean_sum _ _ _

/-- It is enough to bound the sum of the box prices for each positive-mass
terminal assignment, after paying for shifts inside each rectangle. -/
theorem spatial_of_box_totals {n A B : ℕ} (large : 3 ≤ cutoff n)
    (estimate : ∀ terminal, (∀ p ∈ ordinarySet (reference n), ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) →
      (∑ b : Branch, ∑ k ∈ boxes n terminal b, |averagedBox n A B terminal b k|) ≤
        (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * 0.0064) :
    ScoreSieveShiftedCount.SpatialBound n A B := by
  let primes := primesBelow (cutoff n)
  let E : ℝ := (halfRadius (B-A) * Volume.sieveVolume (cutoff n)) * 0.0064
  let f (terminal : ℕ → ℤ) := triangularMean (shiftWidth (logReference n)) (fun s => residue n A B s terminal)
  have ps := primesBelow_spec (cutoff n)
  have nonneg (p : ℕ) (hp : p ∈ primes) (entry : ℤ × ℝ) (he : entry ∈ EulerScoreLaw.law p) :
      0 ≤ entry.2 :=
    EulerScoreLaw.law_nonneg (by have := ((ps.complete p).mp hp).2.1; omega) he
  have pointwise (terminal : ℕ → ℤ) (choices : ∀ p ∈ primes, ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p) :
      |f terminal| ≤ E := by
    have available (p : ℕ) (hp : p ∈ ordinarySet (reference n)) : ∃ w > 0, (terminal p,w) ∈ EulerScoreLaw.law p := by
      apply choices p
      simpa only [ordinarySet, List.mem_toFinset] using hp
    dsimp only [f]
    rw [averaged_partition n A B terminal large]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun b _ => (abs_sum_le_sum_abs ..)).trans
      (estimate terminal available))
  unfold ScoreSieveShiftedCount.SpatialBound
  rw [commute_averages ps.normalized]
  change |average EulerScoreLaw.law primes f| ≤ E
  apply abs_le.mpr
  constructor
  · rw [← average_const ps.normalized (-E)]
    exact average_mono ps.nodup nonneg (fun c h => (abs_le.mp (pointwise c h)).1)
  · rw [← average_const ps.normalized E]
    exact average_mono ps.nodup nonneg (fun c h => (abs_le.mp (pointwise c h)).2)

#print axioms source_subset
#print axioms geometry_of_boxes
#print axioms residue_partition
#print axioms commute_averages
#print axioms averaged_partition
#print axioms spatial_of_box_totals

end
end OppermannP2.PrefixAssembly
