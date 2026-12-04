import OppermannP2.HalfGreavesRow

/-! A damped packet step uses the verified outward-rounded block
coefficients and preserves its interpretation as a physical half-tent
product, ready for the integer cell-price readout. -/

namespace OppermannP2.HalfGreaves.Recurrence

open Finset LegendreP2
open LegendreP2.FiniteSieve
open LegendreP2.Greaves (GroupCertificate soften groupCertificate_of_soften softFactor
  packetFactor packet_union packet_block)

noncomputable section

private theorem packetRate_bounds {Y c w : ℕ} (hc : c < Y) (hw : 256 ≤ w) :
    0 ≤ packetRate Y c w ∧ packetRate Y c w ≤ 1 := by
  have hden : 0 < ((Y-c : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hc
  have hnum : Y-c+256-w ≤ Y-c := by omega
  exact ⟨by unfold packetRate; positivity, (div_le_one hden).mpr (by exact_mod_cast hnum)⟩

/-- Outward rounding of a softened block is checked at the exact fraction
used in the half-window patch. -/
theorem packetStep {Q n a top Y c : ℕ} {z : ℝ}
    {P U B : Finset ℕ} {b : Group} {t : Table} {rate : ℕ→ℝ}
    (base : WeightedSound Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) top P
      (fun m => hardWeight n a (Nat.primesBelow ⌈z⌉₊) m * packetFactor U rate m) t)
    (primeP : ∀p∈P,p.Prime) (hu : U ⊆ P) (dis : Disjoint B P)
    (cert : GroupCertificate Q top B b 1) (hQ : 0<Q) (hy : c < Y)
    (bw : 256 ≤ b.score)
    (hr : ∀ p∈U, 0 ≤ rate p ∧ rate p ≤ 1)
    (newRate : ∀ p∈B, rate p = packetRate Y c b.score) :
    WeightedSound Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) top (P∪B)
      (fun m => hardWeight n a (Nat.primesBelow ⌈z⌉₊) m * packetFactor (U∪B) rate m)
      (step Q top (soften Q (Y-c+256-b.score) (Y-c) b) t) := by
  let alpha := packetRate Y c b.score
  have soft : GroupCertificate Q top B (soften Q (Y-c+256-b.score) (Y-c) b) alpha :=
    groupCertificate_of_soften hQ (Nat.sub_pos_of_lt hy) cert.score_pos cert.full cert.primes cert.scored
      (fun i hi => by simpa using cert.enclosure i hi)
  have wn (m : ℕ) :
      0 ≤ hardWeight n a (Nat.primesBelow ⌈z⌉₊) m * packetFactor U rate m := by
    apply mul_nonneg (hardWeight_nonneg _ _ _ _)
    unfold packetFactor
    exact prod_nonneg (fun p hp => sub_nonneg.mpr (hr p (mem_filter.mp hp).1).2)
  obtain ⟨ha, ha'⟩ := packetRate_bounds hy bw
  have tab := weighted_step soft base (by positivity) wn ha ha' hQ primeP dis
  have same (m : ℕ) : packetFactor B rate m = softFactor B alpha m := by
    rw [← packet_block]
    unfold packetFactor
    apply prod_congr rfl
    intro p hp
    rw [newRate p (mem_filter.mp hp).1]
  have merged (m : ℕ) :
      hardWeight n a (Nat.primesBelow ⌈z⌉₊) m * packetFactor (U∪B) rate m =
        (hardWeight n a (Nat.primesBelow ⌈z⌉₊) m * packetFactor U rate m) * softFactor B alpha m := by
    rw [packet_union (dis.symm.mono_left hu), same, mul_assoc]
  simpa only [merged] using tab

/-- Cell geometry bounds the score of every damped analytic block used
by any of the 51 Greaves rows. -/
theorem used_block_height {hi Y left right w : ℕ} (hhi : hi ≤ 13056) (hy : Y = hi-128)
    (h : left ≤ right) (cutLeft : w ≤ left) (cutRight : w ≤ Y-right+256)
    (yr : right < Y) : w ≤ 6656 := by omega

end

end OppermannP2.HalfGreaves.Recurrence
