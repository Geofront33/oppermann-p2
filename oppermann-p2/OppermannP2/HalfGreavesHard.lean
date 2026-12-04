import OppermannP2.HalfGreavesSeed
import LegendreP2.GreavesFirstHard

/-! The rough base table uses the exact finite prime bank and the
period-six seed on the physical half tent. This proof applies to any
cutoff in the 51 Greaves rows. -/

namespace OppermannP2.HalfGreaves.Recurrence

open Finset LegendreP2
open LegendreP2.FiniteSieve
open LegendreP2.Greaves (softFactor strideTable stretch stride_step fold_stride)
open LegendreP2.Greaves.First (prior prior_union bucket_disjoint cell cell_certificate)
open private start_prior from LegendreP2.GreavesFirstHard

noncomputable section

theorem hardWeight_nonneg (n a : ℕ) (P : Finset ℕ) (m : ℕ) : 0 ≤ hardWeight n a P m := by
  unfold hardWeight
  split_ifs
  · exact peak_nonneg n a m
  · exact le_rfl

private theorem hardWeight_union (n a m : ℕ) (P B : Finset ℕ) :
    hardWeight n a (P∪B) m = hardWeight n a P m * softFactor B 1 m := by
  classical
  have e : B.filter (· ∣ m) = ∅ ↔ BlockSieve.Rough B m :=
    filter_eq_empty_iff
  have ru : BlockSieve.Rough (P∪B) m ↔ BlockSieve.Rough P m ∧ BlockSieve.Rough B m := by
    unfold BlockSieve.Rough
    simp only [mem_union, or_imp, forall_and]
  unfold hardWeight softFactor
  rw [ru]
  simp only [sub_self, zero_pow_eq]
  by_cases hr : BlockSieve.Rough P m
  · by_cases hs : BlockSieve.Rough B m
    · simp [hr, hs, e.mpr hs]
    · have hB := card_pos.mpr (nonempty_iff_ne_empty.mpr (e.not.mpr hs))
      simp [hr, hs, hB.ne']
  · simp [hr]

def initial (lo : ℕ) : Table :=
  Greaves.Wheel.Six.seed Grid.Q (fun s => Grid.upper ((s:ℤ)-(lo-1:ℕ)))

def hardGroups (i : ℕ) : List Group :=
  (List.range i).map fun j => (cell (256+4*j) (260+4*j)).group

def hardTable (lo i : ℕ) : Table :=
  (hardGroups i).foldl (fun t b => step Grid.Q (lo+511) b t) (initial lo)

/-- Every exact hard block has a certificate from the shared prime bank.
The proof reads its original 4-wide score cell and evaluates the recurrence
on the two half translations with their own physical weights. -/
theorem hardTable_sound {n lo hi : ℕ} (hn : 511 ≤ n) (hlo : 1 ≤ lo)
    (row : InFiniteScore lo hi n) (a i : ℕ) (hi' : 256+4*i ≤ 2816) :
    WeightedSound Grid.Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) (lo+511)
      (prior (256+4*i)) (hardWeight n a (prior (256+4*i))) (hardTable lo i) := by
  induction i with
  | zero =>
    simpa [hardTable, hardGroups, initial, start_prior] using row_seed_sound (a := a) hn hlo row
  | succ i ih =>
    have sb : 0 < 260+4*i := by omega
    have sq : 260+4*i ≤ 2816 := by omega
    have cert := cell_certificate (a := 256+4*i) (upper := lo+511) sb sq
    have old := ih (by omega)
    have next := weighted_step cert old (by positivity) (hardWeight_nonneg _ _ _)
      (by norm_num) (by norm_num) (by decide)
      (fun _ hp => (Nat.mem_primesBelow.mp hp).2) bucket_disjoint
    have un := prior_union (by omega : 256+4*i ≤ 260+4*i)
    simp only [hardTable, hardGroups, List.range_succ, List.map_append, List.foldl_append,
      List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    have boundary : 256+4*(i+1) = 260+4*i := by omega
    rw [boundary, ← un]
    simp_rw [← hardWeight_union] at next
    exact next

theorem hardTable_for_cutoff {n lo hi bits : ℕ} (hn : 511 ≤ n) (hlo : 1 ≤ lo)
    (row : InFiniteScore lo hi n) (hb : 2 ≤ bits) (hbits : bits ≤ 22) (a : ℕ) :
    WeightedSound Grid.Q (SieveMass.halfInterval n a) (2 * halfRadius n : ℕ) (lo+511)
      (Nat.primesBelow ⌈(2:ℝ)^bits⌉₊) (hardWeight n a (Nat.primesBelow ⌈(2:ℝ)^bits⌉₊))
      (hardTable lo (32*bits-64)) := by
  have c : 256+4*(32*bits-64) = 128*bits := by omega
  have h := hardTable_sound hn hlo row a (32*bits-64) (by omega)
  rw [c] at h
  have eq : Cutpoints.edge (128*bits:ℕ) = (2:ℝ)^bits := by
    unfold Cutpoints.edge
    push_cast
    rw [show (128*(bits:ℝ))/128 = (bits:ℝ) by ring, Real.rpow_natCast]
  simpa only [prior, eq] using h

/-- Negative readout produced by the hard-table recurrence. -/
theorem hardTable_base {n lo hi bits : ℕ} (hn : 511 ≤ n) (hlo : 1 ≤ lo)
    (row : InFiniteScore lo hi n) (hb : 2 ≤ bits) (hbits : bits ≤ 22) (a : ℕ) :
    -((hardTable lo (32*bits-64)).neg 0:ℝ) ≤
      (Grid.Q:ℝ) / (2 * halfRadius n : ℕ) *
        ∑ m ∈ SievePointwise.halfSupport n a ((2:ℝ)^bits), peakWeight n a m := by
  apply base_readout
  simpa only [mul_one] using hardTable_for_cutoff hn hlo row hb hbits a

/-- Store every fourth score, exactly as in the arithmetic replay. -/
def compressedHard (lo i : ℕ) : Table :=
  ((hardGroups i).map Greaves.First.compressed).foldl
    (fun t b => step Grid.Q ((lo+511)/4) b t) (strideTable 4 (initial lo))

theorem compressedHard_eq (lo i : ℕ) :
    compressedHard lo i = strideTable 4 (hardTable lo i) := by
  unfold compressedHard hardTable
  rw [fold_stride Grid.Q (lo+511) (d:=4) (by decide)]
  have pack (g : Group) (h : 4*(g.score/4) = g.score) :
      stretch 4 (Greaves.First.compressed g) = g := by
    change {g with score := 4*(g.score/4)} = g
    rw [h]
  have hs (j : ℕ) : stretch 4 (Greaves.First.compressed (cell (256+4*j) (260+4*j)).group) =
      (cell (256+4*j) (260+4*j)).group := by
    apply pack
    change 4*((260+4*j)/4) = 260+4*j
    omega
  have same : ((hardGroups i).map Greaves.First.compressed).map (stretch 4) = hardGroups i := by
    unfold hardGroups
    simp only [List.map_map, Function.comp_def, hs]
  have folded := congrArg (fun gs : List Group =>
    strideTable 4 (gs.foldl (fun t b => step Grid.Q (lo+511) b t) (initial lo))) same
  simpa only [List.foldl_map] using folded


end

end OppermannP2.HalfGreaves.Recurrence
