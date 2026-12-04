import LegendreP2.CompletePrimeCounts
import OppermannP2.HalfTable
import OppermannP2.HalfWheelShortcut

/-! Exact prime blocks for the cofactor recurrence, up to the certified
prime-table limit. Block sums round each reciprocal at scale 2^70. -/

namespace OppermannP2.HalfTable
open Finset LegendreP2 LegendreP2.BlockSieve

def smallPrefix (top v : ℕ) : Finset ℕ :=
  (CompletePrimes.primeSet top).filter fun p => p ^ 16 < 2 ^ v

private def scoreRoot (v : ℕ) : ℕ := ((((2 ^ v - 1 : ℕ).sqrt).sqrt).sqrt).sqrt

private theorem le_scoreRoot (p v : ℕ) : p ≤ scoreRoot v ↔ p ^ 16 < 2 ^ v := by
  simp only [scoreRoot, Nat.le_sqrt', ← pow_mul, Nat.reduceMul]
  have pos : 0 < (2 : ℕ) ^ v := by positivity
  omega

def smallBlock (top v : ℕ) : Finset ℕ :=
  let start := scoreRoot (v - 1) + 1
  let stop := min top (scoreRoot v + 1)
  let bitmap := (CompletePrimes.bits >>> start) % 2 ^ (stop - start)
  ⟨(CompletePrimes.members 22 start bitmap : Multiset ℕ),
    (CompletePrimes.members_sorted 22 start bitmap).imp (fun h => ne_of_lt h)⟩

theorem mem_smallPrefix {top v p : ℕ} (ht : top ≤ CompletePrimes.limit) :
    p ∈ smallPrefix top v ↔ p < top ∧ p.Prime ∧ p ^ 16 < 2 ^ v := by
  simp only [smallPrefix, mem_filter, CompletePrimes.primeSet_spec ht, and_assoc]

theorem mem_smallBlock {top v p : ℕ} (ht : top ≤ CompletePrimes.limit) :
    p ∈ smallBlock top v ↔ p < top ∧ p.Prime ∧ 2 ^ (v - 1) ≤ p ^ 16 ∧ p ^ 16 < 2 ^ v := by
  have low_bound : scoreRoot (v - 1) < p ↔ 2 ^ (v - 1) ≤ p ^ 16 := by
    rw [← not_le, le_scoreRoot, not_lt]
  have upper_bound : p < scoreRoot v + 1 ↔ p ^ 16 < 2 ^ v :=
    Nat.lt_succ_iff.trans (le_scoreRoot p v)
  change (p ∈ CompletePrimes.members 22 (scoreRoot (v - 1) + 1)
    ((CompletePrimes.bits >>> (scoreRoot (v - 1) + 1)) % 2 ^ (min top (scoreRoot v + 1) - (scoreRoot (v - 1) + 1)))) ↔ _
  rw [CompletePrimes.mem_members]
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨low, _, high, bit⟩
    have hp : p < top ∧ p < scoreRoot v + 1 := lt_min_iff.mp (by omega)
    have index : scoreRoot (v - 1) + 1 + (p - (scoreRoot (v - 1) + 1)) = p := by omega
    rw [index] at bit
    exact ⟨hp.1, (CompletePrimes.bits_spec (hp.1.trans_le ht)).mp bit,
      low_bound.mp (by omega), upper_bound.mp hp.2⟩
  · rintro ⟨pTop, prime, low, high⟩
    have pHigh : p < min top (scoreRoot v + 1) := lt_min pTop (upper_bound.mpr high)
    have pLow := low_bound.mpr low
    have hl : p < 2 ^ 22 := pTop.trans_le ht
    have index : scoreRoot (v - 1) + 1 + (p - (scoreRoot (v - 1) + 1)) = p := by omega
    exact ⟨by omega, by omega, by omega, by
      rw [index]
      exact (CompletePrimes.bits_spec (pTop.trans_le ht)).mpr prime⟩

private theorem smallBlock_split {top v : ℕ} (ht : top ≤ CompletePrimes.limit) :
    smallBlock top v = smallPrefix top v \ smallPrefix top (v - 1) := by
  ext p
  rw [mem_smallBlock ht, mem_sdiff, mem_smallPrefix ht, mem_smallPrefix ht]
  constructor
  · rintro ⟨pTop, prime, low, high⟩
    exact ⟨⟨pTop, prime, high⟩, fun prev => low.not_gt prev.2.2⟩
  · rintro ⟨⟨pTop, prime, high⟩, prev⟩
    exact ⟨pTop, prime, le_of_not_gt (fun low => prev ⟨pTop, prime, low⟩), high⟩

theorem smallPrefix_complete {top v p : ℕ} (ht : top ≤ CompletePrimes.limit) (range : 2 ^ v ≤ top ^ 16) :
    p ∈ smallPrefix top v ↔ p.Prime ∧ p ^ 16 < 2 ^ v := by
  rw [mem_smallPrefix ht]
  exact ⟨And.right, fun h =>
    ⟨(Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp (h.2.trans_le range), h⟩⟩

def smallMass (B : Finset ℕ) : ℕ :=
  Elementary.up (scale * ∑ p ∈ B, Elementary.up (2 ^ 70) p) (2 ^ 70)

theorem smallMass_sound {B : Finset ℕ} (pr : ∀ p ∈ B, p.Prime) :
    (scale : ℝ) * ∑ p ∈ B, (p : ℝ)⁻¹ ≤ smallMass B := by
  have round (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ Elementary.up a b := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr
    exact_mod_cast (show a ≤ Elementary.up a b * b from by
      rw [Nat.mul_comm]
      exact (ceilDiv_le_iff_le_mul hb).mp (le_refl (a ⌈/⌉ b)))
  have h : (2 : ℝ) ^ 70 * ∑ p ∈ B, (p : ℝ)⁻¹ ≤ ∑ p ∈ B, (Elementary.up (2 ^ 70) p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => by
      have rounded := round (2 ^ 70) p (pr p hp).pos
      norm_num only [Nat.reducePow, Nat.cast_ofNat, div_eq_mul_inv] at rounded ⊢
      exact rounded)
  calc
    _ = (scale : ℝ) * ((2 : ℝ) ^ 70 * ∑ p ∈ B, (p : ℝ)⁻¹) / (2 : ℝ) ^ 70 := by ring
    _ ≤ (scale : ℝ) * (∑ p ∈ B, (Elementary.up (2 ^ 70) p : ℝ)) / (2 : ℝ) ^ 70 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := by
      have rounded := round (scale * ∑ p ∈ B, Elementary.up (2 ^ 70) p) (2 ^ 70) (by decide)
      norm_num only [smallMass, Nat.cast_mul, Nat.cast_sum, Nat.reducePow, Nat.cast_ofNat] at rounded ⊢
      exact rounded

abbrev PackedTable := Array ℕ × Array ℕ

def stepSmall (width top v : ℕ) (w : PackedTable) : Option PackedTable :=
  let B := smallBlock top v
  if B.card = 0 then some w
  else if smallMass B < scale then some (materialize width (next width v (smallMass B) (some B.card) (read w)))
  else none

theorem smallBlock_join {top v : ℕ} (ht : top ≤ CompletePrimes.limit) :
    smallPrefix top (v - 1) ∪ smallBlock top v = smallPrefix top v := by
  rw [smallBlock_split ht]
  apply Finset.union_sdiff_of_subset
  intro p h
  obtain ⟨pTop, prime, lt⟩ := (mem_smallPrefix ht).mp h
  exact (mem_smallPrefix ht).mpr ⟨pTop, prime, lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))⟩

theorem nextSmall_sound {offset n left width top v : ℕ} {t : Table}
    (ht : top ≤ CompletePrimes.limit) (hv : 0 < v) (fits : smallMass (smallBlock top v) < scale)
    (old : Bounds offset n left width (smallPrefix top (v - 1)) t) :
    Bounds offset n left width (smallPrefix top v)
      (next width v (smallMass (smallBlock top v)) (some (smallBlock top v).card) t) := by
  rw [← smallBlock_join ht]
  have br : ∀ p ∈ smallBlock top v, p.Prime := fun p hp => ((mem_smallBlock ht).mp hp).2.1
  exact next_sound hv (by rw [smallBlock_split ht]; exact disjoint_sdiff)
    (fun p hp => ((mem_smallPrefix ht).mp hp).2.1) br
    (fun p hp => ((mem_smallBlock ht).mp hp).2.2.2.le)
    (fun c h => (Option.some.inj h).le) (smallMass_sound br) fits old

theorem stepSmall_sound {offset n left width top v : ℕ} {w r : PackedTable}
    (ht : top ≤ CompletePrimes.limit) (hv : 0 < v)
    (old : Bounds offset n left width (smallPrefix top (v - 1)) (read w))
    (step : stepSmall width top v w = some r) :
    Bounds offset n left width (smallPrefix top v) (read r) := by
  by_cases empty : (smallBlock top v).card = 0
  · obtain rfl : w = r := by simpa [stepSmall, empty] using step
    have same : smallPrefix top (v - 1) = smallPrefix top v := by
      simpa only [card_eq_zero.mp empty, union_empty] using smallBlock_join (v := v) ht
    rwa [same] at old
  · by_cases fits : smallMass (smallBlock top v) < scale
    · obtain rfl : materialize width (next width v (smallMass (smallBlock top v))
          (some (smallBlock top v).card) (read w)) = r := by simpa [stepSmall, empty, fits] using step
      intro d s hd hs hw
      simpa only [read_materialize width _ _ hw] using nextSmall_sound ht hv fits old d s hd hs hw
    · simp [stepSmall, empty, fits] at step

def runSmall (width top start : ℕ) : ℕ → PackedTable → Option PackedTable
  | 0, w => some w
  | k + 1, w => (runSmall width top start k w).bind (stepSmall width top (start + (k + 1)))

theorem runSmall_sound {offset n left width top start steps : ℕ} {w r : PackedTable}
    (ht : top ≤ CompletePrimes.limit)
    (old : Bounds offset n left width (smallPrefix top start) (read w))
    (run : runSmall width top start steps w = some r) :
    Bounds offset n left width (smallPrefix top (start + steps)) (read r) := by
  induction steps generalizing r with
  | zero =>
    obtain rfl : w = r := by simpa [runSmall] using run
    simpa using old
  | succ k ih =>
    rw [runSmall] at run
    cases before : runSmall width top start k w with
    | none => simp [before] at run
    | some t =>
      have prior := ih before
      have prev : start + (k + 1) - 1 = start + k := by omega
      exact stepSmall_sound ht (by omega) (by simpa only [prev] using prior) (by simpa [before] using run)

/-- The first block boundary is the prime set of the wheel modulo 2310. -/
theorem smallPrefix_seed {top : ℕ} (ht : top ≤ CompletePrimes.limit) (htop : 12 ≤ top) :
    smallPrefix top 56 = Nat.primesBelow 12 := by
  have score : (2 : ℕ) ^ 56 ≤ top ^ 16 :=
    (by decide : (2 : ℕ) ^ 56 ≤ 12 ^ 16).trans (Nat.pow_le_pow_left htop _)
  have boundary : ∀ p : ℕ, p ^ 16 < (2 : ℕ) ^ 56 ↔ p < 12 := by
    intro p
    constructor
    · exact fun h => (Nat.pow_lt_pow_iff_left (by decide : 16 ≠ 0)).mp (h.trans_le (by decide))
    · intro h
      exact (Nat.pow_le_pow_left (show p ≤ 11 by omega) 16).trans_lt (by decide)
  ext p
  rw [smallPrefix_complete ht score, Nat.mem_primesBelow, boundary, and_comm]

/-- The seed takes the smaller of the two checked wheel errors. It can
discard the addresses below `first`: every child address is higher. -/
theorem seed_sound {n left a master width first : ℕ} (hn : 2 ^ 48 ≤ n) (hm : a ≤ master)
    (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4) (hWidth : first + width ≤ 2 * master + 49)
    (hFirst : first ≤ 2 * (master - a) + 16) :
    Bounds (2 * (master - a) + 16 - first) n left width (Nat.primesBelow 12)
      (fun b s => HalfWheelShortcut.seedError b master (first + s)) := by
  intro d s hd hs hw
  let o := 2 * (master - a) + 16
  have encoded : d ^ 16 * 2 ^ o ≤ 2 ^ (first + s) := by
    calc
      _ = 2 ^ first * (d ^ 16 * 2 ^ (o - first)) := by
        rw [← mul_left_comm, ← pow_add, Nat.add_sub_of_le hFirst]
      _ ≤ 2 ^ first * 2 ^ s := Nat.mul_le_mul_left _ hs
      _ = _ := (pow_add (2 : ℕ) first s).symm
  rw [show (scale : ℝ) = (Grid.Q : ℝ) by norm_num [scale, Grid.Q]]
  exact HalfWheelShortcut.seed_actual (left := left) hn hd hm height (by omega) encoded

/-- Replay strict prime cutoffs from 12 through a tabulated sixteen-bit score
using the certified prime bitset and the actual half-window wheel seed. -/
theorem replaySmall_sound {n left a master width top steps first : ℕ} {r : PackedTable}
    (hn : 2 ^ 48 ≤ n) (hm : a ≤ master) (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (hWidth : first + width ≤ 2 * master + 49) (hFirst : first ≤ 2 * (master - a) + 16)
    (ht : top ≤ CompletePrimes.limit) (htop : 12 ≤ top)
    (run : runSmall width top 56 steps
      (materialize width fun b s => HalfWheelShortcut.seedError b master (first + s)) = some r) :
    Bounds (2 * (master - a) + 16 - first) n left width (smallPrefix top (56 + steps)) (read r) := by
  apply runSmall_sound ht _ run
  rw [smallPrefix_seed ht htop]
  intro d s hd hs hw
  simpa only [read_materialize width _ _ hw] using seed_sound hn hm height hWidth hFirst d s hd hs hw

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 1000000 in
/-- A small exact checkpoint from the wheel through the cutoff at 32.
Both signed lanes and a second upper address are checked by the kernel. -/
theorem sampleReplay_checked :
    ((runSmall 160 32 56 24 (materialize 160 fun b s => HalfWheelShortcut.seedError b 7344 s)).map
      (fun row => (read row false 16, read row true 16, read row true 64))) =
    some (408932258173, 1048573742609, 3161603172599) := by
  decide +kernel

end OppermannP2.HalfTable
