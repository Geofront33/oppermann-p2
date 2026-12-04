import OppermannP2.Analytic.ButhePsiSegmentSieve

/-! Certified bitmap counts and first moments from a table of eight-bit words. -/

namespace OppermannP2.ButheTransfer

open Finset

private def sumMask (mask length : ℕ) (weight : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range length, if mask.testBit i then weight i else 0

private theorem sumMask_congr {m n length : ℕ} {weight : ℕ → ℕ}
    (same : ∀ i < length, m.testBit i = n.testBit i) :
    sumMask m length weight = sumMask n length weight := by
  unfold sumMask
  apply Finset.sum_congr rfl
  intro i hi
  rw [same i (Finset.mem_range.mp hi)]

private theorem sumMask_split (mask left right : ℕ) (weight : ℕ → ℕ) :
    sumMask mask (left + right) weight =
      sumMask (mask % 2 ^ left) left weight +
      sumMask (mask >>> left) right (fun i => weight (left + i)) := by
  unfold sumMask
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi, decide_true, Bool.true_and]
  · simp only [Nat.testBit_shiftRight, Nat.add_comm left]

private theorem sumMask_zero (length : ℕ) (weight : ℕ → ℕ) : sumMask 0 length weight = 0 := by
  simp [sumMask]

private theorem sumMask_shiftWeight (mask length offset : ℕ) :
    sumMask mask length (fun i => offset + i) = sumMask mask length id +
      offset * sumMask mask length (fun _ => 1) := by
  unfold sumMask
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [Nat.add_comm]

private def byteRef (mask : ℕ) : ℕ × ℕ :=
  (sumMask mask 8 (fun _ => 1), sumMask mask 8 id)

open Lean Elab Term in
elab "bitmapByteTable%" : term => do
  let mut table := 0
  for code in [0:256] do
    let mut count := 0
    let mut moment := 0
    for bit in [0:8] do
      if code.testBit bit then
        count := count + 1
        moment := moment + bit
    table := table ||| ((count + 16 * moment) <<< (9 * code))
  return LegendreP2.ProofNumeral.encode table 256

private def byteTable : ℕ := bitmapByteTable%

private def byteStats (mask : ℕ) : ℕ × ℕ :=
  let word := (byteTable >>> (9 * mask)) % 512
  (word % 16, word / 16)

private theorem byteStats_checked : ∀ word : Fin 256, byteStats word = byteRef word := by
  decide +kernel

private theorem byteStats_crop (mask : ℕ) : byteStats (mask % 256) = byteRef mask := by
  rw [byteStats_checked ⟨_, Nat.mod_lt _ (by decide)⟩]
  unfold byteRef
  apply Prod.ext <;> apply sumMask_congr <;> intro i hi <;>
    simp only [show (256 : ℕ) = 2^8 by decide, Nat.testBit_mod_two_pow, hi, decide_true,
      Bool.true_and]

/-- Read eight-bit leaves on a balanced binary tree. The returned moments use
indices relative to each subtree, so a right child is shifted in the merge. -/
def bitmapStats (mask : ℕ) : ℕ → ℕ × ℕ
  | 0 => byteStats (mask % 256)
  | d + 1 =>
    if mask = 0 then (0, 0) else
      let half := 8 * 2 ^ d
      let lo := bitmapStats (mask % 2 ^ half) d
      let hi := bitmapStats (mask >>> half) d
      (lo.1 + hi.1, lo.2 + hi.2 + half * hi.1)

private theorem bitmapStats_sums (depth mask : ℕ) :
    bitmapStats mask depth =
      (sumMask mask (8 * 2^depth) (fun _ => 1), sumMask mask (8 * 2^depth) id) := by
  induction depth generalizing mask with
  | zero => simpa only [bitmapStats, pow_zero, Nat.mul_one, byteRef] using byteStats_crop mask
  | succ depth ih =>
    by_cases empty : mask = 0
    · simp [bitmapStats, empty, sumMask_zero]
    · have parts : 8 * 2^(depth + 1) = 8 * 2^depth + 8 * 2^depth := by
        rw [pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [bitmapStats, ite_eq_right empty, ih, parts]
      apply Prod.ext
      · exact (sumMask_split mask _ _ _).symm
      · dsimp only
        rw [sumMask_split mask (8 * 2^depth) (8 * 2^depth) id]
        simp only [id_eq]
        rw [sumMask_shiftWeight]
        exact Nat.add_assoc _ _ _

/-- Count the set bits and sum their relative indices in exactly one slice. The
caller may round the slice length up to any power-of-two number of bytes. -/
def bitmapSliceStats (mask offset length depth : ℕ) : ℕ × ℕ :=
  bitmapStats ((mask >>> offset) % 2 ^ length) depth

/-- The slice query sees exactly the marked positions inside the requested
interval. Padding to the next width contributes no bits to either statistic. -/
theorem bitmapSliceStats_spec {mask offset length depth : ℕ} (pad : length ≤ 8 * 2^depth) :
    let marked := (Finset.range length).filter (fun i => mask.testBit (offset + i) = true)
    (bitmapSliceStats mask offset length depth).1 = marked.card ∧
      (bitmapSliceStats mask offset length depth).2 = ∑ i ∈ marked, i := by
  let cropped := (mask >>> offset) % 2 ^ length
  have split (weight : ℕ → ℕ) : sumMask cropped (8 * 2^depth) weight =
      sumMask (mask >>> offset) length weight := by
    rw [← Nat.add_sub_of_le pad, sumMask_split]
    have all (i : ℕ) : (cropped >>> length).testBit i = false := by
      have no : ¬ length + i < length := by omega
      simp only [cropped, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, no, decide_false,
        Bool.false_and]
    have zero : sumMask (cropped >>> length) (8 * 2^depth - length)
        (fun i => weight (length + i)) = 0 := by simp [sumMask, all]
    rw [zero, Nat.add_zero]
    apply sumMask_congr
    intro i hi
    simp only [cropped, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]
  simp only [bitmapSliceStats, bitmapStats_sums]
  change sumMask cropped (8 * 2^depth) (fun _ => 1) = _ ∧
    sumMask cropped (8 * 2^depth) id = _
  rw [split, split]
  constructor
  · simp [sumMask, Nat.testBit_shiftRight]
  · simp [sumMask, Nat.testBit_shiftRight, Finset.sum_filter]

/-- A checked prime bitmap yields a count and a first moment for its prime
positions, with indices taken from the left endpoint of the slice. -/
theorem bitmapSliceStats_prime {origin width mask offset length depth : ℕ}
    (cert : ∀ i ≤ width, mask.testBit i = true ↔ (origin + i).Prime)
    (span : offset + length ≤ width + 1) (pad : length ≤ 8 * 2^depth) :
    let primes := (Finset.range length).filter (fun i => (origin + offset + i).Prime)
    (bitmapSliceStats mask offset length depth).1 = primes.card ∧
      (bitmapSliceStats mask offset length depth).2 = ∑ i ∈ primes, i := by
  have eq : (Finset.range length).filter (fun i => mask.testBit (offset + i) = true) =
      (Finset.range length).filter (fun i => (origin + offset + i).Prime) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hi => by
      simpa only [Nat.add_assoc] using cert (offset + i) (by omega)
  have stats := bitmapSliceStats_spec (mask := mask) (offset := offset) pad
  dsimp only at stats ⊢
  rwa [eq] at stats

end OppermannP2.ButheTransfer
