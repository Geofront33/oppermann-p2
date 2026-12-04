import OppermannP2.HalfTerminalQuadraticHardVerified

/-! Cache the checked hard table in short packed pages before replaying marks. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay

open LegendreP2 LegendreP2.FiniteSieve
open FiniteSieve.Packed (Pair)
open private low_digits from LegendreP2.SimdWords

inductive HardPages where
  | page (data : Pair)
  | split (count : ℕ) (lower upper : HardPages)

def HardPages.get : HardPages → ℕ → Pair
  | .page data,_ => data
  | .split count lower upper,i => if i<count then lower.get i else upper.get (i-count)

def pageSlice (words i : ℕ) : ℕ := (SimdWords.drop words (256*i)) % SimdWords.radix^256

def HardPages.table (pages : HardPages) : Table :=
  ⟨fun s => (SimdWords.digit (pages.get (s/256)).a (s%256):ℤ),
    fun s => -(SimdWords.digit (pages.get (s/256)).b (s%256):ℤ)⟩

def checkPages (source : Pair) (pages : HardPages) : Bool :=
  (List.range 133).all fun i =>
    let cell := pages.get i
    cell.a == pageSlice source.a i && cell.b == pageSlice source.b i

private theorem slice_digit (words s : ℕ) :
    SimdWords.digit (pageSlice words (s/256)) (s%256) = SimdWords.digit words s := by
  unfold pageSlice
  rw [low_digits (Nat.mod_lt _ (by decide : 0<256)),SimdWords.digit_drop]
  congr 1
  omega

theorem page_read {source : Pair} {pages : HardPages}
    (cert : checkPages source pages=true) {s : ℕ} (live : s ≤ terminalHigh) :
    pages.table.pos s = (Simd.wordTable Simd.words source).pos s ∧
      pages.table.neg s = (Simd.wordTable Simd.words source).neg s := by
  unfold checkPages at cert
  have there : s/256 ∈ List.range 133 := by
    unfold terminalHigh at live
    apply List.mem_range.mpr
    omega
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert _ there)
  have p := beq_iff_eq.mp both.1
  have n := beq_iff_eq.mp both.2
  change (SimdWords.digit (pages.get (s/256)).a (s%256):ℤ) = (SimdWords.digit source.a s:ℤ) ∧
      -(SimdWords.digit (pages.get (s/256)).b (s%256):ℤ) = -(SimdWords.digit source.b s:ℤ)
  simp only [p,n,slice_digit,and_self]

theorem cached_hard {n A lo hi : ℕ} {pages : HardPages}
    (cert : checkPages Through1600.output pages=true) (large : 2^60≤n)
    (fit : lo≤33536) (row : InFiniteScore lo hi n) {d s : ℕ}
    (cell : TerminalCell lo ((5793:ℕ).primesBelow) d s) :
    HalfJoint.hardMass Grid.Q n A d ((5793:ℕ).primesBelow) ≤ pages.table.pos s ∧
    -HalfJoint.hardMass Grid.Q n A d ((5793:ℕ).primesBelow) ≤ pages.table.neg s := by
  obtain ⟨p,m⟩ := page_read cert cell.live
  rw [p,m]
  simpa only [Simd.wordTable,Simd.words,Int.cast_neg] using physical_hard (A:=A) large fit row cell

#print axioms page_read
#print axioms cached_hard

end OppermannP2.HalfTerminalQuadratic.HardReplay
