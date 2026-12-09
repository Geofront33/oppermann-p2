import ResidualAffineOps
import WordKernel

/-! Check all the affine comparisons of a chord at once. Lanes are ordered
by increasing physical address, hence by decreasing row number. -/

namespace OppermannP2.CoupledLattice.Packed

open LegendreP2 FiniteSieve SimdWords Simd.Cache
open LegendreP2.Joint.Packed (bias plainMul plainMul_get view)

def laneSlice (word start length : ℕ) : ℕ :=
  blend length (drop word start) 0

theorem laneSlice_digit {word start length i : ℕ} (live : i<length) :
    digit (laneSlice word start length) i = digit word (start+i) := by
  rw [laneSlice,blend_eq,mix_get,ite_eq_left live,digit_drop]

/-- A row index has eight bits, so its multiplier may use a full price word. -/
private def ordinalMul (length word value : ℕ) : Option ℕ :=
  if fits length 8 word && value<2^64 then some (word*value) else none

private theorem ordinalMul_digit {length word value output i : ℕ}
    (checked : ordinalMul length word value=some output) :
    digit output i = digit word i*value := by
  unfold ordinalMul at checked
  split at checked
  · rename_i valid
    have sizes : fits length 8 word=true ∧ value<2^64 := by simpa using valid
    cases checked
    apply digit_mul
    intro j _
    exact (Nat.mul_le_mul (fits_bound (by decide) sizes.1 j).le sizes.2.le).trans_lt
      (by decide : 2^8*2^64<radix)
  · contradiction

def checkChord (d first last raw : ℕ) : Option Bool := do
  let length := d+1
  let cache := make length
  let i := laneSlice (ordinals 8) 0 length
  let rev ← cache.sub (splat length d) i
  let left ← ordinalMul length i first
  let right ← ordinalMul length rev last
  let bound ← cache.add left right
  let rhs ← cache.add bound (splat length (d*bias))
  let scaled ← plainMul length raw d
  let least ← cache.minimum scaled rhs
  return scaled == least

theorem checkChord_at {d first last raw i : ℕ} (capacity : d < 256) (live : i ≤ d)
    (verified : checkChord d first last raw=some true) :
    (d:ℤ)*view raw i ≤ (i*first+(d-i)*last:ℕ) := by
  simp only [checkChord,bind,Option.bind_eq_some_iff,pure,Option.some.injEq,beq_iff_eq] at verified
  obtain ⟨reverse,hrev,x,hx,y,hy,sum,hsum,rhs,hrhs,scaled,hscaled,least,hmin,rfl⟩ := verified
  have inside : i<d+1 := by omega
  have rank : digit (laneSlice (ordinals 8) 0 (d+1)) i=i := by
    rw [laneSlice_digit inside,Nat.zero_add,ordinals_get (by decide) (by omega : i<2^8)]
  have small : d<radix := capacity.trans (by decide)
  have ample : d*bias<radix := (Nat.mul_le_mul_right bias capacity.le).trans_lt (by decide)
  rw [sub_eq] at hrev
  have descend := (checkedSub_get hrev i).2
  rw [rank,digit_splat _ _ _ small,ite_eq_left inside] at descend
  rw [add_eq] at hsum hrhs
  have sumRead := checkedAdd_get hsum i
  rw [ordinalMul_digit hx,ordinalMul_digit hy,rank,descend] at sumRead
  have rhsRead := checkedAdd_get hrhs i
  rw [sumRead,digit_splat _ _ _ ample,ite_eq_left inside] at rhsRead
  have ordered : view scaled i ≤ view rhs i := (minimum_view hmin inside).le.trans (min_le_right _ _)
  have unshifted : digit scaled i ≤ digit rhs i := by
    unfold view at ordered
    omega
  rw [plainMul_get hscaled,rhsRead] at unshifted
  have signed : (digit raw i:ℤ)*d ≤ ((i*first+(d-i)*last:ℕ):ℤ)+(d:ℤ)*bias := by
    exact_mod_cast unshifted
  unfold view
  linarith only [show (d:ℤ)*((digit raw i:ℤ)-bias) =
    (digit raw i:ℤ)*d-(d:ℤ)*bias by ring,signed]

#print axioms checkChord_at

end OppermannP2.CoupledLattice.Packed
