module

public import LegendreP2.JointPrimeSegments
public import LegendreP2.GreavesBankGroups

@[expose] public section

namespace LegendreP2.Joint.PrimeSegments
open Finset FiniteSieve CompletePrimes
noncomputable section

def primesBetween (a b : ℕ) := (Ico a b).filter Nat.Prime

structure Total where
  count : ℕ
  lower : ℕ
  upper : ℕ
  deriving DecidableEq, Repr

def Total.add (x y : Total) : Total := ⟨x.count+y.count,x.lower+y.lower,x.upper+y.upper⟩

/-- The two bounds are directed integer enclosures for the actual sum of
reciprocals, in units of 2⁻⁷⁰. -/
structure Encloses (a b : ℕ) (v : Total) : Prop where
  size : v.count=(primesBetween a b).card
  lower : (v.lower:ℝ)≤∑p∈primesBetween a b,(2:ℝ)^70/p
  upper : (∑p∈primesBetween a b,(2:ℝ)^70/p)≤v.upper

theorem join {a b c : ℕ} (ab : a≤b) (bc : b≤c) {v w : Total}
    (left : Encloses a b v) (right : Encloses b c w) : Encloses a c (v.add w) := by
  have split : primesBetween a c=primesBetween a b∪primesBetween b c := by
    ext p
    simp only [primesBetween,mem_filter,mem_Ico,mem_union]
    constructor
    · rintro ⟨⟨l,h⟩,pr⟩
      by_cases m : p<b
      · exact Or.inl ⟨⟨l,m⟩,pr⟩
      · exact Or.inr ⟨⟨by omega,h⟩,pr⟩
    · rintro (⟨⟨l,h⟩,pr⟩|⟨⟨l,h⟩,pr⟩) <;> exact ⟨⟨by omega,by omega⟩,pr⟩
  have disj : Disjoint (primesBetween a b) (primesBetween b c) := by
    apply Finset.disjoint_left.mpr
    intro p h h'
    exact (mem_Ico.mp (mem_filter.mp h).1).2.not_ge (mem_Ico.mp (mem_filter.mp h').1).1
  constructor
  · rw [split,card_union_of_disjoint disj,←left.size,←right.size];rfl
  · rw [split,sum_union disj]
    simpa only [Total.add,Nat.cast_add] using add_le_add left.lower right.lower
  · rw [split,sum_union disj]
    simpa only [Total.add,Nat.cast_add] using add_le_add left.upper right.upper

/-- Use the lowest and highest possible reciprocal on each integer block. -/
def atomic (c lo hi : ℕ) : Total :=
  ⟨c,c*(2^70/(hi-1)),c*Elementary.up (2^70) lo⟩

theorem enclose_atomic {a b lo hi c : ℕ} (pos : 0<lo) (left : lo≤a) (right : b≤hi)
    (n : c=(primesBetween a b).card) : Encloses a b (atomic c lo hi) := by
  constructor
  · exact n
  · have single (p : ℕ) (hp : p∈primesBetween a b) :
        ((2^70/(hi-1):ℕ):ℝ)≤(2:ℝ)^70/p := by
      have hp':=(mem_filter.mp hp).2.pos
      have last:=(mem_Ico.mp (mem_filter.mp hp).1).2
      apply (le_div_iff₀ (Nat.cast_pos.mpr hp')).mpr
      exact_mod_cast (Nat.mul_le_mul_left (2^70/(hi-1)) (show p≤hi-1 by omega)).trans (Nat.div_mul_le_self _ _)
    have sums := sum_le_sum single
    simpa only [sum_const,nsmul_eq_mul,←n,atomic,Nat.cast_mul] using sums
  · have single (p : ℕ) (hp : p∈primesBetween a b) :
        (2:ℝ)^70/p≤Elementary.up (2^70) lo := by
      have start:=(mem_Ico.mp (mem_filter.mp hp).1).1
      have atL:=FiniteTriangle.up_real (2^70) lo pos
      have h : (2:ℝ)^70/(p:ℝ)≤(2:ℝ)^70/(lo:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr pos) (by exact_mod_cast left.trans start)
      exact h.trans (by exact_mod_cast atL)
    have sums := sum_le_sum single
    simpa only [sum_const,nsmul_eq_mul,←n,atomic,Nat.cast_mul] using sums

/-- Translate the relative-index count to the original interval of integers. -/
theorem atomic_count {base width a b k : ℕ} (start : 8194≤base) (top : base+width≤2^26)
    (end_ : b≤width) (order : a≤b) (room : b-a≤8*2^k) :
    countBits k ((word base width >>> a)%2^(b-a))=(primesBetween (base+a) (base+b)).card := by
  rw [subcount start top end_ order room]
  apply card_bij (fun t _=>base+(a+t))
  · intro t ht
    obtain ⟨lb,pr⟩:=mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by have :=mem_range.mp lb;omega⟩,pr⟩
  · intro t ht q hq eq;omega
  · intro q hq
    obtain ⟨lb,pr⟩:=mem_filter.mp hq
    obtain ⟨l,h⟩:=mem_Ico.mp lb
    refine ⟨q-(base+a),mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    simpa only [show base+(a+(q-(base+a)))=q by omega] using pr

end
end LegendreP2.Joint.PrimeSegments
