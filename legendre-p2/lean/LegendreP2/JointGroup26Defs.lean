module

public import LegendreP2.JointPrimeChunkFold
public import LegendreP2.GreavesFirstHard
public import LegendreP2.JointMediumGeometry

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Joint.PrimeSegments
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints
open Lean Meta Elab Term
set_option maxRecDepth 25000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

def scoreAt (i : ℕ) := 2816+4*i

elab "extendedGroupCuts%" : term => do
  let cells:=(List.range 129).map fun i=>mkNatLit (First.upperCut (scoreAt i))
  mkAppM ``List.toArray #[←mkListLit (mkConst ``Nat) cells]

def cuts : Array ℕ := extendedGroupCuts%
def cut (i : ℕ) := cuts[i]?.getD 0

private theorem cuts_spec : ∀ i : Fin 129,
    2^22≤cut i ∧ cut i≤2^26 ∧ (cut i-1)^128<2^(scoreAt i) ∧ 2^(scoreAt i)≤(cut i)^128 := by
  decide +kernel

private theorem increasing : ∀ i : Fin 128,cut i<cut (i+1:ℕ) := by decide +kernel

theorem real_cut (i : ℕ) (bound : i≤128) : ⌈edge (scoreAt i:ℕ)⌉₊=cut i := by
  obtain ⟨lb,ub,low,high⟩:=cuts_spec ⟨i,by omega⟩
  change (cut i-1)^128<2^scoreAt i at low
  change 2^scoreAt i≤(cut i)^128 at high
  change 2^22≤cut i at lb
  have z : 0≤edge (scoreAt i:ℕ) := by unfold edge;positivity
  have power : (edge (scoreAt i:ℕ))^128=(2:ℝ)^scoreAt i := by
    rw [edge,←Real.rpow_mul_natCast (by norm_num)];norm_num
  have below : ((cut i-1:ℕ):ℝ)<edge (scoreAt i:ℕ) := by
    by_contra! nh
    have contra:=pow_le_pow_left₀ z nh 128
    rw [power] at contra
    exact low.not_ge (by exact_mod_cast contra)
  have above : edge (scoreAt i:ℕ)≤(cut i:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=128) (by decide) (Nat.cast_nonneg _)
    rw [power];exact_mod_cast high
  have x:=Nat.lt_ceil.mpr below
  have y:=Nat.ceil_le.mpr above
  omega

theorem bucket_eq (i : ℕ) (hi : i<128) :
    bucket (scoreAt i) (scoreAt (i+1))=primesBetween (cut i) (cut (i+1)) := by
  ext p
  rw [LegendreP2.Joint.Packed.bucket_mem]
  simp only [primesBetween,mem_filter,mem_Ico]
  rw [←Nat.ceil_le,←Nat.lt_ceil,real_cut i (by omega),real_cut (i+1) (by omega)]
  tauto

theorem groupTotals (i : ℕ) (hi : i<128) :
    Encloses (cut i) (cut (i+1)) (total (cut i) (cut (i+1))) :=
  total_sound (cuts_spec ⟨i,by omega⟩).1 (cuts_spec ⟨i+1,by omega⟩).2.1 (increasing ⟨i,hi⟩)

end LegendreP2.Joint.PrimeSegments
