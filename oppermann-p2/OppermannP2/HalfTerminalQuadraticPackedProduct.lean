import LegendreP2.JointLaneProduct
import LegendreP2.SimdWordBounds

/-! The outer operand checks imply that every partial lane product fits,
so the additions inside one product need no repeated mask checks. -/

namespace OppermannP2.HalfTerminalQuadratic.PackedProduct

open LegendreP2.FiniteSieve.SimdWords

private theorem fits_widen {count lower upper word : ℕ} (order : lower ≤ upper)
    (supported : upper ≤ width) (checked : fits count lower word=true) :
    fits count upper word=true := by
  obtain ⟨low,high⟩ := (fits_iff (order.trans supported)).mp checked
  exact (fits_iff supported).mpr ⟨fun i live => (low i live).trans_le (Nat.pow_le_pow_right (by decide) order), high⟩

private theorem fits_sum {count bits a b : ℕ} (supported : bits+1 ≤ width)
    (first : fits count bits a=true) (second : fits count bits b=true) :
    fits count (bits+1) (a+b)=true := by
  have bitFit : bits ≤ width := by omega
  have bound (i : ℕ) : digit a i+digit b i < 2^(bits+1) := by
    have left := fits_bound bitFit first i
    have right := fits_bound bitFit second i
    rw [pow_succ]
    omega
  have sum (i : ℕ) : digit (a+b) i=digit a i+digit b i :=
    digit_add (fun j _ => (bound j).trans_le (Nat.pow_le_pow_right (by decide) supported))
  refine (fits_iff supported).mpr ⟨fun i _ => (sum i).symm ▸ bound i,?_⟩
  intro i inactive
  rw [sum,((fits_iff bitFit).mp first).2 i inactive,((fits_iff bitFit).mp second).2 i inactive,Nat.zero_add]

private theorem fits_select {count bits x y : ℕ} (supported : bits ≤ width)
    (input : fits count bits x=true) : fits count bits (x &&& y)=true := by
  obtain ⟨low,high⟩ := (fits_iff supported).mp input
  refine (fits_iff supported).mpr ⟨?_,?_⟩
  · intro i active
    rw [digit_and]
    exact Nat.and_le_left.trans_lt (low i active)
  · intro i inactive
    rw [digit_and,high i inactive,Nat.zero_and]

def compute (unit x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | bit+1 =>
    let flags := (y >>> bit) &&& unit
    compute unit x y bit + (x &&& (flags*(radix-1)))*2^bit

theorem zero_left (unit y bits : ℕ) : compute unit 0 y bits=0 := by
  induction bits with
  | zero => rfl
  | succ bit earlier => simp [compute,earlier]

theorem zero_right (unit x bits : ℕ) : compute unit x 0 bits=0 := by
  induction bits with
  | zero => rfl
  | succ bit earlier => simp [compute,earlier]

theorem compute_eq {count x y bits : ℕ} (input : fits count 112 x=true) (supported : bits ≤ 16) :
    bitProduct count x y bits=some (compute (splat count 1) x y bits) ∧
      fits count (128+bits) (compute (splat count 1) x y bits)=true := by
  induction bits with
  | zero => simp [bitProduct,compute,fits]
  | succ bit previous =>
    obtain ⟨result,priorFits⟩ := previous (by omega)
    have select : x &&& (((y >>> bit) &&& splat count 1)*(radix-1))=selected count x y bit := by
      simp only [selected,extract,show 2^1-1=1 by decide]
    have termFits : fits count 128 (selected count x y bit*2^bit)=true :=
      mul_fits (i:=112) (j:=bit+1) (by decide) (by omega)
        (fits_select (by decide) input)
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self bit))
    have currentWidth : 128+bit ≤ width := by unfold width; omega
    have nextWidth : 128+bit+1 ≤ width := by unfold width; omega
    refine ⟨?_,?_⟩
    · rw [bitProduct,result,compute,select]
      change checkedAdd count _ _=some _
      simp only [checkedAdd,fits_widen (show 128+bit ≤ 159 by omega) (by decide) priorFits,
        fits_widen (by decide : 128 ≤ 159) (by decide) termFits,Bool.and_self,ite_true]
    · rw [compute,select]
      exact fits_sum nextWidth priorFits (fits_widen (show 128 ≤ 128+bit by omega) currentWidth termFits)

#print axioms compute_eq

end OppermannP2.HalfTerminalQuadratic.PackedProduct
