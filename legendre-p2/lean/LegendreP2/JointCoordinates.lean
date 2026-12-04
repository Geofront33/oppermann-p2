module

public import LegendreP2.JointWordExpr

@[expose] public section

namespace LegendreP2.Joint.Packed
open FiniteSieve.SimdWords

def coordinateTree (start : ℕ) : ℕ→ℕ
  | 0=>bias+4*start
  | n+1=>
    let half:=2^n
    mix half (coordinateTree start n) ((coordinateTree (start+half) n) <<< (width*half))

private theorem coordinateDigit (start depth i : ℕ) (hi : i<2^depth) (limit : start+2^depth≤8192) :
    digit (coordinateTree start depth) i=bias+4*(start+i) := by
  induction depth generalizing start i with
  | zero =>
    have eq : i=0 := by simp at hi;omega
    subst i
    change digit (bias+4*start) 0=_
    rw [digit_zero,Nat.mod_eq_of_lt (by unfold bias radix width; omega)]
    simp
  | succ n ih =>
    rw [coordinateTree,mix_get]
    rw [pow_succ] at hi limit
    split_ifs with left
    · exact ih _ _ left (by omega)
    · have p : i=2^n+(i-2^n) := by omega
      set w:=coordinateTree (start+2^n) n
      have shift : digit (w <<< (width*2^n)) i=digit w (i-2^n) := by
        conv_lhs=>rw [p,←digit_drop]
        simp [drop,Nat.shiftLeft_shiftRight]
      rw [shift,ih _ _ (by omega) (by omega)]
      omega

def count : ℕ :=6559+1
def coords := mix count (coordinateTree 0 13) 0

theorem coords_get {i : ℕ} (hi : i<count) : view coords i=(4*i:ℕ) := by
  rw [view,coords,mix_get,if_pos hi,coordinateDigit 0 13 i (by dsimp [count] at hi; omega) (by decide)]
  push_cast;ring

end LegendreP2.Joint.Packed
