module

public import LegendreP2.JointLaneProduct

@[expose] public section

namespace LegendreP2.Joint.Packed
open FiniteSieve.SimdWords

def chosen (mask x y b : ℕ) := x &&& (((y >>> b) &&& mask)*(radix-1))

private theorem chosen_get {K i b : ℕ} (hi : i<K) (hb : b<32) (x y : ℕ) :
    digit (chosen (splat K 1) x y b) i=digit x i*(digit y i/2^b%2) := by
  have flags (j : ℕ) (hj : j<K) : digit (extract K y b 1) j=digit y j/2^b%2 := by
    simpa using extract_get (off:=b) (count:=1) hj (by unfold width;omega) y
  have room (j : ℕ) (hj : j ≤ i) : digit (extract K y b 1) j*(radix-1)<radix := by
    rw [flags j (by omega)]
    have p:=Nat.mod_lt (digit y j/2^b) (by decide : 0<2)
    rcases (by omega : digit y j/2^b%2=0 ∨ digit y j/2^b%2=1) with h|h <;> simp [h,radix,width]
  change digit (x &&& (extract K y b 1*(radix-1))) i=_
  rw [digit_and,digit_mul room,flags i hi]
  have p:=Nat.mod_lt (digit y i/2^b) (by decide : 0<2)
  rcases (by omega : digit y i/2^b%2=0 ∨ digit y i/2^b%2=1) with h|h
  · simp [h]
  · simp only [h,one_mul,mul_one,radix,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (digit_lt _ _)

private theorem next_bit (a b : ℕ) : a%2^(b+1)=a%2^b+(a/2^b%2)*2^b := by
  rw [pow_succ]
  have e:=Nat.mod_add_div (a%(2^b*2)) (2^b)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at e
  simpa only [Nat.mul_comm (2^b)] using e.symm

def foldBits (mask x y : ℕ) : ℕ→ℕ
  | 0=>0
  | b+1=>foldBits mask x y b+(chosen mask x y b <<< b)

private theorem foldBits_get {K x y b : ℕ} (hx : fits K 112 x=true) (bits : b≤32) :
    ∀i, i<K → digit (foldBits (splat K 1) x y b) i=digit x i*(digit y i%2^b) := by
  induction b with
  | zero=>intro i _;simp only [foldBits,pow_zero,Nat.mod_one,Nat.mul_zero,digit,Nat.zero_shiftRight,Nat.zero_mod]
  | succ b ih=>
    intro i hi
    have half : b<32 := by omega
    have space (j : ℕ) (hj : j<K) : digit (chosen (splat K 1) x y b) j*2^b<radix := by
      rw [chosen_get hj half]
      have bit := Nat.mod_lt (digit y j/2^b) (by decide : 0<2)
      have u:=Nat.mul_le_mul_left (digit x j) (by omega : digit y j/2^b%2≤1)
      rw [Nat.mul_one] at u
      have max:=Nat.mul_le_mul (u.trans (fits_bound (by decide : 112≤width) hx j).le)
        (Nat.pow_le_pow_right (n:=2) (by decide) (show b≤32 by omega))
      exact max.trans_lt (by decide : 2^112*2^32<radix)
    have joined (j : ℕ) (hj : j<K) :
        digit (foldBits (splat K 1) x y b) j+digit (chosen (splat K 1) x y b <<< b) j =
        digit x j*(digit y j%2^(b+1)) := by
      rw [ih (by omega) j hj,Nat.shiftLeft_eq,digit_mul (fun u h=>space u (by omega)),chosen_get hj half,next_bit]
      ring
    rw [foldBits,digit_add (fun j hj=>by
      rw [joined j (by omega)]
      have bound:=Nat.mul_lt_mul_of_lt_of_lt (fits_bound (by decide : 112≤width) hx j)
        (Nat.mod_lt (digit y j) (Nat.two_pow_pos (b+1)))
      apply bound.trans_le
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold width;omega))]
    exact joined i hi

/-- The growing partial product uses at most 144 bits of each 160-bit
lane. Two whole-word checks at entry cover every addition in the loop. -/
def fastHadamard (K bits x y : ℕ) : Option ℕ :=
  if bits>32 || !fits K 112 x || !fits K bits y then none else
    some (foldBits (splat K 1) x y bits)

theorem fastHadamard_get {K bits x y out i : ℕ} (h : fastHadamard K bits x y=some out) (hi : i<K) :
    digit out i=digit x i*digit y i := by
  unfold fastHadamard at h
  split at h
  · contradiction
  · rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',not_or] at good
    have hb : bits≤32 := by omega
    have hx : fits K 112 x=true := by cases e : fits K 112 x <;> simp_all
    have hy : fits K bits y=true := by cases e : fits K bits y <;> simp_all
    cases h
    rw [foldBits_get hx hb i hi,Nat.mod_eq_of_lt (fits_bound (by unfold width;omega) hy i)]

end LegendreP2.Joint.Packed
