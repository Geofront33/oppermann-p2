module

public import LegendreP2.SimdMin

@[expose] public section

namespace LegendreP2.FiniteSieve.SimdWords

def selected (K x y b : ℕ) := x &&& (extract K y b 1*(radix-1))

private theorem selected_get {K i b : ℕ} (hi : i<K) (hb : b<32) (x y : ℕ) :
    digit (selected K x y b) i = digit x i*((digit y i/2^b)%2) := by
  have flags (j : ℕ) (hj : j<K) : digit (extract K y b 1) j=(digit y j/2^b)%2 := by
    simpa using extract_get (off:=b) (count:=1) hj (by unfold width;omega) y
  have room (j : ℕ) (hj : j≤ i) : digit (extract K y b 1) j*(radix-1)<radix := by
    rw [flags j (by omega)]
    have := Nat.mod_lt (digit y j/2^b) (by decide : 0<2)
    rcases (by omega : (digit y j/2^b)%2=0 ∨ (digit y j/2^b)%2=1) with z|z <;> simp [z,radix,width]
  rw [selected,digit_and,digit_mul room,flags _ hi]
  have := Nat.mod_lt (digit y i/2^b) (by decide : 0<2)
  rcases (by omega : (digit y i/2^b)%2=0 ∨ (digit y i/2^b)%2=1) with z|z
  · simp [z]
  · simp only [z,one_mul,mul_one,radix,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (digit_lt _ _)

def bitProduct (K x y : ℕ) : ℕ→Option ℕ
  | 0 => some 0
  | b+1 => do
    let z ← bitProduct K x y b
    checkedAdd K z (selected K x y b * 2^b)

private theorem expand (a b : ℕ) : a%2^(b+1)=a%2^b+(a/2^b%2)*2^b := by
  rw [pow_succ]
  have e := Nat.mod_add_div (a%(2^b*2)) (2^b)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at e
  simpa only [Nat.mul_comm (2^b)] using e.symm

private theorem bitProduct_get {K x y b out : ℕ} (hx : fits K 112 x=true) (hb : b≤32)
    (h : bitProduct K x y b=some out) {i : ℕ} (hi : i<K) :
    digit out i=digit x i*(digit y i%2^b) := by
  induction b generalizing out with
  | zero => simp [bitProduct] at h;subst out;rw [pow_zero,Nat.mod_one,Nat.mul_zero];simp [digit]
  | succ b ih =>
    simp only [bitProduct] at h
    cases prev : bitProduct K x y b with
    | none => simp [prev] at h
    | some z =>
      simp only [prev,Option.bind_some] at h
      have room (j : ℕ) (hj : j≤ i) : digit (selected K x y b) j*2^b<radix := by
        rw [selected_get (by omega) (by omega)]
        have t := Nat.mod_lt (digit y j/2^b) (by decide : 0<2)
        have small := fits_bound (by decide : 112≤width) hx j
        have powb := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤32 by omega)
        have a1 := Nat.mul_le_mul_left (digit x j) (by omega : (digit y j/2^b)%2 ≤ 1)
        rw [Nat.mul_one] at a1
        have cap := Nat.mul_le_mul (a1.trans small.le) powb
        exact cap.trans_lt (by decide : 2^112*2^32<radix)
      rw [checkedAdd_get h i,ih (by omega) prev,digit_mul room,selected_get hi (by omega),expand]
      ring

/-- Lane-wise multiplication by a nonnegative coefficient of up to 32 bits.
The coefficient can vary across the packed score vector. -/
def checkedHadamard (K bits x y : ℕ) : Option ℕ := do
  if bits>32 || !fits K 112 x || !fits K bits y then none else bitProduct K x y bits

theorem checkedHadamard_get {K bits x y out i : ℕ} (h : checkedHadamard K bits x y=some out)
    (hi : i<K) : digit out i=digit x i*digit y i := by
  unfold checkedHadamard at h
  split at h
  · contradiction
  rename_i good
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',not_or] at good
  have hb : bits≤32 := by omega
  have hx : fits K 112 x=true := by cases z : fits K 112 x <;> simp_all
  have hy : fits K bits y=true := by cases z : fits K bits y <;> simp_all
  rw [bitProduct_get hx hb h hi,Nat.mod_eq_of_lt (fits_bound (by unfold width;omega) hy i)]

end LegendreP2.FiniteSieve.SimdWords
