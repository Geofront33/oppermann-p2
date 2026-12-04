module

public import LegendreP2.SimdMin
public import LegendreP2.RosserFixedStage

@[expose] public section

namespace LegendreP2.Rosser.Groups.VectorWords
open FiniteSieve.SimdWords

def mulUp (L w c : ℕ) : Option ℕ := do
  if !(fits L 76 w) || 2^74 ≤ c then none else
    let t ← checkedAdd L (w*c) (splat L (Q-1))
    return extract L t 48 112

theorem mulUp_get {L w c z : ℕ} (check:mulUp L w c=some z) {i : ℕ} (hi:i<L) :
    digit z i=qmul c (digit w i) := by
  unfold mulUp at check
  split at check
  · contradiction
  rename_i ok
  have good:fits L 76 w=true ∧ c<2^74:=by simpa using ok
  cases e:checkedAdd L (w*c) (splat L (Q-1)) with
  | none=>simp [e] at check
  | some t=>
    simp [e] at check;subst z
    rw [extract_get hi (by decide)]
    have fit (k : ℕ) : digit w k<2^76:=fits_bound (by decide) good.1 k
    have product (k : ℕ) : digit w k*c<radix:=by
      exact (Nat.mul_lt_mul_of_le_of_lt (fit k).le good.2 (Nat.two_pow_pos 76)).trans_le (by decide)
    rw [checkedAdd_get e i,digit_mul (fun k _=>product k),digit_splat _ _ _ (by decide),if_pos hi]
    have ceiling : (digit w i*c+(Q-1))/2^48<2^112 := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      have h := Nat.mul_lt_mul_of_le_of_lt (fit i).le good.2 (Nat.two_pow_pos 76)
      unfold Q;omega
    rw [Nat.mod_eq_of_lt ceiling]
    unfold qmul Elementary.up Q
    rw [Nat.mul_comm c];omega

def zeroMask (L capped : ℕ) :=
  let flags:=extract L capped 48 1
  (splat L (radix-1)) ^^^ (flags*(radix-1))

private theorem digit_xor (a b i : ℕ) : digit (a ^^^ b) i=digit a i ^^^ digit b i := by
  simp only [digit,radix,Nat.shiftRight_xor_distrib,Nat.xor_mod_two_pow]

theorem zeroMask_get (L w : ℕ) {i : ℕ} (hi:i<L) (le:digit w i≤Q) :
    digit (zeroMask L w) i=if digit w i=Q then 0 else radix-1 := by
  have small (k : ℕ) (hk:k ≤ i) : digit (extract L w 48 1) k*(radix-1)<radix := by
    rw [extract_get (hk.trans_lt hi) (by decide)]
    have bit:=Nat.mod_two_eq_zero_or_one (digit w k/2^48)
    change digit w k/2^48%2*(radix-1)<radix
    rcases bit with eq|eq <;>rw [eq] <;>decide
  rw [zeroMask,digit_xor,digit_mul small,digit_splat _ _ _ (by decide),if_pos hi,extract_get hi (by decide)]
  by_cases cap:digit w i=Q
  · rw [if_pos cap,cap];decide
  · have low:digit w i<2^48:=lt_of_le_of_ne le cap
    rw [if_neg cap, Nat.div_eq_of_lt low];simp

theorem cleared_get (L w x : ℕ) {i : ℕ} (hi:i<L) (le:digit w i≤Q) :
    digit (x &&& zeroMask L w) i=if digit w i=Q then 0 else digit x i := by
  rw [digit_and,zeroMask_get _ _ hi le]
  split
  · simp
  · change digit x i &&& (2^width-1)=digit x i
    rw [Nat.and_two_pow_sub_one_eq_mod];exact Nat.mod_eq_of_lt (digit_lt x i)

def rev (L j : ℕ) := L-1-j

def shifted (L x n : ℕ) := mix (L-n) (drop x n) (splat L (digit x (L-1)))

theorem shifted_get {L j : ℕ} (hj:j<L) (x n : ℕ) :
    digit (shifted L x n) (rev L j)=digit x (rev L (j-n)) := by
  rw [shifted,mix_get];split
  · rename_i e;rw [digit_drop];congr 1;unfold rev at *;omega
  · rename_i e;rw [digit_splat _ _ _ (digit_lt ..),if_pos (by unfold rev;omega)];congr 1;unfold rev at *;omega

def above (L t x : ℕ) := mix (L-t) x 0

theorem above_get {L j : ℕ} (hj:j<L) (t x : ℕ) :
    digit (above L t x) (rev L j)=if t≤j then digit x (rev L j) else 0 := by
  rw [above,mix_get];have h: rev L j < L-t ↔ t≤j := by unfold rev;omega
  by_cases hh:t≤j
  · rw [if_pos (h.mpr hh),if_pos hh]
  · rw [if_neg (mt h.mp hh),if_neg hh];simp [digit]

def slab (L lo hi x : ℕ) := above L lo (mix (L-hi) 0 x)

theorem slab_get {L j : ℕ} (hj:j<L) (lo hi x : ℕ) :
    digit (slab L lo hi x) (rev L j)=if lo≤j ∧ j<hi then digit x (rev L j) else 0 := by
  rw [slab,above_get hj,mix_get];have h: rev L j < L-hi ↔ hi≤j := by unfold rev;omega
  by_cases a:lo≤j <;>by_cases b:hi≤j <;>simp [a,b,h.mpr,mt h.mp,show j<hi ↔ ¬hi≤j by omega,digit]

end LegendreP2.Rosser.Groups.VectorWords
