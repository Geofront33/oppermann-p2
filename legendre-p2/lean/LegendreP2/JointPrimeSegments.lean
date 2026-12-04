module

public import LegendreP2.CompletePrimeCounts

@[expose] public section

namespace LegendreP2.Joint.PrimeSegments
open Finset CompletePrimes
set_option maxHeartbeats 550000

/-- Bit i marks a multiple of p in the translated interval, including its left endpoint. -/
def stripeAt (base width p : ℕ) :=
  stripe p (((width+p)/p).log2+1) >>> (base%p)

theorem stripeAt_spec {base width p i : ℕ} (pos : 0<p) (lt : i<width) :
    (stripeAt base width p).testBit i=true ↔ p∣base+i := by
  have room : width+p<2^(((width+p)/p).log2+1)*p :=
    (Nat.div_lt_iff_lt_mul pos).mp Nat.lt_log2_self
  have r:=Nat.mod_lt base pos
  have bounded : base%p+i<2^(((width+p)/p).log2+1)*p := by omega
  rw [stripeAt,Nat.testBit_shiftRight,stripe_spec pos]
  simp only [Nat.add_comm i (base%p),bounded,and_true]
  have decomp:=Nat.mod_add_div base p
  have dm : p∣p*(base/p) := dvd_mul_right p _
  constructor
  · intro dh
    have :=dvd_add dh dm
    rwa [show base%p+i+p*(base/p)=base+i by omega] at this
  · intro dh
    have sum : p∣base%p+i+p*(base/p) := by rwa [show base%p+i+p*(base/p)=base+i by omega]
    exact (Nat.dvd_add_iff_left dm).mpr sum

/-- Union of prime-divisor stripes over one complete binary range. -/
def marked (base width a : ℕ) : ℕ→ℕ
  | 0=>if smallPrime a then stripeAt base width a else 0
  | k+1=>marked base width a k ||| marked base width (a+2^k) k

theorem marked_spec {base width i : ℕ} (hi : i<width) (k a : ℕ) :
    (marked base width a k).testBit i=true ↔ ∃p,a≤p ∧ p<a+2^k ∧ p.Prime ∧ p∣base+i := by
  induction k generalizing a with
  | zero =>
    simp only [marked,pow_zero,smallPrime_spec]
    split_ifs with hp
    · rw [stripeAt_spec hp.pos hi]
      constructor
      · intro h;exact ⟨a,le_rfl,by omega,hp,h⟩
      · rintro ⟨d,h₁,h₂,_,h⟩;simpa [show d=a by omega] using h
    · simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
      rintro ⟨d,h₁,h₂,hP,_⟩;exact hp (by simpa [show d=a by omega] using hP)
  | succ k ih =>
    rw [marked,Nat.testBit_or,Bool.or_eq_true,ih,ih,pow_succ,Nat.mul_two]
    constructor
    · rintro (⟨d,lo,hi,h⟩|⟨d,lo,hi,h⟩) <;> exact ⟨d,by omega,by omega,h⟩
    · rintro ⟨d,lo,hi,h⟩
      by_cases hl : d<a+2^k
      · exact .inl ⟨d,lo,hl,h⟩
      · exact .inr ⟨d,by omega,by omega,h⟩

def word (base width : ℕ) := complement (marked base width 2 13) width

/-- Every bit is identified with primality for every integer in the segment.
This includes each cutoff shared by successive segments. -/
theorem bit {base width i : ℕ} (early : 8194≤base) (top : base+width≤2^26) (hi : i<width) :
    (word base width).testBit i=true ↔ (base+i).Prime := by
  simp only [word,complement,Nat.testBit_mod_two_pow,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,hi,decide_true,Bool.true_and,Bool.xor_true,Bool.not_eq_true']
  have inv (b : Bool) : b=false ↔ ¬b=true := by cases b <;> decide
  rw [inv,marked_spec hi]
  constructor
  · intro unmarked
    by_contra np
    have gt : 1<base+i := by omega
    have pr:=Nat.minFac_prime gt.ne'
    have hsq : (base+i).minFac^2≤base+i := Nat.minFac_sq_le_self (by omega) np
    have bd : (base+i).minFac<2+2^13 := by
      by_contra! b
      have sq:=Nat.pow_le_pow_left b 2
      norm_num at sq
      omega
    exact unmarked ⟨_,pr.two_le,bd,pr,Nat.minFac_dvd _⟩
  · rintro prime ⟨d,lo,bd,dp,div⟩
    rcases (Nat.dvd_prime prime).mp div with h|h
    · exact dp.ne_one h
    · omega

/-- Count all genuine primes between two integer cuts inside one verified segment. -/
theorem subcount {base width a b k : ℕ} (early : 8194≤base) (top : base+width≤2^26)
    (end_ : b≤width) (order : a≤b) (room : b-a≤8*2^k) :
    countBits k (((word base width >>> a)%(2^(b-a))))=
      ((range (b-a)).filter (fun t=>(base+(a+t)).Prime)).card := by
  rw [countBits_spec]
  let P:=fun t=>(base+(a+t)).Prime
  have reduced : ∀ t, ((((word base width >>> a)%2^(b-a)).testBit t).toNat)=
      if t<b-a ∧ P t then 1 else 0 := by
    intro t
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    by_cases fit : t<b-a
    · have bt:=bit (i:=a+t) early top (by omega)
      by_cases hp : P t
      · have v : (word base width).testBit (a+t)=true := bt.mpr hp
        simp [fit,v,hp]
      · have nz : ¬(word base width).testBit (a+t)=true := by
          exact mt bt.mp hp
        have z : (word base width).testBit (a+t)=false := by
          cases h:(word base width).testBit (a+t) <;> simp_all
        simp [fit,z,hp]
    · simp [fit]
  simp_rw [reduced]
  rw [sum_boole]
  apply congrArg Finset.card
  ext i
  simp [P]
  omega

end LegendreP2.Joint.PrimeSegments
