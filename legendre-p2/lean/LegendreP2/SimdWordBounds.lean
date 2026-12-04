module

public import LegendreP2.SimdWords

@[expose] public section

namespace LegendreP2.FiniteSieve.SimdWords

theorem ext_digits {a b : ℕ} (all : ∀i, digit a i=digit b i) : a=b := by
  apply Nat.eq_of_testBit_eq
  intro j
  have k := congrArg (fun t : ℕ => t.testBit (j%width)) (all (j/width))
  have lo := Nat.mod_lt j (show 0<width by decide)
  have cut : width*(j/width)+j%width=j := by simpa [Nat.add_comm] using Nat.mod_add_div j width
  simpa only [digit,radix,Nat.testBit_mod_two_pow,decide_eq_true lo,Bool.true_and,Nat.testBit_shiftRight,cut] using k

theorem fits_iff {K bits a : ℕ} (hb : bits≤width) : fits K bits a=true ↔
    (∀ (i : ℕ), i < K → digit a i < 2^bits) ∧ (∀ (i : ℕ), K ≤ i → digit a i = 0) := by
  have mask : 2^bits-1<radix := by
    have p:=Nat.two_pow_pos bits
    have c : 2^bits≤radix := Nat.pow_le_pow_right (by decide) hb
    omega
  constructor
  · intro ok
    refine ⟨fun i _=>fits_bound hb ok i,?_⟩
    intro i hi
    have eq : a &&& splat K (2^bits-1)=a := eq_of_beq ok
    have d:=congrArg (digit · i) eq
    rw [digit_and,digit_splat _ _ _ mask,if_neg (by omega),Nat.and_zero] at d
    exact d.symm
  · rintro ⟨low,high⟩
    apply beq_iff_eq.mpr
    apply ext_digits
    intro i
    rw [digit_and,digit_splat _ _ _ mask]
    by_cases hi : i<K
    · rw [if_pos hi,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (low i hi)]
    · rw [if_neg hi,Nat.and_zero,high i (by omega)]

theorem mul_fits {K a c i j t : ℕ} (bit : t≤width) (sum : i+j≤t) (ok : fits K i a=true) (hc : c<2^j) :
    fits K t (a*c)=true := by
  have size : i≤width := by omega
  obtain ⟨active,ends⟩:=(fits_iff size).mp ok
  have bound (u : ℕ) : digit a u*c<2^t := by
    have small:=fits_bound size ok u
    have pw:=Nat.mul_lt_mul_of_lt_of_lt small hc
    rw [←pow_add] at pw
    exact pw.trans_le (Nat.pow_le_pow_right (by decide) sum)
  have digitEq (k : ℕ) : digit (a*c) k=digit a k*c :=
    digit_mul (fun u _=>(bound u).trans_le (Nat.pow_le_pow_right (by decide) bit))
  exact (fits_iff bit).mpr ⟨fun i _=>(digitEq i).symm ▸ bound i,
    fun i hi=>by rw [digitEq,ends i hi,Nat.zero_mul]⟩

theorem splat_fits (K v t : ℕ) (bit : t≤width) (h : v<2^t) : fits K t (splat K v)=true := by
  have bound : v<radix:=h.trans_le (Nat.pow_le_pow_right (by decide) bit)
  exact (fits_iff bit).mpr ⟨fun i hi=>by rwa [digit_splat _ _ _ bound,if_pos hi],
    fun i hi=>by rw [digit_splat _ _ _ bound,if_neg (by omega)]⟩

end LegendreP2.FiniteSieve.SimdWords
