module

public import LegendreP2.DyadicWeightedMass
public import LegendreP2.Elementary

@[expose] public section

namespace LegendreP2.DyadicPrimeMass
open Finset
noncomputable section

def massUpper (Q a b : ℕ) : ℤ :=
  let d := b-a
  let L := 69*a/400
  (Elementary.up (Q*d) a:ℤ) - ((Q*d^2/(2*a^2):ℕ):ℤ) +
    (Elementary.up (Q*d^3) (3*a^3):ℤ) + (Elementary.up (650*Q) (L^5):ℤ)

def massLower (Q a b : ℕ) : ℤ :=
  let d := b-a
  let L := 69*a/400
  max 0 (((Q*d/a:ℕ):ℤ) - (Elementary.up (Q*d^2) (2*a^2):ℤ) -
    (Elementary.up (650*Q) (L^5):ℤ))

private theorem round_div (m n : ℕ) (hn : 0<n) :
    ((m/n:ℕ):ℝ)≤(m:ℝ)/n ∧ (m:ℝ)/n≤(Elementary.up m n:ℝ) := by
  have p : 0<(n:ℝ) := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ p).mpr
    exact_mod_cast Nat.div_mul_le_self m n
  · apply (div_le_iff₀ p).mpr
    have upper : m≤Elementary.up m n*n := by
      rw [mul_comm]
      exact (ceilDiv_le_iff_le_mul hn).mp (le_refl (m ⌈/⌉ n))
    exact_mod_cast upper

private theorem round_upper (Q : ℕ) {a b : ℕ} (ha : 0<a) (hab : a≤b) (hL : 0<69*a/400) :
    let x := ((b:ℝ)-a)/a
    (Q:ℝ)*(x-x^2/2+x^3/3+650/((69*a/400:ℕ):ℝ)^5)≤(massUpper Q a b:ℝ) := by
  dsimp only
  let d := b-a
  have bd : (d:ℝ)=(b:ℝ)-a := Nat.cast_sub hab
  rw [←bd]
  have u := (round_div (Q*d) a ha).2
  have v := (round_div (Q*d^2) (2*a^2) (by positivity)).1
  have w := (round_div (Q*d^3) (3*a^3) (by positivity)).2
  have r := (round_div (650*Q) ((69*a/400)^5) (by positivity)).2
  push_cast at u v w r
  unfold massUpper
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow] at u v w r ⊢
  linarith only [u,v,w,r]

/-- Both directed-rounding implementations use the same half-open prime
range. Q may be chosen independently of the cell. -/
theorem rounded_mass (theta : Theta4) (Q : ℕ) {a b : ℕ} (hab : a<b) (span : b≤a+4)
    (minLog : 26≤69*a/400) :
    let S := ∑ p∈block a b,(1:ℝ)/p
    (massLower Q a b:ℝ) ≤ Q*S ∧ Q*S ≤ (massUpper Q a b:ℝ) := by
  dsimp only
  let d := b-a
  let L := 69*a/400
  have ha : 0<a := by omega
  have hL : 0<L := by dsimp [L]; omega
  have hQ : 0≤(Q:ℝ) := Nat.cast_nonneg _
  have pos : 0≤(Q:ℝ)*(∑ p∈block a b,(1:ℝ)/p) := by positivity
  have linear := round_div (Q*d) a ha
  have square := round_div (Q*d^2) (2*a^2) (by positivity)
  have cube := round_div (Q*d^3) (3*a^3) (by positivity)
  have tail := round_div (650*Q) (L^5) (by positivity)
  have env := block_bounds theta hab span minLog
  change ((b:ℝ)-a)/a-(((b:ℝ)-a)/a)^2/2-650/(L:ℝ)^5 ≤ _ ∧ _ ≤
    ((b:ℝ)-a)/a-(((b:ℝ)-a)/a)^2/2+(((b:ℝ)-a)/a)^3/3+650/(L:ℝ)^5 at env
  have bd : (d:ℝ)=(b:ℝ)-a := Nat.cast_sub hab.le
  rw [←bd] at env
  have lo := mul_le_mul_of_nonneg_left env.1 hQ
  have hi := mul_le_mul_of_nonneg_left env.2 hQ
  push_cast at linear square cube tail
  unfold massLower massUpper
  simp only [Int.cast_max,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_zero]
  change max 0 _ ≤ _ ∧ _ ≤ _
  constructor
  · apply max_le pos
    dsimp only [d,L] at *
    obtain ⟨u,_⟩ := linear
    obtain ⟨_,v⟩ := square
    obtain ⟨_,w⟩ := tail
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow] at u v w lo ⊢
    linarith only [lo,u,v,w]
  · have out := round_upper Q ha hab.le hL
    dsimp only at out
    rw [←bd] at out
    simpa only [massUpper,Int.cast_sub,Int.cast_add,Int.cast_natCast] using hi.trans out

/-- Integer entry used by the marked-prime loop. All four divisions have
the same direction as the program, including the subtracted floor. -/
def weightedUpper (Q a b Y : ℕ) : ℕ :=
  let m := (massUpper Q a b).toNat
  min (Elementary.up (Elementary.up (Q*(Y-a)) Y * m) Q) (m-Q*(b-a)/Y)

theorem rounded_weighted (theta : Theta4) {Q a b Y : ℕ} (hQ : 0<Q)
    (hab : a<b) (span : b≤a+4) (minLog : 26≤69*a/400) (hy : b≤Y) :
    (Q:ℝ)*(∑ p∈block a b,(1-Real.log p/Real.log (boundary Y))/p)≤weightedUpper Q a b Y := by
  let S := ∑ p∈block a b,(1-Real.log p/Real.log (boundary Y))/p
  let x := ((b:ℝ)-a)/a
  let U := x-x^2/2+x^3/3+650/((69*a/400:ℕ):ℝ)^5
  let m := (massUpper Q a b).toNat
  have ha : 0<a := by omega
  have y : 0<Y := by omega
  have yp : 0<(Y:ℝ) := by exact_mod_cast y
  have qp : 0<(Q:ℝ) := by exact_mod_cast hQ
  have c : 0≤1-(a:ℝ)/Y := sub_nonneg.mpr ((div_le_one yp).mpr (by exact_mod_cast hab.le.trans hy))
  have r := weighted_block theta hab span minLog hy
  change S≤min ((1-(a:ℝ)/Y)*U) (U-((b:ℝ)-a)/Y) at r
  have envelope : (Q:ℝ)*U ≤ m := by
    apply (round_upper Q ha hab.le (by omega)).trans
    exact_mod_cast Int.self_le_toNat (massUpper Q a b)
  have rate := (round_div (Q*(Y-a)) Y y).2
  push_cast [Nat.cast_sub (hab.le.trans hy)] at rate
  have floor := (round_div (Q*(b-a)) Y y).1
  push_cast [Nat.cast_sub hab.le] at floor
  have first : (Q:ℝ)*S≤Elementary.up (Elementary.up (Q*(Y-a)) Y*m) Q := calc
    _ ≤ (1-(a:ℝ)/Y)*((Q:ℝ)*U) := by
      have h := mul_le_mul_of_nonneg_left (r.trans (min_le_left ..)) qp.le
      linarith only [h]
    _ ≤ (1-(a:ℝ)/Y)*m := mul_le_mul_of_nonneg_left envelope c
    _ ≤ (Elementary.up (Q*(Y-a)) Y:ℝ)*m/Q := by
      apply (le_div_iff₀ qp).mpr
      have rd : (1-(a:ℝ)/Y)*Q ≤ Elementary.up (Q*(Y-a)) Y := by
        apply le_trans _ rate
        field_simp
        exact le_rfl
      linarith only [mul_le_mul_of_nonneg_right rd (Nat.cast_nonneg m : 0≤(m:ℝ))]
    _ ≤ _ := by simpa using (round_div (Elementary.up (Q*(Y-a)) Y*m) Q hQ).2
  have second : (Q:ℝ)*S≤((m-Q*(b-a)/Y:ℕ):ℝ) := by
    have r' := mul_le_mul_of_nonneg_left (r.trans (min_le_right ..)) qp.le
    have sub : (m:ℝ)-(Q*(b-a)/Y:ℕ) ≤ ((m-Q*(b-a)/Y:ℕ):ℝ) := by
      by_cases ord : Q*(b-a)/Y≤m
      · rw [Nat.cast_sub ord]
      · have ord' := (not_le.mp ord).le
        rw [Nat.sub_eq_zero_of_le ord',Nat.cast_zero]
        exact sub_nonpos.mpr (by exact_mod_cast ord')
    simp only [div_eq_mul_inv] at r' floor
    linarith only [r',envelope,floor,sub]
  unfold weightedUpper
  rw [Nat.cast_min]
  exact le_min first second

end
end LegendreP2.DyadicPrimeMass
