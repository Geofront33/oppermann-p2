import LegendreP2.DyadicMassRounding
import OppermannP2.SievePointwise

/-! D4 at the finer physical-sieve addresses.  The new geometry and
estimates adapt the quarter-bit bounds from the frozen Legendre proof. -/

namespace OppermannP2.FinePrimeMass

open Finset Real LegendreP2
open LegendreP2.DusartReduction LegendreP2.DyadicPrimeMass

noncomputable section

def boundary (k : ℕ) : ℝ := (2:ℝ)^((k:ℝ)/16)

def block (a b : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊boundary a⌋₊ ⌊boundary b⌋₊).filter Nat.Prime

theorem boundary_log (k : ℕ) : log (boundary k)=(k:ℝ)/16*log 2 := by
  rw [boundary, log_rpow (by norm_num)]

private theorem not_prime_boundary (k : ℕ) (hk : 16 < k) {p : ℕ} (hp : p.Prime) :
    (p:ℝ)≠boundary k := by
  have eqn : boundary k=Cutpoints.edge ((8*k:ℕ):ℝ) := by
    unfold boundary Cutpoints.edge
    push_cast
    congr 1
    ring
  rw [eqn]
  exact PrimeMass.no_endpoint_prime hp (by omega)

theorem mem_block {a b p : ℕ} (ha : 16 < a) (hab : a ≤ b) :
    p∈block a b ↔ p.Prime ∧ boundary a ≤ p ∧ (p:ℝ) < boundary b := by
  have bp (k : ℕ) : 0 ≤ boundary k := Real.rpow_nonneg (by norm_num) _
  simp only [block,Finset.mem_filter,Finset.mem_Ioc,Nat.floor_lt (bp a),Nat.le_floor_iff (bp b)]
  constructor
  · rintro ⟨⟨l,r⟩,hp⟩
    exact ⟨hp,l.le,lt_of_le_of_ne r (not_prime_boundary b (by omega) hp)⟩
  · rintro ⟨hp,l,r⟩
    exact ⟨⟨lt_of_le_of_ne l (not_prime_boundary a ha hp).symm,r.le⟩,hp⟩

theorem block_geometry {a b : ℕ} (hab : a < b) (span : b ≤ a+16) (minLog : 26 ≤ 69*a/1600) :
    2 ≤ boundary a ∧ boundary a ≤ boundary b ∧ ((69*a/1600:ℕ):ℝ) ≤ log (boundary a) ∧
    log (boundary b/boundary a) ≤ 0.7 ∧
    log (log (boundary b))-log (log (boundary a))=log (1+((b:ℝ)-a)/a) := by
  have aLarge : 100 ≤ a := by omega
  have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have ha : (2:ℝ) ≤ boundary a := by
    calc (2:ℝ) = 2^(1:ℝ) := (rpow_one _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
           have h : (16:ℝ) ≤ a := by exact_mod_cast (show 16 ≤ a by omega)
           linarith)
  have ab : boundary a ≤ boundary b := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have ba : 0 < boundary a := by linarith
  have bb := ba.trans_le ab
  have L := (Nat.div_mul_le_self (69*a) 1600)
  have d : ((69*a/1600:ℕ):ℝ)*1600 ≤ 69*(a:ℝ) := by exact_mod_cast L
  have base : ((69*a/1600:ℕ):ℝ) ≤ log (boundary a) := by
    rw [boundary_log]
    nlinarith [mul_nonneg ap.le (sub_nonneg.mpr Real.log_two_gt_d9.le)]
  have s : (b:ℝ) ≤ a+16 := by exact_mod_cast span
  have short : log (boundary b/boundary a) ≤ 0.7 := by
    rw [Real.log_div bb.ne' ba.ne',boundary_log,boundary_log]
    nlinarith [mul_nonneg (sub_nonneg.mpr s) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le,Real.log_two_lt_d9]
  have ratio : log (log (boundary b))-log (log (boundary a))=log (1+((b:ℝ)-a)/a) := by
    rw [←Real.log_div (log_pos (by linarith : 1 < boundary b)).ne' (log_pos (by linarith : 1 < boundary a)).ne',
      boundary_log,boundary_log]
    congr 1
    field_simp [(log_pos (by norm_num : (1:ℝ) < 2)).ne',ap.ne']
    ring
  exact ⟨ha,ab,base,short,ratio⟩

/-- Outward bounds for the unweighted reciprocal mass in the actual half-open
sixteenth-bit score cell, as used by both pair estimators. -/
theorem block_bounds (theta : Theta4) {a b : ℕ} (hab : a < b) (span : b ≤ a+16)
    (minLog : 26 ≤ 69*a/1600) :
    let L : ℝ := (69*a/1600:ℕ)
    let x : ℝ := ((b:ℝ)-a)/a
    let mass := ∑ p∈block a b,(1:ℝ)/p
    x-x^2/2-650/L^5 ≤ mass ∧ mass ≤ x-x^2/2+x^3/3+650/L^5 := by
  dsimp only
  obtain ⟨ha,ab,base,short,ratio⟩ := block_geometry hab span minLog
  have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have err := abs_le.mp (reciprocal_error theta ha ab (by exact_mod_cast minLog) base short)
  have lb := log_bounds (by apply div_nonneg _ ap.le; exact sub_nonneg.mpr (by exact_mod_cast hab.le) :
    0 ≤ ((b:ℝ)-a)/a)
  rw [show (∑ p∈block a b,(1:ℝ)/p) = _ from PrimeMass.bin_eq (Nat.floor_mono ab)]
  unfold D at err
  constructor <;> linarith only [err.1,err.2,lb.1,lb.2,ratio]

/-- The two alternatives used for each marked sixteenth-bit block. -/
theorem weighted_block (theta : Theta4) {a b Y : ℕ} (hab : a < b) (span : b ≤ a+16)
    (minLog : 26 ≤ 69*a/1600) (hy : b ≤ Y) :
    let x := ((b:ℝ)-a)/a
    let U := x-x^2/2+x^3/3+650/((69*a/1600:ℕ):ℝ)^5
    (∑ p∈block a b, (1-log p/log (boundary Y))/p) ≤ min ((1-(a:ℝ)/Y)*U) (U-((b:ℝ)-a)/Y) := by
  dsimp only
  obtain ⟨ha,ab,base,short,ratio⟩ := block_geometry hab span minLog
  have pa : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have py : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have lp : 0 < log (2:ℝ) := log_pos (by norm_num)
  have ty : 0 < log (boundary Y) := by rw [boundary_log]; positivity
  have cap : log (boundary b) ≤ log (boundary Y) := by
    rw [boundary_log,boundary_log]
    gcongr
  have leftEq : log (boundary a)/log (boundary Y)=(a:ℝ)/Y := by
    rw [boundary_log,boundary_log]
    field_simp
  have subEq : (log (boundary b)-log (boundary a))/log (boundary Y)=((b:ℝ)-a)/Y := by
    rw [boundary_log,boundary_log,boundary_log]
    field_simp
  have no : 0 ≤ 1-(a:ℝ)/Y := sub_nonneg.mpr ((div_le_one py).mpr (by exact_mod_cast hab.le.trans hy))
  apply le_min
  · apply le_trans _ (mul_le_mul_of_nonneg_left (block_bounds theta hab span minLog).2 no)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨pr,low,_⟩ := (mem_block (by omega) hab.le).mp hp
    have logLow := log_le_log (by linarith : 0 < boundary a) low
    have weight : 1-log p/log (boundary Y) ≤ 1-(a:ℝ)/Y := by
      rw [←leftEq]
      gcongr
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_right weight (by positivity : 0 ≤ (p:ℝ)⁻¹)
  · have h := weighted_error theta ha ab (by exact_mod_cast minLog) base short cap
    rw [ratio,subEq] at h
    have logUp := (log_bounds (div_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast hab.le)) pa.le)).2
    unfold block
    linarith only [h,logUp]

def massUpper (Q a b : ℕ) : ℤ :=
  let d := b-a
  let L := 69*a/1600
  (Elementary.up (Q*d) a:ℤ) - ((Q*d^2/(2*a^2):ℕ):ℤ) +
    (Elementary.up (Q*d^3) (3*a^3):ℤ) + (Elementary.up (650*Q) (L^5):ℤ)

def massLower (Q a b : ℕ) : ℤ :=
  let d := b-a
  let L := 69*a/1600
  max 0 (((Q*d/a:ℕ):ℤ) - (Elementary.up (Q*d^2) (2*a^2):ℤ) -
    (Elementary.up (650*Q) (L^5):ℤ))

private theorem round_div (m n : ℕ) (hn : 0 < n) :
    ((m/n:ℕ):ℝ) ≤ (m:ℝ)/n ∧ (m:ℝ)/n ≤ (Elementary.up m n:ℝ) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ p).mpr
    exact_mod_cast Nat.div_mul_le_self m n
  · apply (div_le_iff₀ p).mpr
    have upper : m ≤ Elementary.up m n*n := by
      rw [mul_comm]
      exact (ceilDiv_le_iff_le_mul hn).mp (le_refl (m ⌈/⌉ n))
    exact_mod_cast upper

private theorem round_upper (Q : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hL : 0 < 69*a/1600) :
    let x := ((b:ℝ)-a)/a
    (Q:ℝ)*(x-x^2/2+x^3/3+650/((69*a/1600:ℕ):ℝ)^5) ≤ (massUpper Q a b:ℝ) := by
  dsimp only
  let d := b-a
  have bd : (d:ℝ)=(b:ℝ)-a := Nat.cast_sub hab
  rw [←bd]
  have u := (round_div (Q*d) a ha).2
  have v := (round_div (Q*d^2) (2*a^2) (by positivity)).1
  have w := (round_div (Q*d^3) (3*a^3) (by positivity)).2
  have r := (round_div (650*Q) ((69*a/1600)^5) (by positivity)).2
  push_cast at u v w r
  unfold massUpper
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,div_eq_mul_inv,mul_inv_rev,inv_pow,mul_pow] at u v w r ⊢
  linarith only [u,v,w,r]

/-- Both directed-rounding implementations use the same half-open prime
range. Q may be chosen independently of the cell. -/
theorem rounded_mass (theta : Theta4) (Q : ℕ) {a b : ℕ} (hab : a < b) (span : b ≤ a+16)
    (minLog : 26 ≤ 69*a/1600) :
    let S := ∑ p∈block a b,(1:ℝ)/p
    (massLower Q a b:ℝ) ≤ Q*S ∧ Q*S ≤ (massUpper Q a b:ℝ) := by
  dsimp only
  let d := b-a
  let L := 69*a/1600
  have ha : 0 < a := by omega
  have hL : 0 < L := by dsimp [L]; omega
  have hQ : 0 ≤ (Q:ℝ) := Nat.cast_nonneg _
  have pos : 0 ≤ (Q:ℝ)*(∑ p∈block a b,(1:ℝ)/p) := by positivity
  have linear := round_div (Q*d) a ha
  have square := round_div (Q*d^2) (2*a^2) (by positivity)
  have cube := round_div (Q*d^3) (3*a^3) (by positivity)
  have tail := round_div (650*Q) (L^5) (by positivity)
  have env := block_bounds theta hab span minLog
  change ((b:ℝ)-a)/a-(((b:ℝ)-a)/a)^2/2-650/(L:ℝ)^5 ≤ _ ∧ _ ≤ ((b:ℝ)-a)/a-(((b:ℝ)-a)/a)^2/2+(((b:ℝ)-a)/a)^3/3+650/(L:ℝ)^5 at env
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

private theorem up_scale_left (a b k : ℕ) (hb : 0 < b) (hk : 0 < k) :
    Elementary.up (k*a) (k*b) = Elementary.up a b := by
  change (k*a) ⌈/⌉ (k*b) = a ⌈/⌉ b
  have same (c : ℕ) : (k*a) ⌈/⌉ (k*b) ≤ c ↔ a ⌈/⌉ b ≤ c := by
    rw [ceilDiv_le_iff_le_mul (Nat.mul_pos hk hb), ceilDiv_le_iff_le_mul hb, Nat.mul_assoc,
      Nat.mul_le_mul_left_iff hk]
  exact le_antisymm ((same _).mpr le_rfl) ((same _).mp le_rfl)

/-- The whole quarter-bit price is exactly the expression in the
archived `weighted` routine, with `q = v - 1`. -/
theorem weightedUpper_quarter (Q : ℕ) {q Y : ℕ} (qp : 0 < q) (qy : q < Y) :
    let m := (((Elementary.up Q q : ℤ) - ((Q / (2*q^2) : ℕ) : ℤ) +
      Elementary.up Q (3*q^3) + Elementary.up (650*Q) ((69*q/400)^5))).toNat
    weightedUpper Q (4*q) (4*(q+1)) (4*Y) =
      min (Elementary.up (Elementary.up (Q*(Y-q)) Y * m) Q) (m-Q/Y) := by
  dsimp only
  have delta : 4*(q+1)-4*q = 4 := by omega
  have cut : 4*Y-4*q = 4*(Y-q) := by omega
  have logarithm : 69*(4*q)/1600 = 69*q/400 := by omega
  have hSquare : Q*4^2 / (2*(4*q)^2) = Q / (2*q^2) := by
    rw [show Q*4^2 = 16*Q by ring, show 2*(4*q)^2 = 16*(2*q^2) by ring,
      Nat.mul_div_mul_left _ _ (by decide : 0 < 16)]
  have hCube : Elementary.up (Q*4^3) (3*(4*q)^3) = Elementary.up Q (3*q^3) := by
    rw [show Q*4^3 = 64*Q by ring, show 3*(4*q)^3 = 64*(3*q^3) by ring,
      up_scale_left _ _ _ (by positivity) (by decide : 0 < 64)]
  simp only [weightedUpper, massUpper, delta, cut, logarithm]
  rw [hSquare, hCube, Nat.mul_comm Q 4,
    up_scale_left Q q 4 qp (by decide),
    show Q*(4*(Y-q)) = 4*(Q*(Y-q)) by ring,
    up_scale_left _ _ 4 (by omega : 0 < Y) (by decide),
    Nat.mul_div_mul_left _ _ (by decide : 0 < 4)]

/-- The coarse physical pair mesh uses this integer lower reciprocal mass. -/
theorem massLower_quarter (Q : ℕ) {q : ℕ} (qp : 0 < q) :
    massLower Q (4*q) (4*(q+1)) =
      max 0 (((Q/q : ℕ) : ℤ) - Elementary.up Q (2*q^2) -
        Elementary.up (650*Q) ((69*q/400)^5)) := by
  have delta : 4*(q+1)-4*q = 4 := by omega
  have logarithm : 69*(4*q)/1600 = 69*q/400 := by omega
  have square : Elementary.up (Q*4^2) (2*(4*q)^2) = Elementary.up Q (2*q^2) := by
    rw [show Q*4^2 = 16*Q by ring, show 2*(4*q)^2 = 16*(2*q^2) by ring,
      up_scale_left _ _ _ (by positivity) (by decide : 0 < 16)]
  simp only [massLower, delta, logarithm, square]
  rw [Nat.mul_comm Q 4, Nat.mul_div_mul_left _ _ (by decide : 0 < 4)]

theorem rounded_weighted (theta : Theta4) {Q a b Y : ℕ} (hQ : 0 < Q)
    (hab : a < b) (span : b ≤ a+16) (minLog : 26 ≤ 69*a/1600) (hy : b ≤ Y) :
    (Q:ℝ)*(∑ p∈block a b,(1-Real.log p/Real.log (boundary Y))/p) ≤ weightedUpper Q a b Y := by
  let S := ∑ p∈block a b,(1-Real.log p/Real.log (boundary Y))/p
  let x := ((b:ℝ)-a)/a
  let U := x-x^2/2+x^3/3+650/((69*a/1600:ℕ):ℝ)^5
  let m := (massUpper Q a b).toNat
  have ha : 0 < a := by omega
  have y : 0 < Y := by omega
  have yp : 0 < (Y:ℝ) := by exact_mod_cast y
  have qp : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have c : 0 ≤ 1-(a:ℝ)/Y := sub_nonneg.mpr ((div_le_one yp).mpr (by exact_mod_cast hab.le.trans hy))
  have r := weighted_block theta hab span minLog hy
  change S ≤ min ((1-(a:ℝ)/Y)*U) (U-((b:ℝ)-a)/Y) at r
  have envelope : (Q:ℝ)*U ≤ m := by
    apply (round_upper Q ha hab.le (by omega)).trans
    exact_mod_cast Int.self_le_toNat (massUpper Q a b)
  have rate := (round_div (Q*(Y-a)) Y y).2
  push_cast [Nat.cast_sub (hab.le.trans hy)] at rate
  have floor := (round_div (Q*(b-a)) Y y).1
  push_cast [Nat.cast_sub hab.le] at floor
  have first : (Q:ℝ)*S ≤ Elementary.up (Elementary.up (Q*(Y-a)) Y*m) Q := calc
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
      linarith only [mul_le_mul_of_nonneg_right rd (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]
    _ ≤ _ := by simpa using (round_div (Elementary.up (Q*(Y-a)) Y*m) Q hQ).2
  have second : (Q:ℝ)*S ≤ ((m-Q*(b-a)/Y:ℕ):ℝ) := by
    have r' := mul_le_mul_of_nonneg_left (r.trans (min_le_right ..)) qp.le
    have sub : (m:ℝ)-(Q*(b-a)/Y:ℕ) ≤ ((m-Q*(b-a)/Y:ℕ):ℝ) := by
      by_cases ord : Q*(b-a)/Y ≤ m
      · rw [Nat.cast_sub ord]
      · have ord' := (not_le.mp ord).le
        rw [Nat.sub_eq_zero_of_le ord',Nat.cast_zero]
        exact sub_nonpos.mpr (by exact_mod_cast ord')
    simp only [div_eq_mul_inv] at r' floor
    linarith only [r',envelope,floor,sub]
  unfold weightedUpper
  rw [Nat.cast_min]
  exact le_min first second

/-- Price a marked prime block with the weight cutoff in quarter-bit units. -/
theorem rounded_mark_block_score (theta : Theta4) {Q a b Y : ℕ} (hQ : 0 < Q)
    (hab : a < b) (span : b ≤ a+16) (minLog : 26 ≤ 69*a/1600) (hy : b ≤ 4*Y) :
    (Q : ℝ) * (∑ p ∈ block a b, (1 - SievePointwise.score p / Y) / p) ≤ weightedUpper Q a b (4*Y) := by
  have yPos : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have twoLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have matchScore (p : ℕ) :
      SievePointwise.score p / Y = Real.log p / Real.log (boundary (4 * Y)) := by
    rw [SievePointwise.score, Real.logb, boundary_log]
    push_cast
    field_simp
    ring
  simp_rw [matchScore]
  exact rounded_weighted theta hQ hab span minLog hy

/-- The upper integer price for one sixteenth-bit physical marker cell. -/
theorem rounded_mark_score (theta : Theta4) {Q a Y : ℕ} (hQ : 0 < Q)
    (minLog : 26 ≤ 69 * a / 1600) (hy : a + 1 ≤ 4 * Y) :
    (Q : ℝ) * (∑ p ∈ block a (a + 1), (1 - SievePointwise.score p / Y) / p) ≤ weightedUpper Q a (a + 1) (4 * Y) :=
  rounded_mark_block_score theta hQ (by omega) (by omega) minLog hy

end

end OppermannP2.FinePrimeMass

namespace OppermannP2

open Finset Real LegendreP2.DyadicPrimeMass

/-- The exact prime-axis density in the dyadic rectangles, derived from
the required fourth-power Chebyshev estimate. -/
theorem dyadic_prime_density (theta : Theta4) {i : ℕ} (hi : 40 ≤ i) :
    (((Ico ((2 : ℕ) ^ i) (2 * 2 ^ i)).filter Nat.Prime).card : ℝ) ≤ (1.001 / (0.69 * (i : ℝ))) * (2 : ℝ) ^ i := by
  let P := (2 : ℕ) ^ i
  let S := (Ico P (2 * P)).filter Nat.Prime
  have hp : 2 ≤ P := by
    dsimp [P]
    exact pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ i by omega)
  have hpReal : 2 ≤ (P : ℝ) := by exact_mod_cast hp
  have hpPos : 0 < (P : ℝ) := by linarith
  have notFirst : ¬ P.Prime := fun h => by
    have := Nat.Prime.eq_one_of_pow h
    omega
  have notLast : ¬ (2 * P).Prime := by
    rw [show 2 * P = (2 : ℕ) ^ (i + 1) by dsimp [P]; rw [pow_succ, mul_comm]]
    exact fun h => by have := Nat.Prime.eq_one_of_pow h; omega
  have θsum : Chebyshev.theta ((2 * P : ℕ) : ℝ) - Chebyshev.theta (P : ℝ) =
      ∑ p ∈ S, log p := by
    unfold Chebyshev.theta
    simp only [Nat.floor_natCast]
    have sub : (Ioc 0 P).filter Nat.Prime ⊆ (Ioc 0 (2 * P)).filter Nat.Prime := by
      intro p h
      simp only [Finset.mem_filter, Finset.mem_Ioc] at h ⊢
      exact ⟨⟨h.1.1, by omega⟩,h.2⟩
    rw [← Finset.sum_sdiff_eq_sub sub]
    congr 1
    ext p
    by_cases prime : p.Prime
    · have neqL : p ≠ P := fun h => notFirst (h ▸ prime)
      have neqR : p ≠ 2 * P := fun h => notLast (h ▸ prime)
      simp [S, prime]
      omega
    · simp [S, prime]
  have hLogP : log (P : ℝ) = i * log 2 := by
    dsimp [P]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have logMin : 27 ≤ log (P : ℝ) := by
    rw [hLogP]
    have iReal : 40 ≤ (i : ℝ) := by exact_mod_cast hi
    calc
      _ ≤ 40 * (0.69 : ℝ) := by norm_num
      _ ≤ i * (0.69 : ℝ) := mul_le_mul_of_nonneg_right iReal (by norm_num)
      _ ≤ i * log 2 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9])
        (Nat.cast_nonneg i)
  have hpDoubled : (2 : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * P by omega)
  have bigger : log (P : ℝ) ≤ log ((2 * P : ℕ) : ℝ) := by
    exact log_le_log hpPos (by exact_mod_cast (show P ≤ 2 * P by omega))
  have capped (x : ℝ) (hx : 2 ≤ x) (hl : 27 ≤ log x) :
      |Chebyshev.theta x - x| ≤ 151.3 * x / (27 : ℝ) ^ 4 :=
    (theta x hx).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by norm_num) hl 4))
  have errLower := (abs_le.mp (capped _ hpReal logMin)).1
  have errUpper := (abs_le.mp (capped _ hpDoubled (logMin.trans bigger))).2
  push_cast at errUpper
  have thetaUpper : Chebyshev.theta ((2 * P : ℕ) : ℝ) - Chebyshev.theta (P : ℝ) ≤ (1.001 : ℝ) * P := by
    push_cast
    linarith only [errLower, errUpper, hpPos]
  have pay : ((S.card : ℝ) * log (P : ℝ)) ≤ ∑ p ∈ S, log p := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p h
    exact log_le_log hpPos (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).1)
  have iPos : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have logMinor : (0.69 : ℝ) * i ≤ log (P : ℝ) := by
    rw [hLogP, mul_comm (0.69 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) iPos.le
  have count :
      (S.card : ℝ) * (0.69 * (i : ℝ)) ≤ (1.001 : ℝ) * P :=
    (mul_le_mul_of_nonneg_left logMinor (Nat.cast_nonneg S.card)).trans
      (pay.trans (θsum ▸ thetaUpper))
  have goal := (le_div_iff₀ (by positivity : 0 < (0.69 : ℝ) * i)).mpr count
  simpa only [div_mul_eq_mul_div, P, S, Nat.cast_pow, Nat.cast_ofNat] using goal

end OppermannP2
