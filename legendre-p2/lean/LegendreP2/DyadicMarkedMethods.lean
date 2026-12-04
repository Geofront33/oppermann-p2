module

public import LegendreP2.DyadicCompleteRectangle
public import LegendreP2.DyadicPrimeRectangle
public import LegendreP2.DyadicMarkedBoxes

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset Real Rosser TentFourier
noncomputable section

/-- The chosen bound may differ in every prime-by-modulus cell. -/
inductive Method (i r : ℕ)
  | direct | completeModulus | completePrime
  | truncateModulus (length : Fin r) | truncatePrime (length : Fin i)

def Method.input {i r : ℕ} : Method i r→Prop
  | .truncatePrime _ => ExceptionalMean.BrunTitchmarsh
  | _=>True

def primeFraction (i : ℕ) := 1.001/((0.69:ℝ)*i)

def Method.bound {i r : ℕ} (h angular ρ : ℝ) : Method i r→ℝ
  | .direct => primeFraction i*ρ*min ((2:ℝ)^(i+r)/angular) (100/99*((2:ℝ)^(i+r)/angular)^2)
  | .completeModulus => √(ρ*primeFraction i)*completePrice r i h ρ
  | .completePrime => √(primeFraction i*ρ)*completePrice i r h (primeFraction i)
  | .truncateModulus v =>
    √(((1+(2:ℝ)^(v.val+1)/(2:ℝ)^r)*primeFraction i*ρ)*truncatedPrice r i (v.val+1:ℕ) h (4/15) (4/3))
  | .truncatePrime v =>
    √(((1+(2:ℝ)^(v.val+1)/(2:ℝ)^i)*ρ*primeFraction i)*
      truncatedPrice i r (v.val+1:ℕ) h (primeUpper (v.val+1)) (primeLower (v.val+1)))

theorem rectangle_swap (n : ℕ) (P D : Finset ℕ) (w c : ℕ→ℝ) :
    rectangle n P D w c=rectangle n D P c w := by
  unfold rectangle
  rw [sum_comm]
  apply sum_congr rfl;intro d _
  apply sum_congr rfl;intro p _
  rw [Nat.mul_comm p d,mul_comm (w p) (c d)]

private theorem rectangle_factor (n : ℕ) (P D : Finset ℕ) (w c : ℕ→ℝ) {W : ℝ}
    (w0 : 0≤W) (cap : ∀p∈P,|w p|≤W) :
    |rectangle n P D w c|=W*|rectangle n P D (fun p=>w p/W) c| := by
  rw [←abs_of_nonneg w0,←abs_mul]
  apply congrArg abs
  unfold rectangle
  simp only [mul_sum]
  apply sum_congr rfl;intro p hp;apply sum_congr rfl;intro d _
  by_cases z : W=0
  · subst W;have h: w p=0 := abs_nonpos_iff.mp (cap p hp);simp [h]
  · field_simp;rw [abs_of_nonneg w0]

theorem height_of_score {n : ℕ} (hn : 0<n) {a : ℕ} (lo : (a:ℝ)≤DoubleMark.score (n^2+2*n)) :
    pow2 ((a/4:ℝ)/2)≤windowScale n := by
  let X:=n^2+2*n
  have pos : 0<(X:ℝ):=by dsimp [X];positivity
  change (a:ℝ)≤4*Real.logb 2 (X:ℝ) at lo
  have low := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) pos).mp
    (show (a:ℝ)/4≤Real.logb 2 (X:ℝ) by linarith only [lo])
  apply Real.le_sqrt_of_sq_le
  change (pow2 _)^2≤(X:ℝ)
  unfold pow2
  rw [←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ)),show (a:ℝ)/4/2*(2:ℕ)=a/4 by push_cast;ring]
  exact low

private theorem bit_edge (k : ℕ) : DyadicPrimeMass.boundary (4*k)=(2:ℝ)^k := by
  unfold DyadicPrimeMass.boundary;push_cast
  rw [show 4*(k:ℝ)/4=k by ring,Real.rpow_natCast]

/-- All five methods refer to the same true Rosser and marked-prime
supports. A zero weight is allowed. -/
theorem marked_method (theta : DyadicPrimeMass.Theta4) {n i r j lo hi : ℕ}
    (big : 200≤n) (cut : 26≤(0.69:ℝ)*i) (l : 4*i≤lo) (u : hi≤4*(i+1))
    (ss : List SieveStep) (w : ℕ→ℝ) {W ρ h : ℝ} (w0 : 0≤W)
    (cap : ∀p∈prefixPrimes hi \ prefixPrimes lo,|w p|≤W)
    (dm : ∑d∈modulusBox ss j r,|modulusSign d|≤ρ*(2:ℝ)^r)
    (height : pow2 (h/2)≤windowScale n) (method : Method i r) (input : method.input) :
    |rectangle n (prefixPrimes hi \ prefixPrimes lo) (modulusBox ss j r) w modulusSign|≤
      W*(windowScale n*method.bound h (windowScale n) ρ) := by
  let P:=prefixPrimes hi \ prefixPrimes lo
  let D:=modulusBox ss j r
  have hn : 0<n:=by omega
  have sp : 0<windowScale n:=by unfold windowScale;positivity
  have sigma : 0≤primeFraction i:=by unfold primeFraction;positivity
  have dc : (D.card:ℝ)≤ρ*(2:ℝ)^r := by simpa [D,abs_modulusSign] using dm
  have rho : 0≤ρ:=nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans dc) (by positivity : 0<(2:ℝ)^r)
  have active : 4<4*i := by by_contra! small;have one : (i:ℝ)≤1 := by exact_mod_cast (show i≤1 by omega)
                            linarith
  have sub := mark_subset_bit active l u
  have pc : (P.card:ℝ)≤primeFraction i*(2:ℝ)^i := by
    have ct : (P.card:ℝ)≤(DyadicPrimeMass.block (4*i) (4*(i+1))).card := by exact_mod_cast card_le_card sub
    exact ct.trans ((DyadicPrimeMass.full_box_density theta cut).trans_eq (by unfold primeFraction;ring))
  have ps : P⊆Ico (2^i) (2*2^i) := by
    intro p hp
    obtain ⟨_,a,b⟩:=(DyadicPrimeMass.mem_block active (by omega)).mp (sub hp)
    rw [bit_edge] at a;rw [bit_edge,pow_succ,mul_comm] at b
    exact mem_Ico.mpr ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  have ds : D⊆Ico (2^r) (2*2^r) := fun d hd=>mem_Ico.mpr (mem_filter.mp hd).2
  have pp (p : ℕ) (hp : p∈P) := (mem_prefix.mp (mem_sdiff.mp hp).1).1
  let v:=fun p : ℕ=>w p/W
  have vu (p : ℕ) (hp : p∈P) : |v p|≤1 := by
    dsimp [v];rw [abs_div,abs_of_nonneg w0]
    by_cases z : W=0
    · simp [z]
    · exact (div_le_one (w0.lt_of_ne (Ne.symm z))).mpr (cap p hp)
  have mu (d : ℕ) (_ : d∈D) := (abs_modulusSign d).le
  cases method with
  | direct =>
    have ns : (99:ℝ)/100*windowScale n≤n := by
      have sq:=sq_sqrt (Nat.cast_nonneg (α:=ℝ) (n^2+2*n))
      change windowScale n^2=_ at sq;push_cast at sq
      have nb : (200:ℝ)≤n:=by exact_mod_cast big
      have smax : windowScale n≤n+1 := by nlinarith only [sq,nb]
      linarith only [smax,nb]
    have d:=direct_mark_rectangle theta hn cut l u ss w w0 cap dm sp ns
    exact ((div_le_iff₀ sp).mp d).trans_eq (by unfold Method.bound primeFraction;ring)
  | completeModulus =>
    rw [rectangle_factor n P D w modulusSign w0 cap]
    exact mul_le_mul_of_nonneg_left (complete_rectangle big P D v modulusSign ps ds vu mu rho sigma pc dc height) w0
  | completePrime =>
    rw [rectangle_factor n P D w modulusSign w0 cap,rectangle_swap]
    exact mul_le_mul_of_nonneg_left (complete_rectangle big D P modulusSign v ds ps mu vu sigma rho dc pc height) w0
  | truncateModulus x =>
    rw [rectangle_factor n P D w modulusSign w0 cap]
    exact mul_le_mul_of_nonneg_left (truncated_ordinary big x.isLt P D v modulusSign ps ds vu mu rho sigma pc dc height) w0
  | truncatePrime x =>
    rw [rectangle_factor n P D w modulusSign w0 cap,rectangle_swap]
    exact mul_le_mul_of_nonneg_left (truncated_prime input big (Nat.succ_pos _) x.isLt D P modulusSign v ds ps pp mu vu sigma rho dc pc height) w0

end
end LegendreP2.DyadicBlockMachine
