module

public import LegendreP2.DyadicBlockMachine

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset BlockSieve

private theorem raw_nonneg (n d : ℕ) (P : Finset ℕ) : 0 ≤ BlockSieve.raw n d P := by
  unfold BlockSieve.raw
  apply sum_nonneg
  intro m _
  split_ifs
  · exact div_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  · exact le_rfl

/-- A finite unconditional upper ceiling for the unavailable high-score state.
For a missing upper value the actual weighted sum is still bounded, including
when the marked integer is outside the square interval. -/
theorem universal_upper {n d : ℕ} (P : Finset ℕ) (pr : ∀p∈P,p.Prime) (hn : 0<n) :
    T n d P / V P - 1 ≤ (n^2+2*n : ℕ) * 2 / V P := by
  let X := n^2+2*n
  have vpos := V_pos pr
  have npos : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  by_cases small : d≤X
  · have raw : BlockSieve.raw n d P ≤ (WindowMass.interval n).card := calc
      _ ≤ ∑ _m ∈ WindowMass.interval n, (1:ℝ) := by
        apply sum_le_sum; intro m hm
        split_ifs
        · apply (div_le_one npos).mpr
          exact max_le npos.le (sub_le_self _ (abs_nonneg _))
        · norm_num
      _ = _ := by simp
    have count : (WindowMass.interval n).card = 2*n := by
      rw [WindowMass.interval,Nat.card_Ioo,show (n+1)^2=n^2+2*n+1 by ring]; omega
    rw [count] at raw
    have rr : T n d P ≤ (X:ℝ)*2 := calc
      _ ≤ (d:ℝ)/n*((2*n:ℕ):ℝ) := mul_le_mul_of_nonneg_left raw (by positivity)
      _ = (d:ℝ)*2 := by push_cast; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (by norm_num)
    change _ ≤ (X:ℝ)*2/V P
    linarith [div_le_div_of_nonneg_right rr vpos.le]
  · have no (m : ℕ) (hm : m∈WindowMass.interval n) : ¬Survives P d m := by
      intro surv
      obtain ⟨l,u⟩ := mem_Ioo.mp hm
      have dvd := Nat.le_of_dvd (by omega : 0<m) surv.1
      dsimp [X] at small; nlinarith
    have empty : BlockSieve.raw n d P=0 := sum_eq_zero (fun m hm => if_neg (no m hm))
    rw [T,empty,mul_zero,zero_div,zero_sub]
    have : 0≤((n^2+2*n:ℕ):ℝ)*2/V P := by positivity
    linarith

/-- A product over all integers 2 through the largest possible prime
majorizes the inverse of the true sieve density. -/
theorem lower_density {P : Finset ℕ} (pr : ∀p∈P,p.Prime) {limit : ℕ} (l : 1≤limit)
    (hp : ∀ p∈P,p≤limit) : 1 ≤ (limit:ℝ)*V P := by
  classical
  induction P using Finset.induction_on_max generalizing limit with
  | empty => simpa [V] using (Nat.cast_le (α:=ℝ) |>.mpr l)
  | @insert p P top ih =>
    have prime := pr p (mem_insert_self ..)
    have pp := prime.two_le
    have fresh : p∉P := fun h => (top p h).false
    have old := ih (fun q hq=>pr q (mem_insert_of_mem hq)) (limit:=p-1) (by omega)
      (fun q hq => by have := top q hq; omega)
    have pout := hp p (mem_insert_self ..)
    rw [Nat.cast_sub (by omega : 1≤p),Nat.cast_one] at old
    have pos : 0<(p:ℝ) := Nat.cast_pos.mpr prime.pos
    have eqn : (p:ℝ)*V (insert p P) = ((p:ℝ)-1)*V P := by
      rw [V,prod_insert fresh]; change (p:ℝ)*((1-(p:ℝ)⁻¹)*V P)=_; field_simp <;> ring
    exact (old.trans_eq eqn.symm).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr pout) (V_pos pr).le)

/-- Select one legal truncation for each sign. The computed bound may also
use the trivial lower estimate zero or a proved upper ceiling. -/
def shift (b : Bool) (k : ℕ) := 2*k+(if b then 0 else 1)

def allowed (t : Bounds) (c : Coeff) (h v : ℕ) (U : ℚ) (b : Bool) (s : ℕ) (price : ℚ) : Prop :=
  (if b then U else 1) ≤ price ∨ ∃ k : ℕ, cost t c h s v (shift b k) ≤ price

theorem step_checked {n h v : ℕ} {P B : Finset ℕ} (hv : 15≤v) (hx : n^2+2*n≤2^(h+1))
    (dis : Disjoint P B) (pr : ∀p∈P,p.Prime) (br : ∀p∈B,p.Prime)
    (sc : ∀p∈B,2^(v-1)≤p^4 ∧ p^4≤2^v)
    {t next : Bounds} (old : TrueBounds n P t) (pos : ∀b i,0≤t b i) {c : Coeff} (good : c.Sound B)
    {U : ℚ} (cap : ∀ d>0, T n d (P∪B)/V (P∪B)-1 ≤ (U:ℝ))
    (row : ∀b s,allowed t c h v U b s (next b s)) : TrueBounds n (P∪B) next := by
  have vp := V_pos (B:=P∪B) (fun p hp=>(mem_union.mp hp).elim (pr p) (br p))
  intro d s hd hs
  have initial : 0≤T n d (P∪B)/V (P∪B) := div_nonneg (mul_nonneg (by positivity) (raw_nonneg ..)) vp.le
  constructor
  · rcases row false s with base|⟨j,checked⟩
    · have q : (1:ℝ) ≤ next false s := by exact_mod_cast base
      linarith
    · have one := cost_sound (shift false j) hd hs hv hx dis pr br sc old pos good
      have q := one.trans (Rat.cast_le.mpr checked)
      simp [shift,pow_add,pow_mul] at q
      linarith
  · rcases row true s with base|⟨j,checked⟩
    · exact (cap d hd).trans (Rat.cast_le.mpr base)
    · have one := cost_sound (shift true j) hd hs hv hx dis pr br sc old pos good
      simpa [shift,pow_mul] using one.trans (Rat.cast_le.mpr checked)

end LegendreP2.DyadicBlockMachine
