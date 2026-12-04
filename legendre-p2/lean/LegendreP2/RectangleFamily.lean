module

public import LegendreP2.FloorFourier
public import LegendreP2.Tail

@[expose] public section

namespace LegendreP2.RectangleFamily
open Bilinear
noncomputable section

/-- One separated term of the dyadic decomposition, including its exterior
    coefficient. The two internal coefficient functions can have either sign. -/
structure Box where
  M : ℕ
  N : ℕ
  e : ℕ
  a : ℕ → ℂ
  b : ℕ → ℂ
  scale : ℂ

def term (u v : ℝ) (b : Box) : ℂ :=
  b.scale * ∑ m ∈ Finset.Ico b.M (2*b.M), ∑ l ∈ Finset.Ico b.N (2*b.N),
    b.a m * b.b l * (remainder u v (b.e*m*l) : ℂ)

structure Admissible (X : ℝ) (b : Box) : Prop where
  hM : 0 < b.M
  hN : 0 < b.N
  he : 1 ≤ b.e
  coeffM : ∀ m ∈ Finset.Ico b.M (2*b.M), ‖b.a m‖ ≤ 1
  coeffN : ∀ l ∈ Finset.Ico b.N (2*b.N), ‖b.b l‖ ≤ 1
  esize : (b.e:ℝ) ≤ X^(0.009:ℝ)
  balance : ((b.M:ℝ)*b.N)*(max b.M b.N:ℕ) ≤ (X^(14/29:ℝ))^2
  size : (b.M:ℝ)*b.N ≤ X^(0.55:ℝ)
  shorter : ((b.M:ℝ)*b.N)*b.M ≤ X^(4*(2*(0.55-14/29))/3+0.55:ℝ)

/-- For every indicated target n, a whole family of physical floor sums has
    the numerical error in the manuscript. The input budget counts supports,
    separated coefficients and low moduli. It assumes no floor-sum bound. -/
theorem normalized {ι : Type*} (I : Finset ι) (boxes : ι → Box) {n : ℕ} (hn : 2 ≤ n)
    (low : ℂ) (V : ℝ)
    (hlog : 8900 ≤ Real.log ((n^2+2*n:ℕ):ℝ))
    (hadm : ∀ i ∈ I, Admissible ((n^2+2*n:ℕ):ℝ) (boxes i))
    (hV : let L := Real.log ((n^2+2*n:ℕ):ℝ); 4/L < V)
    (hslots : let L := Real.log ((n^2+2*n:ℕ):ℝ)
      ∑ i ∈ I, ‖(boxes i).scale‖ ≤ Real.exp 65.2 * (72*(0.38*L)*(0.70*L)*(0.27*L)^5))
    (hlow : ‖low‖ ≤ Real.exp 65.2 * (12*((n^2+2*n:ℕ):ℝ)^(14/29:ℝ))) :
    ‖low + ∑ i ∈ I, term (n^2:ℕ) (n^2+2*n:ℕ) (boxes i)‖ / (2*n*V) < 0.00115 := by
  let X : ℝ := (n^2+2*n:ℕ)
  let L := Real.log X
  let A := 72*(0.38*L)*(0.70*L)*(0.27*L)^5
  let B := X^(14/29:ℝ)
  have hX : 1 ≤ X := by dsimp [X]; exact_mod_cast (by nlinarith : 1 ≤ n^2+2*n)
  have hx : 0 < X := by linarith
  have hl : 8900 ≤ L := hlog
  have lp : 0 < L := by linarith
  have vp : 0 < V := (div_pos (by norm_num) lp).trans hV
  have bl : 0 ≤ B := Real.rpow_nonneg hx.le _
  have pos : 0 ≤ 100*(1+L)*B := by positivity
  have u : X/2 ≤ (n^2:ℕ) ∧ ((n^2:ℕ):ℝ) ≤ 2*X := by
    dsimp [X]; push_cast; have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
    constructor <;> nlinarith
  have v : X/2 ≤ X ∧ X ≤ 2*X := by constructor <;> linarith
  have each (i : ι) (hp : i ∈ I) :
      ‖term (n^2:ℕ) X (boxes i)‖ ≤ ‖(boxes i).scale‖*(100*(1+L)*B) := by
    let b := boxes i
    obtain ⟨p,q,e,ac,bc,es,bal,cap,shorter⟩ := hadm i hp
    rw [term,norm_mul]
    exact mul_le_mul_of_nonneg_left
      (nested_floor_rectangle p q hX hl e es bal cap shorter u v b.a b.b ac bc) (norm_nonneg _)
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum each)
  rw [←Finset.sum_mul] at hsum
  have family := hsum.trans (mul_le_mul_of_nonneg_right hslots pos)
  have t := (norm_add_le low (∑ i ∈ I, term (n^2:ℕ) X (boxes i))).trans (add_le_add hlow family)
  let C := 12+72*100*(1+L)*(0.38*L)*(0.70*L)*(0.27*L)^5
  have total : ‖low + ∑ i ∈ I, term (n^2:ℕ) X (boxes i)‖ ≤ Real.exp 65.2*B*C := by
    apply t.trans_eq
    dsimp [C,L,B,X]; ring
  have hroot : Real.sqrt X ≤ 2*n := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    dsimp [X]; push_cast; have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hp : Real.sqrt X*(4/L) ≤ 2*n*V := mul_le_mul hroot hV.le (by positivity) (by positivity)
  have dpos : 0 < Real.sqrt X*(4/L) := by positivity
  have upper := (div_le_div_of_nonneg_left (norm_nonneg _) dpos hp).trans
    (div_le_div_of_nonneg_right total dpos.le)
  apply lt_of_le_of_lt upper
  have iden : B/Real.sqrt X = Real.exp (-L/58) := by
    dsimp only [B]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, ←Real.exp_sub]
    congr 1; dsimp [L]; ring
  calc
    _ = L/4*(Real.exp 65.2*(B/Real.sqrt X))*C := by field_simp [lp.ne', (Real.sqrt_pos.mpr hx).ne']
    _ = L/4*Real.exp (65.2-L/58)*C := by rw [iden, ←Real.exp_add]; ring_nf
    _ < _ := Tail.rectangle_error L hl

end
end LegendreP2.RectangleFamily
