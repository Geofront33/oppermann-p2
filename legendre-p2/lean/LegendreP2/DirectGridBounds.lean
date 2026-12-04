module

public import LegendreP2.DirectGridData
public import LegendreP2.NestedLayers

@[expose] public section

namespace LegendreP2.DirectGrid
open Real MeasureTheory Set NestedLayers
noncomputable section

def point (i : ℕ) : ℝ := (i:ℝ)/64

theorem point_succ (i : ℕ) : point (i+1)=point i+1/64 := by unfold point; push_cast; ring
theorem point_cap (n : ℕ) : point (cap n)=(n:ℝ)+2 := by unfold point cap grid; push_cast; ring
theorem point_mono : Monotone point := fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem point_first (n : ℕ) : point (firstCell n)=start n := by
  unfold point firstCell start grid
  by_cases o : Odd n
  · simp [o,show n%2≠0 by have := Nat.odd_iff.mp o; omega]
  · norm_num [o,show n%2=0 by have := Nat.odd_iff.not.mp o; omega]

private theorem child_geometry {n i : ℕ} (lo : firstCell (n+1) ≤ i) (hi : i<cap (n+1)) :
    firstCell n ≤ child (n+1) i ∧ child (n+1) i ≤ cap n ∧
    point (child (n+1) i)=A (n+1) (point i)-1 := by
  unfold firstCell cap child grid at *
  unfold A
  by_cases b : (n+1)%2=0
  · have c : n%2≠0 := by omega
    have d : ¬Odd (n+1) := by intro o; have := Nat.odd_iff.mp o; omega
    simp only [b,c,d,if_true,if_false] at *
    refine ⟨by omega,by omega,?_⟩
    dsimp [point]; rw [Nat.cast_sub (by omega : 64 ≤ i)]; norm_num; ring
  · have c : n%2=0 := by omega
    have d : Odd (n+1) := Nat.odd_iff.mpr (by omega)
    simp only [b,c,d,if_true,if_false] at *
    refine ⟨by omega,by omega,?_⟩
    by_cases big : 192 ≤ i
    · have p : 3 ≤ point i := by dsimp [point]; exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast big)
      rw [max_eq_right big,max_eq_right p]
      dsimp [point]; rw [Nat.cast_sub (by omega : 64 ≤ i)]; norm_num; ring
    · have p : point i ≤ 3 := by dsimp [point]; exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show i ≤ 192 by omega))
      rw [max_eq_left (by omega : i ≤ 3*64),max_eq_left p]
      norm_num [point]

def AtGrid (n : ℕ) := ∀ i, firstCell n ≤ i → i<cap n → fn n (point i) ≤ (height n i:ℝ)/unit

private theorem suffix_integral {n : ℕ} (hn : 1 ≤ n) (ht : n ≤ 20) (bound : AtGrid n)
    (i : ℕ) (hlo : firstCell n ≤ i) (hi : i ≤ cap n) :
    (∫ x in (point i)..((n:ℝ)+2), fn n x) ≤ (suffix n i:ℝ)/(64*unit) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [point_cap,intervalIntegral.integral_same]
    positivity
  | of_succ j hj ih =>
    have hnext := ih (Nat.le_succ_of_le hlo)
    have inc := point_mono (Nat.le_succ j)
    have sta : start n ≤ point j := (point_first n) ▸ point_mono hlo
    have left : (∫ x in point j..point (j+1), fn n x) ≤ 
        ∫ _x in point j..point (j+1), (height n j:ℝ)/unit := by
      apply intervalIntegral.integral_mono_on inc (integrable n).intervalIntegrable intervalIntegrable_const
      intro x hx
      exact ((antitone n) (mem_Ici.mpr sta) (mem_Ici.mpr (sta.trans hx.1)) hx.1).trans (bound _ hlo hj)
    rw [intervalIntegral.integral_const,smul_eq_mul,show point (j+1)-point j=1/64 by rw [point_succ]; ring] at left
    have both := intervalIntegral.integral_add_adjacent_intervals
      (a:=point j) (b:=point (j+1)) (c:=(n:ℝ)+2) (integrable n).intervalIntegrable (integrable n).intervalIntegrable
    have val : (suffix n j:ℝ)=(height n j:ℝ)+suffix n (j+1) := by exact_mod_cast (numeric hn ht hj).1
    rw [←both,val]
    norm_num [unit] at left hnext ⊢
    linarith only [left,hnext]

theorem at_grid {n : ℕ} (hn : 1 ≤ n) (ht : n ≤ 20) : AtGrid n := by
  induction n,hn using Nat.le_induction with
  | base =>
    intro i lo hi
    have p : (1:ℝ) ≤ point i := by simpa [firstCell,grid,point] using point_mono lo
    have up := (numeric (n:=1) le_rfl ht hi).2.1 lo
    have iu : i ≤ 3*grid := by simpa [cap] using hi.le
    simp only [if_true] at up
    have r : ((3*grid-i:ℕ):ℝ)*unit ≤ (i:ℝ)*height 1 i := by exact_mod_cast up
    rw [Nat.cast_sub iu] at r
    have iuR : (i:ℝ) ≤ 192 := by exact_mod_cast iu
    have small : 0 ≤ 3-point i := by dsimp [point]; linarith only [iuR]
    rw [one_eq p,max_eq_right small]
    have ip : 0<point i := by linarith
    apply (div_le_iff₀ ip).mpr
    dsimp [point]
    norm_num [grid,unit] at r ⊢
    linarith only [r]
  | succ n hn ih =>
    intro i lo hi
    have ⟨low,high,ident⟩ := child_geometry lo hi
    have bnd := suffix_integral hn (by omega) (ih (by omega)) (child (n+1) i) low high
    have p : start (n+1) ≤ point i := (point_first (n+1)) ▸ point_mono lo
    have eqn := step_interval hn p
    rw [←ident] at eqn
    have source := (numeric (n:=n+1) (by omega) ht hi).2.1 lo
    simp only [if_neg (by omega : ¬n+1=1),Nat.add_sub_cancel] at source
    have r : (suffix n (child (n+1) i):ℝ) ≤ (i:ℝ)*height (n+1) i := by exact_mod_cast source
    have ip := (one_le_start _).trans p
    have positive : (0:ℝ) < i := by dsimp [point] at ip; linarith
    apply le_of_mul_le_mul_left (a:=(i:ℝ)) _ positive
    dsimp only [point] at eqn bnd ⊢
    norm_num [unit] at bnd ⊢
    linarith only [bnd,r,eqn]

end
end LegendreP2.DirectGrid
