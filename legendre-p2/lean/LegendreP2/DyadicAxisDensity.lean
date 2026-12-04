module

public import LegendreP2.DyadicSmoothTable

@[expose] public section

namespace LegendreP2.DyadicAxisDensity
open Finset Real DyadicSmooth
noncomputable section

/-- The seven columns and the three rows in verify_weighted_support.cpp.
The stored density entries are in units of one ten-thousandth. -/
def exponent : Fin 7 → ℕ := ![78,90,96,103,105,120,135]
def row35 : Fin 7 → ℕ := ![250,450,560,720,760,1160,1660]
def row50 : Fin 7 → ℕ := ![100,220,330,480,530,970,1550]
def row100 : Fin 7 → ℕ := ![62,184,284,436,483,920,1480]

def squarefreePPM (r : ℕ) := if 15≤r then 623000 else 1000000
def axisPPM (r : ℕ) (j : Fin 7) :=
  if 10000≤69*r then 100*row100 j else if 5000≤69*r then 100*row50 j
  else if 3500≤69*r then 100*row35 j else squarefreePPM r

private theorem rows (j : Fin 7) :
    (35,exponent j,row35 j)∈Mesh.squarefreeBounds ∧
    (50,exponent j,row50 j)∈Mesh.squarefreeBounds ∧
    (100,exponent j,row100 j)∈Mesh.squarefreeBounds := by
  fin_cases j <;> decide +kernel

theorem squarefree_ppm (r : ℕ) :
    (((Ico (2^r:ℕ) (2*2^r)).filter Squarefree).card:ℝ) ≤
      squarefreePPM r/1000000*(2:ℝ)^r := by
  unfold squarefreePPM
  split_ifs with large
  · have h := DyadicSquarefree.squarefree_density (M:=2^r)
      ((by decide : (32768:ℕ)≤2^15).trans (Nat.pow_le_pow_right (by decide) large))
    push_cast at h ⊢
    linarith only [h]
  · have h := card_filter_le (Ico (2^r:ℕ) (2*2^r)) Squarefree
    rw [Nat.card_Ico] at h
    have eqn : 2*2^r-2^r=(2^r:ℕ) := by omega
    rw [eqn] at h
    norm_num
    exact_mod_cast h

/-- The precise integer density supplied to each short-axis cost. The same
bound holds for any subset of the specified smooth squarefree support. -/
theorem axis_ppm (theta : DyadicPrimeMass.Theta4) {r : ℕ} (j : Fin 7) {z : ℝ}
    (hz : 0≤z) (smooth : z≤((2:ℝ)^r)^((exponent j:ℝ)/300)) :
    ((candidates ((2:ℝ)^r) (Nat.primesLE ⌊z⌋₊)).card:ℝ)
      ≤ axisPPM r j/1000000*(2:ℝ)^r := by
  have pos : 0<(2:ℝ)^r := by positivity
  have height {Y : ℕ} (hr : 100*Y≤69*r) : (Y:ℝ)≤log ((2:ℝ)^r) := by
    have h : 100*(Y:ℝ)≤69*r := by exact_mod_cast hr
    rw [log_pow]
    nlinarith only [h,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg r)]
  have applyRow (Y b : ℕ) (he : (Y,exponent j,b)∈Mesh.squarefreeBounds)
      (hr : 100*Y≤69*r) :
      ((candidates ((2:ℝ)^r) (Nat.primesLE ⌊z⌋₊)).card:ℝ) ≤
        ((100*b:ℕ):ℝ)/1000000*(2:ℝ)^r := by
    have h := (div_le_iff₀ pos).mp (Mesh.squarefree_density theta he pos hz (height hr) smooth)
    push_cast
    linarith only [h]
  unfold axisPPM
  split_ifs with h100 h50 h35
  · exact applyRow _ _ (rows j).2.2 h100
  · exact applyRow _ _ (rows j).2.1 h50
  · exact applyRow _ _ (rows j).1 h35
  · let S := ((Ico (2^r:ℕ) (2*2^r)).filter Squarefree)
    have sub : candidates ((2:ℝ)^r) (Nat.primesLE ⌊z⌋₊) ⊆ S := by
      unfold candidates
      rw [←Nat.cast_ofNat (n:=2),←Nat.cast_pow,←Nat.cast_mul,Nat.ceil_natCast,Nat.ceil_natCast]
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
    exact (by exact_mod_cast card_le_card sub : ((candidates _ _).card:ℝ)≤S.card).trans (squarefree_ppm r)

/-- The density factor in the squared norm of coefficients with absolute
value at most one. Dividing out a known factor is an injective map on the
permitted moduli. -/
theorem divided_square_sum (theta : DyadicPrimeMass.Theta4) {s r : ℕ} (hs : 0<s)
    (j : Fin 7) {z : ℝ} (hz : 0≤z) (smooth : z≤((2:ℝ)^r)^((exponent j:ℝ)/300))
    (D : Finset ℕ) (c : ℕ→ℝ) (unit : ∀d∈D,|c d|≤1)
    (dvd : ∀d∈D,s∣d) (region : ∀d∈D,2^r≤d/s ∧ d/s<2*2^r)
    (sq : ∀d∈D,Squarefree d) (cut : ∀d∈D,∀p∈(d/s).primeFactors,(p:ℝ)≤z) :
    ∑ d∈D,c d^2 ≤ axisPPM r j/1000000*(2:ℝ)^r := by
  let P := Nat.primesLE ⌊z⌋₊
  have inj : D.card≤(candidates ((2:ℝ)^r) P).card := by
    apply card_le_card_of_injOn (fun d:ℕ => d/s)
    · intro d hd
      have div := dvd d hd
      have divides : d/s∣d := ⟨s,(Nat.div_mul_cancel div).symm⟩
      unfold candidates
      rw [←Nat.cast_ofNat (n:=2),←Nat.cast_pow,←Nat.cast_mul,Nat.ceil_natCast,Nat.ceil_natCast]
      refine mem_filter.mpr ⟨mem_Ico.mpr (region d hd),(sq d hd).squarefree_of_dvd divides,?_⟩
      exact fun p hp => Nat.mem_primesLE.mpr ⟨Nat.le_floor (cut d hd p hp),Nat.prime_of_mem_primeFactors hp⟩
    · intro d hd e he same
      exact (Nat.div_mul_cancel (dvd d hd)).symm.trans ((congrArg (·*s) same).trans (Nat.div_mul_cancel (dvd e he)))
  calc _ ≤ ∑ _d∈D,(1:ℝ) := by
         apply sum_le_sum
         intro d hd
         simpa using (sq_le_sq₀ (abs_nonneg (c d)) (by norm_num : (0:ℝ)≤1)).mpr (unit d hd)
       _ = (D.card:ℝ) := by simp
       _ ≤ ((candidates ((2:ℝ)^r) P).card:ℝ) := by exact_mod_cast inj
       _ ≤ _ := axis_ppm theta j hz smooth

end
end LegendreP2.DyadicAxisDensity
