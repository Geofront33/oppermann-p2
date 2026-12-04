module

public import LegendreP2.CompletePrimeMass
public import LegendreP2.NestedConstant
public import LegendreP2.NestedQuadrature
public import LegendreP2.NestedSquareLoss
public import LegendreP2.Richert

@[expose] public section

namespace LegendreP2.NestedConclusion
open Finset NestedModel NestedQuadrature
noncomputable section

def L (n : ℕ) := Real.log ((n^2+2*n:ℕ):ℝ)
def z (n : ℕ) := Real.exp ((u:ℝ)*L n)
def y (n : ℕ) := Real.exp ((v:ℝ)*L n)
def sieving (n : ℕ) := (⌈z n⌉₊).primesBelow
def marked (n : ℕ) : Finset ℕ := ((⌈y n⌉₊).primesBelow).filter (fun p => z n ≤ (p:ℝ))
def weight (n m : ℕ) : ℝ := 3-(b:ℝ)-Richert.charges (y n) m
def actual (n : ℕ) := (∑ m ∈ Richert.rough n (z n), weight n m)/(2*n*BlockSieve.V (sieving n))

def model (n : ℕ) : ℝ :=
  let s := (0.55:ℝ)/0.124
  let q := ∑ p ∈ marked n,(p:ℝ)⁻¹*qWeight (Real.log p/L n)
  let w := ∑ p ∈ marked n,(p:ℝ)⁻¹*wWeight (Real.log p/L n)
  2*Real.exp Real.eulerMascheroniConstant*((3-2.104)*Real.log (s-1)/s-1.000001*q)
    -0.00012*((3-2.104)*110*(3/s)*Real.exp (2-s)+1.000001*109*w)
    -(3-2.104)*1.21*0.002784-0.91*0.001405

/-- The explicit model on the full, actual marked-prime interval. -/
theorem model_positive {C : ℝ} (hd : Cutpoints.Dusart56 C) {n : ℕ} (hl : 8900 ≤ L n) :
    0.00210 < model n := by
  have h := full_prime_sums hd hl (marked n) (by
    intro p h
    obtain ⟨hm,hz⟩ := mem_filter.mp h
    obtain ⟨hlt,hpr⟩ := Nat.mem_primesBelow.mp hm
    exact ⟨hpr,hz,(Nat.lt_ceil.mp hlt).le⟩)
  exact net_margin gamma_lower h.1.le h.2.le

/-- The actual unweighted Richert sum only needs to exceed the normalized
    contribution of the nonsquarefree integers. -/
theorem inSquare_of_actual_from_2500 {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2≤n) (hl : 2500≤L n) (margin : 0.000001 ≤ actual n) : InSquare n := by
  classical
  let S := Richert.rough n (z n)
  let bad := S.filter (fun m => ¬ Squarefree m)
  have lp : 0 < L n := by linarith
  have vp : 0 < (v:ℝ) := by norm_num [v,b]
  have ylim : Real.log (y n) = (v:ℝ)*L n := Real.log_exp _
  have lower : 0 < Real.log (y n) := ylim ▸ mul_pos vp lp
  have inside (m : ℕ) (hm : m∈S) : n^2<m ∧ m<(n+1)^2 := mem_Ioo.mp (mem_filter.mp hm).1
  have small (p : ℕ) (hm : p∈sieving n) : p.Prime ∧ (p:ℝ)≤Real.exp (0.124*L n) := by
    obtain ⟨hlt,hpr⟩ := Nat.mem_primesBelow.mp hm
    have lt : (p:ℝ)<z n := Nat.lt_ceil.mp hlt
    exact ⟨hpr,lt.le.trans_eq (by unfold z; norm_num [u])⟩
  have Vpos := BlockSieve.V_pos (B:=sieving n) (fun p h => (Nat.mem_primesBelow.mp h).2)
  have denom : 0 < 2*(n:ℝ)*BlockSieve.V (sieving n) := by positivity
  have sq := FullScore.squarefree_exceptions hd hn hl (sieving n) bad small
    (fun m hm => inside m (mem_filter.mp hm).1) (by
      intro m hm p hp hdvd
      have hS := (mem_filter.mp hm).1
      have nz : m ≠ 0 := by have := (inside m hS).1; omega
      have h := (mem_filter.mp hS).2 p (hp.mem_primeFactors hdvd nz)
      change _ ≤ (p:ℝ)
      change z n ≤ (p:ℝ) at h
      rwa [show (0.124:ℝ)=(u:ℝ) by norm_num [u]]) (fun _ hm => (mem_filter.mp hm).2)
  have card : (bad.card:ℝ) < ∑ m ∈ S,weight n m := (div_lt_div_iff_of_pos_right denom).mp (sq.trans_le margin)
  apply inSquare_of_mass S (weight n) (fun m => if ¬ Squarefree m then 1 else 0) inside _ _ (by omega)
  · intro m hm many
    by_cases hs : Squarefree m
    · rw [if_neg (not_not.mpr hs),weight]
      have mpos : (0:ℝ)<m := by exact_mod_cast (Nat.zero_le _).trans_lt (inside m hm).1
      have mtop : (m:ℝ)≤((n^2+2*n:ℕ):ℝ) := by exact_mod_cast (show m≤n^2+2*n by have := (inside m hm).2; nlinarith)
      have lt := div_le_div_of_nonneg_right (Real.log_le_log mpos mtop) lower.le
      have id : L n/Real.log (y n)=(b:ℝ) := by rw [ylim]; dsimp [v,b]; push_cast; field_simp [lp.ne']
      change _ ≤ L n/Real.log (y n) at lt
      rw [id] at lt
      have hlen : (3:ℝ)≤m.primeFactorsList.length := by exact_mod_cast many
      linarith only [Richert.squarefree_charge hs (y n),lt,hlen]
    · rw [if_pos hs,weight]
      have nn : 0 ≤ Richert.charges (y n) m := Finset.sum_nonneg (fun _ _ => le_max_left ..)
      norm_num [b]; linarith
  · simpa only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] using card

theorem inSquare_of_actual {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n) (margin : 0.000001 ≤ actual n) : InSquare n :=
  inSquare_of_actual_from_2500 hd hn ((by norm_num : (2500:ℝ) ≤ 8900).trans hl) margin

/-- The remaining analytical comparison is displayed for the actual interval
    and actual model, with the manuscript's error budget. -/
theorem inSquare_of_model_comparison {C : ℝ} (hd : Cutpoints.Dusart56 C)
    {n : ℕ} (hn : 2≤n) (hl : 8900≤L n)
    (comparison : model n - 0.00115 ≤ actual n) : InSquare n := by
  apply inSquare_of_actual hd hn hl
  linarith only [model_positive hd hl,comparison]

end
end LegendreP2.NestedConclusion
