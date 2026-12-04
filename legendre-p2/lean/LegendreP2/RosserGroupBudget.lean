module

public import LegendreP2.RosserGroupError
public import LegendreP2.RosserSupportMoment
public import LegendreP2.Elementary

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset BlockSieve
noncomputable section

theorem coeff_nonnegative (B : Finset ℕ) (i : ℕ) : 0≤coeff B i :=
  Finset.sum_nonneg (fun p _=>inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem decreasing_coeff (B : Finset ℕ) (mass:(∑p∈B,(p:ℝ)⁻¹)≤1) (i : ℕ) :
    ((i+1:ℕ):ℝ)*coeff B (i+1)≤coeff B i := by
  have one (p : ℕ) (_ : p∈B) : (p:ℝ)⁻¹ ≤ 1 := by
    by_cases z:p=0
    · simp [z]
    · rw [←one_div];apply (div_le_one (Nat.cast_pos.mpr (by omega : 0<p))).mpr
      exact_mod_cast (by omega : 1≤p)
  exact (Elementary.prime_coeff_bounds B i one).2.trans (by
    simpa using mul_le_mul_of_nonneg_right mass (coeff_nonnegative B i))

/-- No infinite series is evaluated. Each omitted term m e_i is at most
e_(i-1)-e_i for i>m, so all omitted cardinalities cost at most e_m/m. -/
theorem tail (B : Finset ℕ) (mass:(∑p∈B,(p:ℝ)⁻¹)≤1) {m : ℕ} (pos:0<m) (N : ℕ) :
    (∑i∈Ico (m+1) N,coeff B i)≤coeff B m/m := by
  have mp:0<(m:ℝ):=Nat.cast_pos.mpr pos
  by_cases h:m+1≤N
  · have term (i : ℕ) (mem:i∈Ico (m+1) N) : (m:ℝ)*coeff B i≤coeff B (i-1)-coeff B i := by
      obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by have e:=mem_Ico.mp mem;omega : i≠0)
      have l:m ≤ i:=by have e:=mem_Ico.mp mem;omega
      have adj:=decreasing_coeff B mass i
      push_cast at adj
      have hm:=mul_le_mul_of_nonneg_right (by exact_mod_cast l : (m:ℝ) ≤ i) (coeff_nonnegative B (i+1))
      change (m:ℝ)*coeff B (i+1)≤coeff B i-coeff B (i+1);linarith only [adj,hm]
    have sum:=sum_le_sum term
    rw [←mul_sum] at sum
    have diff : (∑i∈Ico (m+1) N,(coeff B (i-1)-coeff B i))=coeff B m-coeff B (N-1) := by
      have d:=sum_Ico_sub (fun i=>coeff B (i-1)) h
      have eg (i : ℕ) : i+1-1=i := Nat.add_sub_cancel ..
      simp only [eg] at d
      have sign : (∑i∈Ico (m+1) N,(coeff B (i-1)-coeff B i)) =
          -(∑i∈Ico (m+1) N,(coeff B i-coeff B (i-1))) := by rw [←sum_neg_distrib];simp
      rw [sign,d];simp
    rw [diff] at sum
    apply (le_div_iff₀ mp).mpr
    linarith only [sum,coeff_nonnegative B (N-1)]
  · rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty];positivity [coeff_nonnegative B m]

theorem tail_from (B : Finset ℕ) (mass:(∑p∈B,(p:ℝ)⁻¹)≤1) {m : ℕ} (pos:0<m) (N : ℕ) :
    (∑i∈Ico m N,coeff B i)≤coeff B m*((m:ℝ)+1)/m := by
  by_cases h:m<N
  · have split:=sum_Ico_consecutive (coeff B) (m:=m) (n:=m+1) (k:=N) (by omega) (by omega)
    simp at split
    rw [←split]
    have next:=tail B mass pos N
    have mp:0<(m:ℝ):=Nat.cast_pos.mpr pos
    apply (le_div_iff₀ mp).mpr
    have q:=(le_div_iff₀ mp).mp next
    linarith only [q]
  · rw [Ico_eq_empty_of_le (le_of_not_gt h),sum_empty];positivity [coeff_nonnegative B m]

/-- A positive support term at a legal level only uses a legal older level.
This includes the first, ungated selection of a lower sieve. -/
theorem source_live {v j i : ℕ} (hv:0<v) (b : Bool) (root:b=true ∨ v≤j)
    (active:i≤depth v b j) : phase b i=true ∨ v≤j-i*v := by
  by_cases z:i=0
  · simpa [z,phase] using root
  have gate':=(cpp_gate hv (by omega : 0 < i) b).mp active
  rcases gate' with ⟨rfl,rfl⟩|g
  · simp [phase]
  · rcases Nat.mod_two_eq_zero_or_one i with e|e <;>cases b <;>
      simp [phase,e,Nat.add_mul] at g ⊢ <;>omega

/-- The stopped independent-model residual is charged only at the first
failed layer. Every higher cardinality contributes zero. -/
def atom (B : Finset ℕ) (old : ℕ → ℝ) (penalty : Bool) (k i : ℕ) : ℝ :=
  if i≤k then coeff B i*old i else if penalty && decide (i=k+1) then remainder B k else 0

theorem atom_sum (B : Finset ℕ) (old : ℕ → ℝ) (penalty : Bool) (k : ℕ) :
    (∑i∈range (k+2),atom B old penalty k i) =
      (if penalty then remainder B k else 0)+∑i∈range (k+1),coeff B i*old i := by
  rw [sum_range_succ]
  have e (i : ℕ) (hi:i∈range (k+1)) : atom B old penalty k i=coeff B i*old i :=
    if_pos (by have a:=mem_range.mp hi;omega)
  rw [sum_congr rfl e];cases penalty <;>simp [atom,add_comm]

theorem atom_le {B : Finset ℕ} (pr : ∀p∈B,p.Prime) (old : ℕ → ℝ) {k i : ℕ} {M : ℝ}
    (small : i≤k → old i≤M) (penalty : Bool) (max' : (if penalty then 1 else 0:ℝ)≤M) :
    atom B old penalty k i≤M*coeff B i := by
  unfold atom
  by_cases live:i≤k
  · rw [if_pos live,mul_comm M];exact mul_le_mul_of_nonneg_left (small live) (coeff_nonnegative B _)
  · rw [if_neg live]
    cases penalty with
    | false=>simpa using mul_nonneg max' (coeff_nonnegative B i)
    | true=>
      have mm:1≤M:=max'
      by_cases last:i=k+1
      · subst i;simp only [decide_true,Bool.and_true,if_true]
        apply (remainder_bounds B pr k).trans (min_le_left ..) |>.trans
        simpa using mul_le_mul_of_nonneg_right mm (coeff_nonnegative B (k+1))
      · simp [last,mul_nonneg (le_trans zero_le_one mm) (coeff_nonnegative B i)]

theorem truncate (B : Finset ℕ) (old : ℕ → ℝ) (penalty : Bool) (k m : ℕ) (price : ℕ → ℝ)
    {M pad : ℝ} (leading : ∀i≤m,atom B old penalty k i≤price i)
    (positive : ∀i,0≤price i) (tailCap : ∀i,M*coeff B i≥atom B old penalty k i)
    (pM : 0≤M) (p0 : 0≤pad) (tailPrice:M*(∑i∈Ico (m+1) (k+2),coeff B i)≤pad) :
    (∑i∈range (k+2),atom B old penalty k i)≤(∑i∈range (m+1),price i)+pad := by
  by_cases h:m+1≤k+2
  · rw [←sum_range_add_sum_Ico _ h]
    apply add_le_add (sum_le_sum (fun i hi=>leading i (by have v:=mem_range.mp hi;omega))) _
    rw [mul_sum] at tailPrice
    exact (sum_le_sum (fun i _=>tailCap i)).trans tailPrice
  · have s:range (k+2)⊆range (m+1):=range_mono (by omega)
    apply (sum_le_sum (fun i hi=>leading i (by have v:=mem_range.mp hi;omega))).trans
    apply le_trans (sum_le_sum_of_subset_of_nonneg s (fun i _ _=>positive i))
    exact le_add_of_nonneg_right p0

end
end LegendreP2.Rosser.Groups
