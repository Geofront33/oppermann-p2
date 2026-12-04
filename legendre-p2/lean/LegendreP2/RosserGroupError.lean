module

public import LegendreP2.RosserGroupGate

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset BlockSieve
noncomputable section

private theorem past (B : Finset ℕ) (i : ℕ) (h : B.card < i) : coeff B i=0 := by
  simp [coeff,powersetCard_eq_empty.mpr h]

/-- Sum exactly through the last reachable cardinality, including when
this exceeds the number of primes in the group. -/
theorem through (v : ℕ) (hv : 0<v) (c : ℝ) (B : Finset ℕ) (f : Table) (b : Bool) (j : ℕ) :
    expansion v c B f b j =
      ∑i∈range (depth v b j+1),coeff B i*(c^i*f (phase b i) (j-i*v)) := by
  let k:=depth v b j
  let g (i : ℕ):=coeff B i*(c^i*f (phase b i) (j-i*v))
  have cell (i : ℕ) : coeff B i*path v c f i b j=if i≤k then g i else 0 := by
    rw [layer_formula _ hv];by_cases h:i≤k <;>simp [k,g] at h ⊢ <;>simp [h]
  rw [expansion];simp_rw [cell];rw [←sum_filter]
  have sub : (range (B.card+1)).filter (fun i=>i≤k)⊆range (k+1) :=
    fun i hi=>mem_range.mpr (by have h:=(mem_filter.mp hi).2;omega)
  apply sum_subset_zero_on_sdiff sub
  · intro i hi
    obtain ⟨live,no⟩:=mem_sdiff.mp hi
    have a:=mem_range.mp live
    have big:B.card < i:=by by_contra! h;exact no (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩)
    simp [g,past B i big]
  · intro i hi;rfl

def dir (b : Bool) : ℝ := if b then 1 else -1
def error (s : ℝ) (f : Table) (b : Bool) (j : ℕ) := dir b*(f b j-s)/s
def alt (B : Finset ℕ) (k : ℕ) : ℝ := ∑i∈range (k+1),(-1:ℝ)^i*coeff B i
def remainder (B : Finset ℕ) (k : ℕ) : ℝ := (-1:ℝ)^k*(alt B k-V B)

private theorem signedPhase (b : Bool) (i : ℕ) : dir b*(-1:ℝ)^i=dir (phase b i) := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one i with h|h <;>cases b <;>simp [phase,dir,h]

private theorem depthSign (v : ℕ) (b : Bool) (j : ℕ) : (-1:ℝ)^(depth v b j)=dir b := by
  rw [neg_one_pow_eq_pow_mod_two]
  cases b <;> simp [depth,dir]

/-- Exact normalized relative-error update. The failed path contributes
once as the signed remainder, not again among the admitted old errors. -/
theorem error_expansion (v : ℕ) (hv : 0<v) (B : Finset ℕ) (pr : ∀p∈B,p.Prime)
    (s : ℝ) (hs : s≠0) (f : Table) (b : Bool) (j : ℕ) :
    error (V B*s) (expansion v (-1) B f) b j =
      (remainder B (depth v b j)+expansion v 1 B (error s f) b j)/V B := by
  let k:=depth v b j
  have pb:V B≠0:=(V_pos pr).ne'
  have diff : dir b*(expansion v (-1) B f b j-s*alt B k) =
       s*expansion v 1 B (error s f) b j := by
    rw [through v hv,through v hv,alt]
    dsimp only [k]
    simp only [one_pow,one_mul,Finset.mul_sum,←sum_sub_distrib,Finset.mul_sum]
    apply sum_congr rfl;intro i hi
    rw [error]
    field_simp
    linear_combination (coeff B i*(f (phase b i) (j-i*v)-s))*signedPhase b i
  rw [error,remainder,depthSign]
  field_simp
  linarith only [diff]

theorem remainder_nonneg (B : Finset ℕ) (pr : ∀p∈B,p.Prime) (k : ℕ) :
    0≤remainder B k := (model_truncation pr k).1

/-- The sharper stopped-layer price used by exact_block for the explicit
prime bins. Three alternating terms suffice even when the block is tiny. -/
theorem remainder_bounds (B : Finset ℕ) (pr : ∀p∈B,p.Prime) (k : ℕ) :
    remainder B k≤min (coeff B (k+1)) (coeff B (k+1)-coeff B (k+2)+coeff B (k+3)) := by
  refine le_min (model_truncation pr k).2 ?_
  have bridge : remainder B k=coeff B (k+1)-coeff B (k+2)+remainder B (k+2) := by
    simp only [remainder,alt,sum_range_succ,pow_succ]
    have s : (-1:ℝ)^k*(-1)^k=1 := by rw [←mul_pow];norm_num
    linear_combination (coeff B (k+1)-coeff B (k+2))*s
  have nxt : remainder B (k+2)≤coeff B (k+3) := (model_truncation pr (k+2)).2
  linarith only [bridge,nxt]

end
end LegendreP2.Rosser.Groups
