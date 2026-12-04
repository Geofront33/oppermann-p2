module

public import LegendreP2.DyadicSpacing
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace LegendreP2.DyadicSpacing
open Finset
noncomputable section

def pairs (U : Finset ℕ) := (U×ˢU).filter (fun z=>z.1<z.2)

private theorem pairs_sum (U : Finset ℕ) (f : ℕ→ℕ→ℝ) :
    (∑z∈pairs U,f z.1 z.2)=∑u∈U,∑v∈U.filter (u<·),f u v := by
  rw [pairs,sum_filter,sum_product]
  apply sum_congr rfl;intro u hu;rw [sum_filter]

private theorem pairs_card (U : Finset ℕ) : ((pairs U).card:ℝ)≤(U.card:ℝ)^2/2 := by
  let f (u v : ℕ):ℝ:=if u<v then 1 else 0
  have ct : ((pairs U).card:ℝ)=∑u∈U,∑v∈U,f u v := by
    rw [show ((pairs U).card:ℝ)=∑z∈pairs U,(1:ℝ) by simp,pairs,sum_filter,sum_product]
  have symm : (∑u∈U,∑v∈U,f v u)=∑u∈U,∑v∈U,f u v := sum_comm
  have bound : (∑u∈U,∑v∈U,(f u v+f v u))≤∑u∈U,∑v∈U,(1:ℝ) := by
    apply sum_le_sum;intro u _;apply sum_le_sum;intro v _
    rcases lt_trichotomy u v with h|rfl|h
    · simp [f,h,not_lt.mpr h.le]
    · simp [f]
    · simp [f,h,not_lt.mpr h.le]
  simp_rw [sum_add_distrib] at bound
  rw [symm,←ct] at bound
  simp only [sum_const,nsmul_eq_mul,mul_one] at bound
  linarith only [bound]

/-- Each integer cutting the interval separates at most K²/4 unordered
pairs. Summing this count gives the total distance of the support. -/
theorem distance_sum (U : Finset ℕ) {P : ℕ} (inside : U⊆Ico P (2*P)) :
    (∑z∈pairs U,((z.2-z.1:ℕ):ℝ))≤P*(U.card:ℝ)^2/4 := by
  let cuts:=Ico P (2*P)
  let E:=pairs U
  let w (z : ℕ×ℕ) (j : ℕ):ℝ:=if z.1≤j ∧ j<z.2 then 1 else 0
  have cost (z : ℕ×ℕ) (mem : z∈E) : ((z.2-z.1:ℕ):ℝ)=∑j∈cuts,w z j := by
    obtain ⟨p,lt⟩:=mem_filter.mp mem
    obtain ⟨u,v⟩:=mem_product.mp p
    have us:=mem_Ico.mp (inside u);have vs:=mem_Ico.mp (inside v)
    have box : cuts.filter (fun j=>z.1≤j ∧ j<z.2)=Ico z.1 z.2 := by
      ext j;unfold cuts;simp only [mem_filter,mem_Ico];omega
    unfold w;rw [←sum_filter,box];simp
  have pay (j : ℕ) (_ : j∈cuts) : (∑z∈E,w z j)≤(U.card:ℝ)^2/4 := by
    let A:=U.filter (·≤j)
    let B:=U.filter (j<·)
    have box : E.filter (fun z=>z.1≤j ∧ j<z.2)= A×ˢB := by
      ext z
      simp only [E,pairs,A,B,mem_filter,mem_product]
      constructor
      · rintro ⟨⟨⟨u,v⟩,_⟩,a,b⟩;exact ⟨⟨u,a⟩,v,b⟩
      · rintro ⟨⟨u,a⟩,v,b⟩;exact ⟨⟨⟨u,v⟩,a.trans_lt b⟩,a,b⟩
    have c := card_filter_add_card_filter_not (s:=U) (p:=fun v=>v≤j)
    have cc : A.card+B.card=U.card := by simpa [A,B,not_le] using c
    have eqn : (A.card:ℝ)+B.card=U.card := by exact_mod_cast cc
    unfold w
    rw [←sum_filter,box,sum_const,card_product,nsmul_eq_mul,mul_one]
    push_cast
    nlinarith only [congrArg (fun x:ℝ=>x^2) eqn,sq_nonneg ((A.card:ℝ)-B.card)]
  calc
    _ = ∑z∈E,∑j∈cuts,w z j := sum_congr rfl cost
    _ = ∑j∈cuts,∑z∈E,w z j := sum_comm
    _ ≤ ∑j∈cuts,(U.card:ℝ)^2/4 := sum_le_sum pay
    _ = _ := by simp [cuts,two_mul];ring

theorem full_positive (U : Finset ℕ) {P : ℕ} (hp : 0<P) (inside : U⊆Ico P (2*P)) :
    (∑u∈U,∑v∈U.filter (u<·),Real.sqrt (((v-u:ℕ):ℝ)/P))≤(U.card:ℝ)^2/(2*Real.sqrt 2) := by
  let f (z:ℕ×ℕ):ℝ:=Real.sqrt (((z.2-z.1:ℕ):ℝ)/P)
  let E:=pairs U
  have sqr (z:ℕ×ℕ) : f z^2=((z.2-z.1:ℕ):ℝ)/P := Real.sq_sqrt (by positivity)
  have base:=sum_mul_sq_le_sq_mul_sq E (fun _=>(1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sqr,←sum_div] at base
  have pos : 0<(P:ℝ) := Nat.cast_pos.mpr hp
  have mass : (∑z∈E,((z.2-z.1:ℕ):ℝ))/P≤(U.card:ℝ)^2/4 := by apply (div_le_iff₀ pos).mpr;linarith only [distance_sum U inside]
  have soft:=mul_le_mul (pairs_card U) mass (div_nonneg (sum_nonneg (fun _ _=>Nat.cast_nonneg _)) pos.le) (by positivity)
  rw [←pairs_sum]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*Real.sqrt 2)).mpr
  change (∑z∈E,f z)*(2*Real.sqrt 2)≤(U.card:ℝ)^2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  nlinarith only [base.trans soft]

end
end LegendreP2.DyadicSpacing
