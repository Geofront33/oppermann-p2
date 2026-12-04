module

public import LegendreP2.ComparisonHalfCoefficients

@[expose] public section

namespace LegendreP2.Comparison.Half
open Finset Complex
noncomputable section

private theorem orth {N : ℕ} [NeZero N] (u : ZMod N) :
    (∑k∈range N,ZMod.stdAddChar (u*(k:ZMod N)))=if u=0 then (N:ℂ) else 0 := by
  let e : Fin N ≃ ZMod N :=
    ⟨fun i=>(i.val:ZMod N),fun k=>⟨k.val,k.val_lt⟩,
      fun i=>Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]),ZMod.natCast_zmod_val⟩
  rw [←Fin.sum_univ_eq_sum_range]
  change (∑i:Fin N,ZMod.stdAddChar (u*e i))=_
  rw [e.sum_comp (fun k=>ZMod.stdAddChar (u*k))]
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

theorem inversion {D : ℕ} [NeZero D] {a b : ℕ} (ha : a<D) (hb : b<D) :
    (∑k∈range (2*D),coeff D (k:ZMod (2*D))*ZMod.stdAddChar (((a+1:ℕ):ZMod (2*D))*(k:ZMod (2*D)))*
      ZMod.stdAddChar (-((b:ZMod (2*D))*(k:ZMod (2*D)))))=(if a<b then 1 else 0) := by
  let N:=2*D
  let U (t : ℕ) : ZMod N := (t:ZMod N)+(a+1:ℕ)-(b:ZMod N)
  let c (t k : ℕ) := ZMod.stdAddChar (U t*(k:ZMod N))
  have dn : (D:ℂ)≠0 := by exact_mod_cast NeZero.ne D
  have one (k : ℕ) : coeff D (k:ZMod N)*ZMod.stdAddChar (((a+1:ℕ):ZMod N)*(k:ZMod N))*
      ZMod.stdAddChar (-((b:ZMod N)*(k:ZMod N)))=(∑t∈range D,c t k)/(2*D) := by
    unfold coeff
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,sum_mul,sum_mul]
    congr 1
    apply sum_congr rfl
    intro t _
    simp only [←AddChar.map_add_eq_mul]
    apply congrArg (fun x:ZMod N=>ZMod.stdAddChar x)
    dsimp [c,U]
    ring
  have eq (t : ℕ) (ht : t<D) : U t=0 ↔ t+(a+1)=b := by
    change (t:ZMod N)+((a+1:ℕ):ZMod N)-(b:ZMod N)=0 ↔ _
    rw [sub_eq_zero,←Nat.cast_add,ZMod.natCast_eq_natCast_iff]
    exact ⟨fun h=>h.eq_of_lt_of_lt (by dsimp [N];omega) (by dsimp [N];omega),fun h=>h ▸ Nat.ModEq.refl _⟩
  calc
    _=∑k∈range N,(∑t∈range D,c t k)/(2*D):=sum_congr rfl fun k _=>one k
    _=∑t∈range D,(∑k∈range N,c t k)/(2*D):=by simp_rw [sum_div];rw [sum_comm]
    _=∑t∈range D,if t+(a+1)=b then (1:ℂ) else 0:=by
      apply sum_congr rfl
      intro t ht
      change (∑k∈range N,ZMod.stdAddChar (U t*(k:ZMod N)))/(2*D)=_
      rw [orth]
      by_cases h : t+(a+1)=b
      · rw [if_pos ((eq _ (mem_range.mp ht)).mpr h),if_pos h]
        simp [N,dn]
      · rw [if_neg (fun u=>h ((eq _ (mem_range.mp ht)).mp u)),if_neg h,zero_div]
    _=_:=by
      by_cases lt : a<b
      · have single : ∀t:ℕ,t+(a+1)=b ↔ t=b-(a+1) := fun _=>by omega
        simp_rw [single]
        simp [lt,show b-(a+1)<D by omega]
      · rw [if_neg lt]
        exact sum_eq_zero fun t _=>if_neg (by omega)

end
end LegendreP2.Comparison.Half
