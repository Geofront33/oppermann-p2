module

public import LegendreP2.RosserGroups

@[expose] public section

namespace LegendreP2.Rosser.Groups
open Finset
noncomputable section

def monomialMass (score : ℕ→ℕ) (f : ℕ→ℝ) (j : ℕ) (xs : List ℕ) :=
  ((xs.prod:ℝ)⁻¹)*f (j-(xs.map score).sum)

def support (score : ℕ→ℕ) (f : ℕ→ℝ) (ss : List SieveStep) : Table :=
  fun u j=>((monomials ss u j).map (monomialMass score f j)).sum

theorem support_nil (score : ℕ→ℕ) (f : ℕ→ℝ) (b : Bool) (j : ℕ) :
    support score f [] b j=f j := by simp [support,monomials,monomialMass]

private theorem weight_cons (score : ℕ→ℕ) (f : ℕ→ℝ) (p j : ℕ) (xs : List ℕ) :
    monomialMass score f j (p::xs)=(p:ℝ)⁻¹*monomialMass score f (j-score p) xs := by
  simp only [monomialMass,List.prod_cons,Nat.cast_mul,mul_inv_rev,List.map_cons,List.sum_cons,Nat.sub_sub]
  ring

private theorem cost_insert (score : ℕ→ℕ) (f : ℕ→ℝ) (s : SieveStep) (old : List SieveStep)
    (correct : score s.prime=s.score) (b : Bool) (j : ℕ) :
    support score f (s::old) b j =
      if !b && s.clearLower j then 0 else
       support score f old b j+(s.prime:ℝ)⁻¹*move s.score 1 (support score f old) b j := by
  have scaling (xs : List (List ℕ)) :
      ((xs.map (s.prime::·)).map (monomialMass score f j)).sum =
        (s.prime:ℝ)⁻¹*(xs.map (monomialMass score f (j-s.score))).sum := by
    induction xs with
    | nil=>simp
    | cons a xs ih=>simp only [List.map_cons,List.sum_cons,weight_cons,correct,ih,mul_add]
  simp only [List.map_map] at scaling
  cases b <;> by_cases clear:s.clearLower j <;> by_cases test:3*s.score<j <;>
    simp [support,monomials,gate,move,clear,test,List.map_append,List.sum_append,scaling]

/-- The first moment and every one of the cost profiles in Model.extend
follow the positive equal-score operator for any terminal weight f. -/
theorem support_expansion (score : ℕ→ℕ) (f : ℕ→ℝ) (old : List SieveStep) (v : ℕ) (ps : List ℕ)
    (nd : ps.Nodup) (same : ∀p∈ps,score p=v) (b : Bool) (j : ℕ) :
    support score f (steps v ps++old) b j = expansion v 1 ps.toFinset (support score f old) b j := by
  induction ps generalizing b j with
  | nil=>simp [steps,expansion,BlockSieve.coeff,BlockSieve.divisor,path]
  | cons p ps ih=>
    obtain ⟨absent,nt⟩:=List.nodup_cons.mp nd
    have subset (q : ℕ) (mem:q∈ps) := same q (List.mem_cons_of_mem _ mem)
    have funEq : support score f (steps v ps++old)=expansion v 1 ps.toFinset (support score f old) :=
      funext (fun b=>funext (ih nt subset b))
    rw [List.toFinset_cons,expansion_insert _ _ _ (by simpa using absent),←funEq]
    change support score f ((step v (fun _=>false) p)::(steps v ps++old)) b j=_
    rw [cost_insert _ _ _ _ (same p List.mem_cons_self)]
    simp [step]

theorem masked_support (score : ℕ→ℕ) (f : ℕ→ℝ) (old : List SieveStep) (v : ℕ)
    (p : ℕ) (ps : List ℕ) (cut : ℕ→Bool) (nd : (p::ps).Nodup)
    (same : ∀q∈p::ps,score q=v) (b : Bool) (j : ℕ) :
    support score f (maskedSteps v cut (p::ps)++old) b j =
      mask cut (expansion v 1 (p::ps).toFinset (support score f old)) b j := by
  have funEq : support score f (steps v (p::ps)++old)=expansion v 1 (p::ps).toFinset (support score f old) :=
    funext (fun s=>funext (support_expansion score f old v (p::ps) nd same s))
  rw [←funEq,mask]
  change support score f ((step v cut p)::(steps v ps++old)) b j =
    if !b && cut j then 0 else support score f ((step v (fun _=>false) p)::(steps v ps++old)) b j
  rw [cost_insert _ _ _ _ (same p List.mem_cons_self),cost_insert _ _ _ _ (same p List.mem_cons_self)]
  simp [step]

end
end LegendreP2.Rosser.Groups
