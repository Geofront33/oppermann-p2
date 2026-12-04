module

public import LegendreP2.DyadicMarkCost
public import LegendreP2.RosserSupportMoment

@[expose] public section

namespace LegendreP2.DyadicBlockMachine.PriceWords
open Finset Rosser Rosser.Groups Real TentFourier
noncomputable section

def profileSeed (slack left : ℕ) : ℝ :=
  if left≤4*slack then min 2 (pow2 ((slack:ℝ)-(left:ℝ)/4)) else 0

theorem seed_nonneg (s j : ℕ) : 0≤profileSeed s j := by
  unfold profileSeed pow2;split_ifs
  · exact le_min (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  · rfl

private theorem quartic (xs : List ℕ) (score : ℕ→ℕ) (h : ∀p∈xs,p^4≤2^score p) :
    xs.prod^4≤2^(xs.map score).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simpa only [List.prod_cons,List.map_cons,List.sum_cons,mul_pow,pow_add] using
      Nat.mul_le_mul (h p List.mem_cons_self) (ih (fun x mem=>h x (List.mem_cons_of_mem _ mem)))

private theorem seed_weight {d v j r s : ℕ} (slack : 0<s) (level : j≤4*(s+r))
    (lo : 2^r≤d) (hi : d<2*2^r) (source : d^4≤2^v) :
    (1:ℝ)/(2:ℝ)^r≤(d:ℝ)⁻¹*profileSeed s (j-v) := by
  have dp : 0<d:=(by positivity : 0<2^r).trans_le lo
  have pr : 0<(2:ℝ)^r:=by positivity
  have l : 4*r≤v := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [Nat.mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left lo 4).trans source
  have vbound : (d:ℝ)≤pow2 ((v:ℝ)/4) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg (α:=ℝ) d) (Real.rpow_nonneg (by norm_num) _) (by decide : 4≠0)).mp
    rw [←Real.rpow_mul_natCast (by norm_num : 0≤(2:ℝ)),show (v:ℝ)/4*(4:ℕ)=v by push_cast;ring,Real.rpow_natCast]
    exact_mod_cast source
  have two : (d:ℝ)/(2:ℝ)^r≤2 := (div_le_iff₀ pr).mpr (by exact_mod_cast hi.le)
  have term : (d:ℝ)/(2:ℝ)^r≤pow2 ((s:ℝ)-((j-v:ℕ):ℝ)/4) := by
    by_cases live : v≤j
    · rw [Nat.cast_sub live]
      apply (div_le_iff₀ pr).mpr
      apply vbound.trans
      unfold pow2
      rw [←Real.rpow_natCast (2:ℝ) r,←Real.rpow_add (by norm_num : 0<(2:ℝ))]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h : (j:ℝ)≤4*((s:ℝ)+r) := by exact_mod_cast level
      linarith only [h]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge live),Nat.cast_zero,zero_div,sub_zero,pow2,Real.rpow_natCast]
      exact two.trans (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) slack : (2:ℕ)^1≤2^s))
  have val : (d:ℝ)/(2:ℝ)^r≤profileSeed s (j-v) := by
    rw [profileSeed,if_pos (by omega)];exact le_min two term
  rw [←div_eq_inv_mul]
  have dd := Nat.cast_pos (α:=ℝ).mpr dp
  apply (le_div_iff₀ dd).mpr
  simpa only [div_mul_eq_mul_div,one_mul] using val

private theorem sum_mono (xs : List α) (f g : α→ℝ) (h : ∀x∈xs,f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>exact add_le_add (h x List.mem_cons_self) (ih (fun _ hx=>h _ (List.mem_cons_of_mem _ hx)))

/-- A terminal-weight support bound gives the count of actual moduli
in the chosen bin. The unit modulus and truncated subtractions are included. -/
theorem density_from_profile (mask : ℕ→ℕ→Bool) (z j r s : ℕ) (slack : 0<s)
    (level : j≤4*(s+r)) {ρ : ℝ}
    (profile : support CompletePrimes.score (profileSeed s) (DyadicRosserSchedule.schedule mask z) true j≤ρ) :
    ∑d∈modulusBox (DyadicRosserSchedule.schedule mask z) j r,|modulusSign d|≤ρ*(2:ℝ)^r := by
  let ss:=DyadicRosserSchedule.schedule mask z
  let xs:=monomials ss true j
  let pick:=fun d : ℕ=> if 2^r≤d ∧ d<2*2^r then (1:ℝ)/(2:ℝ)^r else 0
  have invsum : (∑d∈modulusBox ss j r,|modulusSign d|)/(2:ℝ)^r = (xs.map (fun ps=>pick ps.prod)).sum := by
    rw [sum_div,modulusBox,sum_filter]
    simp only [abs_modulusSign]
    change (∑d∈((xs.map List.prod).toFinset),pick d)=_
    rw [List.sum_toFinset _ (moduli_nodup (fun _ hs=>DyadicRosserSchedule.pr hs) (DyadicRosserSchedule.nd mask z) true j),
      List.map_map];rfl
  have le (ps : List ℕ) (hp : ps∈xs) : pick ps.prod≤monomialMass CompletePrimes.score (profileSeed s) j ps := by
    unfold pick monomialMass
    split_ifs with h
    · apply seed_weight slack level h.1 h.2
      apply quartic
      intro p mem
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ((monomial_sublist hp).subset mem)
      have lab:=DyadicRosserSchedule.label hu
      exact (DyadicRosserSchedule.score_iff lab.1.pos).mp le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (seed_nonneg ..)
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^r)).mp
  rw [invsum];exact (sum_mono xs _ _ le).trans profile

end
end LegendreP2.DyadicBlockMachine.PriceWords
