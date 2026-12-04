module

public import LegendreP2.RosserModulusLimit
public import LegendreP2.DyadicMarkedBoxes

@[expose] public section

namespace LegendreP2.DyadicBlockMachine
open Finset Rosser
noncomputable section

private theorem log_box {d r : ℕ} (dd : d≠0) : d.log2=r ↔ 2^r≤d ∧ d<2*2^r := by
  have h:=Nat.lt_log2_self (n:=d)
  rw [pow_succ,Nat.mul_comm] at h
  constructor
  · rintro rfl;exact ⟨Nat.log2_self_le dd,h⟩
  · rintro ⟨lo,hi⟩
    have a : r≤d.log2 := le_of_not_gt (fun u=>lo.not_gt ((Nat.log2_lt dd).mp u))
    have b : d.log2<r+1 := (Nat.log2_lt dd).mpr (by simpa [pow_succ,Nat.mul_comm] using hi)
    omega

theorem supported_boxes {ss : List SieveStep} {j q d : ℕ} (three : 3≤q) (top : j≤4*q)
    (ord : ss.Pairwise (fun a b=>b.prime<a.prime ∧ b.score≤a.score))
    (pr : ∀s∈ss,s.prime.Prime) (score : ∀s∈ss,s.prime^4≤2^s.score)
    (mem : d∈moduli ss true j) : 0<d ∧ d.log2<q-2 := by
  have pos : 0<d := by
    obtain ⟨xs,hx,rfl⟩:=mem_moduli.mp mem
    apply List.prod_pos;intro p hp
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp ((monomial_sublist hx).subset hp);exact (pr s hs).pos
  refine ⟨pos,?_⟩
  by_cases one : d=1
  · subst d;change 0<q-2;omega
  have bound:=(upper_modulus_limit ord pr score mem one).1.trans_le (Nat.pow_le_pow_right (by decide : 0<2) top)
  rw [mul_comm 4 q,pow_mul] at bound
  have less : 4*d<2^q := (Nat.pow_lt_pow_iff_left (by decide : 4≠0)).mp bound
  have prod : 2^q=4*2^(q-2) := calc
    _ = 2^(2+(q-2)) := congrArg (fun k=>2^k) (by omega)
    _ = _ := by rw [pow_add];rfl
  exact (Nat.log2_lt pos.ne').mpr (Nat.lt_of_mul_lt_mul_left (prod ▸ less))

theorem boxes_partition {ss : List SieveStep} {j q : ℕ} (three : 3≤q) (top : j≤4*q)
    (ord : ss.Pairwise (fun a b=>b.prime<a.prime ∧ b.score≤a.score))
    (pr : ∀s∈ss,s.prime.Prime) (score : ∀s∈ss,s.prime^4≤2^s.score)
    (n : ℕ) (P : Finset ℕ) (w c : ℕ→ℝ) :
    rectangle n P (moduli ss true j) w c = ∑r∈range (q-2),rectangle n P (modulusBox ss j r) w c := by
  let D:=moduli ss true j
  have limits (d : ℕ) (hd : d∈D):=supported_boxes three top ord pr score hd
  have cover : ∀d∈D,d.log2∈range (q-2) := fun d h=>mem_range.mpr (limits d h).2
  have fiber (r : ℕ) : D.filter (fun d=>d.log2=r)=modulusBox ss j r := by
    apply filter_congr;intro d hd;apply log_box (limits d hd).1.ne'
  unfold rectangle
  rw [sum_comm (s:=range (q-2)) (t:=P)]
  apply sum_congr rfl;intro p _
  rw [←sum_fiberwise_of_maps_to cover (fun d=>w p*c d*discrepancy n (p*d))]
  simp_rw [fiber]

/-- Only the scalar model and the finitely many actual modulus bins
enter the upper bound for a marked prime block. -/
theorem markRange_boxes {n z Y lo hi j q : ℕ} (three : 3≤q) (top : j≤4*q) (ss : List SieveStep)
    (ord : ss.Pairwise (fun a b=>b.prime<a.prime ∧ b.score≤a.score))
    (pr : ∀s∈ss,s.prime.Prime) (score : ∀s∈ss,s.prime^4≤2^s.score)
    (nd : (ss.map SieveStep.prime).Nodup) (set : (ss.map SieveStep.prime).toFinset=prefixPrimes z)
    (cost : ℕ→ℝ)
    (boxes : ∀r<q-2,|rectangle n (prefixPrimes hi \ prefixPrimes lo) (modulusBox ss j r)
        (fun p=>max 0 ((Y:ℝ)-DoubleMark.score p)/Y) modulusSign|≤cost r) :
    markRange n z Y lo hi ≤
      ((∑p∈prefixPrimes hi \ prefixPrimes lo,(max 0 ((Y:ℝ)-DoubleMark.score p)/Y)/p)*n)*
      (Rosser.evaluate (fun s=>(s.prime:ℝ)⁻¹) ss).upper j + ∑r∈range (q-2),cost r := by
  apply (markRange_upper (n:=n) (lo:=lo) (hi:=hi) (Y:=Y) (j:=j) ss pr nd set).trans
  apply add_le_add le_rfl
  rw [boxes_partition three top ord pr score]
  exact sum_le_sum (fun r hr=>(le_abs_self _).trans (boxes r (mem_range.mp hr)))

end
end LegendreP2.DyadicBlockMachine
