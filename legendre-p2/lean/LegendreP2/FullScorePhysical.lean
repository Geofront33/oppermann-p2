module

public import LegendreP2.FullScoreRoutes
public import LegendreP2.FullScoreReadout
public import LegendreP2.NestedDivisors

@[expose] public section

namespace LegendreP2.FullScore
open Rosser Rosser.Groups ScoredSieve ScoredSieve.Design NestedConclusion NestedWeights
open Finset Real
noncomputable section
open scoped Classical

def deduct (j p : ℕ) := j-CompletePrimes.score p
def gate (j p : ℕ) : Prop := 3*CompletePrimes.score p<j
def primes (n cap : ℕ) := (ordinary n cap).map SieveStep.prime

theorem evaluate_total (n cap : ℕ) (f : ℕ→ℝ) (b : Bool) (j : ℕ) :
    Groups.read (evaluate (fun s=>f s.prime) (ordinary n cap)) b j =
      NestedWeights.total deduct gate f j b (primes n cap):=by
  have run (ss : List SieveStep) (label : ∀s∈ss,s.score=CompletePrimes.score s.prime)
      (plain : ∀s∈ss,∀j,s.clearLower j=false) (b : Bool) (j : ℕ) :
      Groups.read (evaluate (fun s=>f s.prime) ss) b j=NestedWeights.total deduct gate f j b (ss.map SieveStep.prime):=by
    induction ss generalizing b j with
    | nil=>cases b <;> simp [NestedWeights.total,NestedWeights.coefficient,accepted,Groups.read,evaluate,trivialBand]
    | cons s ss ih=>
      have tail:=ih (fun a ha=>label a (List.mem_cons_of_mem _ ha)) (fun a ha=>plain a (List.mem_cons_of_mem _ ha))
      have step:=label s List.mem_cons_self
      have zero:=plain s List.mem_cons_self j
      simp only [List.map_cons,cons_eq,evaluate]
      cases b <;> simp only [Groups.read,Rosser.insert,zero,step,deduct,gate,if_false,if_true,Bool.false_eq_true,
        false_implies,true_implies,Bool.not_false,Bool.not_true]
      · rw [←tail false,←tail true];rfl
      · rw [←tail true,←tail false];by_cases cond : 3*CompletePrimes.score s.prime<j <;> simp [cond,Groups.read]
  exact run _ (fun _ hs=>(DyadicRosserSchedule.label (List.mem_filter.mp hs).1).2.1.symm)
    (fun _ hs=>no_clear (List.mem_filter.mp hs).1) b j

def markedOrBase (n p : ℕ) := p=1 ∨ p∈marked n

def raw (n cap p : ℕ) (b : Bool) (j : ℕ) :=
  ∑m∈WindowMass.interval n,Groups.read (evaluate (dividesIndicator m) (ordinary n cap)) b j*divides m p

def error (n cap p : ℕ) (b : Bool) (j : ℕ) :=
  ∑xs∈NestedDivisors.terms (primes n cap),NestedWeights.coefficient deduct gate (fun _=>1) j b xs*
    Bilinear.remainder (n^2:ℕ) (n^2+2*n:ℕ) (xs.prod*p:ℕ)

theorem model_and_error (n cap p : ℕ) (b : Bool) (j : ℕ) (ok : markedOrBase n p) :
    raw n cap p b j=2*(n:ℝ)/p*Groups.read (model (ordinary n cap)) b j+error n cap p b j:=by
  let ps:=primes n cap
  have sub : (ordinary n cap).Sublist (DyadicRosserSchedule.schedule noClip cap):=List.filter_sublist
  have nd : ps.Nodup:=(DyadicRosserSchedule.nd noClip cap).sublist (sub.map SieveStep.prime)
  have prime (q : ℕ) (hq : q∈ps) : q.Prime:=by
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hq
    exact DyadicRosserSchedule.pr (sub.subset hs)
  have flag : p=1 ∨ p.Prime ∧ p∉ps:=by
    rcases ok with h|h
    · exact Or.inl h
    · have ⟨pr,low,_⟩:=marked_spec h
      refine Or.inr ⟨pr,?_⟩
      rintro hp
      obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hp
      exact low.not_gt (of_decide_eq_true (List.mem_filter.mp hs).2)
  have eqn:=NestedDivisors.model_and_remainder deduct gate 0 false deduct gate j b [] ps
    (by simpa using nd) (by simpa using prime) n p (by simpa using flag)
  have readf (f : ℕ→ℝ) := evaluate_total n cap f b j
  change (∑m∈WindowMass.interval n,Groups.read (evaluate (fun s=>divides m s.prime) (ordinary n cap)) b j*divides m p)=
    2*(n:ℝ)/p*Groups.read (evaluate (fun s=>NestedDivisors.reciprocal s.prime) (ordinary n cap)) b j+_
  simp_rw [readf]
  simpa only [error,ps,List.sublists'_nil,List.map_nil,List.prod_nil,List.map_singleton,List.sum_singleton,
    NestedDivisors.terms,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,sum_singleton,
    NestedWeights.total,NestedWeights.coefficient,accepted,if_true,one_mul,mul_one,Nat.one_mul] using eqn

private theorem clean_iff {n cap m : ℕ} (fits : (z n)^4≤(2:ℝ)^cap) (nz : m≠0) :
    (∀s∈ordinary n cap,¬s.prime∣m) ↔ ∀q∈m.primeFactors,z n≤(q:ℝ) :=by
  constructor
  · intro hc q hq
    by_contra! lt
    have mem:=(threshold_mem fits).mpr ⟨Nat.prime_of_mem_primeFactors hq,lt⟩
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp mem
    exact hc s hs (Nat.dvd_of_mem_primeFactors hq)
  · intro hc s hs dv
    have ⟨pr,lt⟩:=(threshold_mem fits).mp (List.mem_map.mpr ⟨s,hs,rfl⟩)
    exact lt.not_ge (hc _ (pr.mem_primeFactors dv nz))

private theorem actual_charges {n m : ℕ} (hm : m≠0)
    (hc : ∀q∈m.primeFactors,z n≤(q:ℝ)) (hy : 1<y n) :
    Richert.charges (y n) m=∑p∈marked n,Richert.unitCharge (y n) p*divides m p:=by
  have eqn : (m.primeFactors.filter fun p : ℕ => (p:ℝ)<y n)=(marked n).filter (fun p => p∣m) := by
    ext p; simp only [marked,mem_filter,Nat.mem_primesBelow,Nat.lt_ceil]
    constructor
    · rintro ⟨hp,l⟩
      exact ⟨⟨⟨l,Nat.prime_of_mem_primeFactors hp⟩,hc p hp⟩,Nat.dvd_of_mem_primeFactors hp⟩
    · rintro ⟨⟨⟨lt,pr⟩,_⟩,dvd⟩; exact ⟨pr.mem_primeFactors dvd hm,lt⟩
  unfold Richert.charges
  calc
    _ = ∑ p ∈ m.primeFactors.filter (fun p : ℕ => (p:ℝ)<y n), Richert.unitCharge (y n) p := by
      rw [sum_filter]
      apply sum_congr rfl; intro p _
      split_ifs with lt
      · rfl
      · have log := Real.log_le_log (by linarith : 0<y n) (le_of_not_gt lt)
        exact max_eq_left (by linarith only [(one_le_div (Real.log_pos hy)).mpr log])
    _ = _ := by
      rw [eqn,sum_filter]
      apply sum_congr rfl; intro p _; by_cases dvd : p∣m <;> simp [dvd,divides]

def combine (n : ℕ) (U : ℕ→Bool→ℕ→ℝ) :=
  (3-(NestedModel.b:ℝ))*U 1 false (baseLevel n)-
    ∑p∈marked n,Richert.unitCharge (y n) p*U p true (markLevel n p)

theorem raw_lower {n cap : ℕ} (hl : 0<L n) (fits : (z n)^4≤(2:ℝ)^cap) :
    combine n (raw n cap)≤∑m∈Richert.rough n (z n),weight n m:=by
  let ps:=ordinary n cap
  let val m:=evaluate (dividesIndicator m) ps
  let clean (m : ℕ):=∀q∈m.primeFactors,z n≤(q:ℝ)
  let ind (m:ℕ) : ℝ:=if clean m then 1 else 0
  have hy : 1<y n:=one_lt_exp_iff.mpr (mul_pos (by norm_num [NestedModel.v,NestedModel.b]) hl)
  have each (m : ℕ) (hm : m∈WindowMass.interval n) :
      (3-(NestedModel.b:ℝ))*(val m).lower (baseLevel n)-
      ∑p∈marked n,Richert.unitCharge (y n) p*((val m).upper (markLevel n p)*divides m p)≤
      if clean m then weight n m else 0:=by
    have nz:=Nat.ne_zero_of_lt (mem_Ioo.mp hm).1
    have h:=pointwise_brackets ps m
    have eqn : (if ∀s∈ps,¬s.prime∣m then (1:ℝ) else 0)=ind m:=by
      by_cases c : clean m
      · rw [if_pos (show ∀s∈ps,¬s.prime∣m from (clean_iff fits nz).mpr c)]
        simp [ind,c]
      · rw [if_neg (show ¬(∀s∈ps,¬s.prime∣m) from fun hh=>c ((clean_iff fits nz).mp hh))]
        simp [ind,c]
    rw [eqn] at h
    have basic:=mul_le_mul_of_nonneg_left (h (baseLevel n)).1 (by norm_num [NestedModel.b] : 0≤3-(NestedModel.b:ℝ))
    have markedBound:=sum_le_sum (s:=marked n) (fun p _=>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h (markLevel n p)).2 (by unfold divides;split <;> norm_num : (0:ℝ)≤divides m p))
      (le_max_left 0 (1-log (p:ℝ)/log (y n))))
    change (∑p∈marked n,Richert.unitCharge (y n) p*(ind m*divides m p))≤_ at markedBound
    have out:=sub_le_sub basic markedBound
    apply out.trans
    by_cases isClean : clean m
    · simp only [ind,if_pos isClean,one_mul,mul_one,weight,actual_charges nz isClean hy,le_refl]
    · simp only [ind,if_neg isClean,zero_mul,mul_zero,sum_const_zero,sub_zero,le_refl]
  have all:=sum_le_sum each
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum] at all
  rw [Finset.sum_comm (s:=WindowMass.interval n) (t:=marked n)] at all
  unfold combine raw
  simpa only [divides,one_dvd,if_true,if_false,Bool.false_eq_true,mul_one,Groups.read,ps,val,clean,Richert.rough,Finset.sum_filter,
    ←Finset.mul_sum] using all

end
end LegendreP2.FullScore
