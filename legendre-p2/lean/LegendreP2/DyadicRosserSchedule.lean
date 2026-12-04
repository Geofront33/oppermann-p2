module

public import LegendreP2.RosserGroups
public import LegendreP2.DyadicBlockSource

@[expose] public section

namespace LegendreP2.DyadicRosserSchedule
open Rosser Rosser.Groups DyadicBlockMachine Finset BlockSieve
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

/-- The dyadic equality p⁴=2ᵛ can occur only for p=2,v=4. -/
theorem prime_endpoint {p v : ℕ} (pr : p.Prime) (e : p^4=2^v) : p=2 ∧ v=4 := by
  have dv : p∣2^v := e ▸ (dvd_pow_self p (by decide : 4≠0))
  have two:=pr.dvd_of_dvd_pow dv
  have pe:=((Nat.dvd_prime Nat.prime_two).mp two).resolve_left pr.ne_one
  subst p
  exact ⟨rfl,(Nat.pow_right_injective (show 2≤2 by decide)) e.symm⟩

theorem score_iff {p v : ℕ} (hp : 0<p) : CompletePrimes.score p≤v ↔ p^4≤2^v := by
  rw [CompletePrimes.score,Nat.size_le]
  have pp:=Nat.pow_pos hp (n:=4)
  omega

private theorem score_pos {p : ℕ} (pr : p.Prime) : 0<CompletePrimes.score p := by
  apply Nat.pos_of_ne_zero
  intro z
  have h:=(score_iff pr.pos).mp z.le
  have p:=Nat.pow_le_pow_left pr.two_le 4
  omega

/-- Up to score forty the polynomial machine uses the kernel-certified
small-prime bank itself. Above forty its prime sets are the disjoint
strict fourth-power blocks of the second volume. -/
def bucket (v : ℕ) : Finset ℕ :=
  if v≤40 then CompletePrimes.bucket v else blockPrimes v

theorem in_bucket {p v : ℕ} (hv : 0<v) :
    p∈bucket v ↔ p.Prime ∧ CompletePrimes.score p=v := by
  by_cases small : v≤40
  · rw [bucket,if_pos small,CompletePrimes.bucket,mem_filter,CompletePrimes.primeSet_spec (by decide)]
    constructor
    · exact fun h=>⟨h.1.2,h.2⟩
    · rintro ⟨pr,e⟩
      have pw:=(score_iff pr.pos).mp (e.le.trans small)
      have h : p≤1024 := (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp pw
      exact ⟨⟨by dsimp [CompletePrimes.smallLimit];omega,pr⟩,e⟩
  · rw [bucket,if_neg small,mem_block]
    constructor
    · rintro ⟨pr,low,upp⟩
      have lt : 2^(v-1)<p^4 := lt_of_le_of_ne low (by intro e;obtain ⟨_,ex⟩:=prime_endpoint pr e.symm;omega)
      have s:=(score_iff pr.pos).mpr upp.le
      have ns:=mt (score_iff (v:=v-1) pr.pos).mp (not_le.mpr lt)
      exact ⟨pr,by omega⟩
    · rintro ⟨pr,e⟩
      have s:=(score_iff pr.pos).mp e.le
      have low:=not_le.mp (mt (score_iff (v:=v-1) pr.pos).mpr (by omega))
      refine ⟨pr,low.le,lt_of_le_of_ne s ?_⟩
      intro eq
      obtain ⟨_,ex⟩:=prime_endpoint pr eq
      omega

def primes (v : ℕ) := (bucket v).sort (·≥·)

theorem primes_spec {p v : ℕ} (hv : 0<v) : p∈primes v ↔ p.Prime ∧ CompletePrimes.score p=v :=
  (Finset.mem_sort _).trans (in_bucket hv)

theorem primes_descending (v : ℕ) : (primes v).Pairwise (·>·) := (sortedGT_sort _).pairwise

private theorem masked_primes (v : ℕ) (c : ℕ→Bool) (ps : List ℕ) :
    (maskedSteps v c ps).map SieveStep.prime=ps := by
  cases ps <;> simp [maskedSteps,steps,step,Function.comp_def]

private theorem masked_score {v : ℕ} {c : ℕ→Bool} {ps : List ℕ} {s : SieveStep}
    (h : s∈maskedSteps v c ps) : s.score=v := by
  cases ps with
  | nil => simp [maskedSteps] at h
  | cons p ps =>
    simp only [maskedSteps,List.mem_cons,steps,List.mem_map] at h
    rcases h with rfl|⟨q,_,rfl⟩ <;> rfl

/-- The group mask is on the largest prime, processed last by evaluate.
Within the group all other primes have the lower reset disabled. -/
def schedule (cutAt : ℕ→ℕ→Bool) : ℕ→List SieveStep
  | 0=>[]
  | k+1=>maskedSteps (k+1) (cutAt (k+1)) (primes (k+1))++schedule cutAt k

theorem member {cutAt : ℕ→ℕ→Bool} {v p : ℕ} :
    p∈(schedule cutAt v).map SieveStep.prime ↔ p.Prime ∧ CompletePrimes.score p≤v := by
  induction v with
  | zero =>
    simp only [schedule,List.map_nil,List.not_mem_nil,false_iff,not_and]
    intro pr;have h:=score_pos pr;omega
  | succ v ih =>
    rw [schedule,List.map_append,masked_primes,List.mem_append,primes_spec (by omega),ih]
    constructor
    · rintro (⟨pr,x⟩|⟨pr,x⟩) <;> exact ⟨pr,by omega⟩
    · rintro ⟨pr,x⟩
      rcases Nat.eq_or_lt_of_le x with e|l
      · exact Or.inl ⟨pr,e⟩
      · exact Or.inr ⟨pr,by omega⟩

theorem label {cutAt : ℕ→ℕ→Bool} {v : ℕ} {s : SieveStep} (h : s∈schedule cutAt v) :
    s.prime.Prime ∧ CompletePrimes.score s.prime=s.score ∧ s.score≤v := by
  induction v with
  | zero=>simp [schedule] at h
  | succ v ih =>
    rcases List.mem_append.mp h with m|m
    · have mp : s.prime∈primes (v+1) := by rw [←masked_primes (v+1) (cutAt (v+1)) (primes (v+1))];exact List.mem_map.mpr ⟨s,m,rfl⟩
      obtain ⟨pr,e⟩:=(primes_spec (by omega)).mp mp
      have l:=masked_score m
      exact ⟨pr,e.trans l.symm,l.le⟩
    · obtain ⟨pr,e,b⟩:=ih m
      exact ⟨pr,e,by omega⟩

theorem decreasing (c : ℕ→ℕ→Bool) (v : ℕ) :
    ((schedule c v).map SieveStep.prime).Pairwise (·>·) := by
  induction v with
  | zero=>simp [schedule]
  | succ v ih =>
    rw [schedule,List.map_append,masked_primes,List.pairwise_append]
    refine ⟨primes_descending _,ih,?_⟩
    intro p hp q hq
    obtain ⟨_,sp⟩:=(primes_spec (by omega)).mp hp
    obtain ⟨_,sq'⟩:=member.mp hq
    by_contra! le
    have s : CompletePrimes.score p≤CompletePrimes.score q :=
      Nat.size_le_size (Nat.sub_le_sub_right (Nat.pow_le_pow_left le _) _)
    omega

theorem ord (c : ℕ→ℕ→Bool) (v : ℕ) : (schedule c v).Pairwise (fun a b=>b.score≤a.score) := by
  induction v with
  | zero=>simp [schedule]
  | succ v ih =>
    rw [schedule,List.pairwise_append]
    refine ⟨?_,ih,?_⟩
    · apply List.pairwise_of_forall_mem_list
      intro a ha b hb
      exact (masked_score hb).le.trans (masked_score ha).ge
    · intro a ha b hb
      rw [masked_score ha]
      exact (label hb).2.2.trans (Nat.le_succ _)

theorem nd (c : ℕ→ℕ→Bool) (v : ℕ) : ((schedule c v).map SieveStep.prime).Nodup :=
  (decreasing c v).imp (fun h=>ne_of_gt h)

theorem pr {c : ℕ→ℕ→Bool} {v : ℕ} {s : SieveStep} (h : s∈schedule c v) : s.prime.Prime := (label h).1

theorem scored {c : ℕ→ℕ→Bool} {v : ℕ} {s : SieveStep} (h : s∈schedule c v) :
    (s.prime:ℝ)≤(2:ℝ)^((s.score:ℝ)/4) := by
  obtain ⟨p,e,_⟩:=label h
  have pw:=(score_iff p.pos).mp e.le
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 4≠0)).mp
  rw [←Real.rpow_mul_natCast (by norm_num),show (s.score:ℝ)/4*(4:ℕ)=s.score by push_cast;ring,Real.rpow_natCast]
  exact_mod_cast pw

theorem primeSet (c : ℕ→ℕ→Bool) {v : ℕ} (hv : 4<v) :
    ((schedule c v).map SieveStep.prime).toFinset=prefixPrimes v := by
  ext p
  rw [List.mem_toFinset,member,mem_prefix]
  refine and_congr_right fun pr=>?_ 
  rw [score_iff pr.pos]
  constructor
  · exact fun l=>lt_of_le_of_ne l (by intro e;obtain ⟨_,eq⟩:=prime_endpoint pr e;omega)
  · exact le_of_lt

private theorem density_list (ss : List SieveStep) : density (fun s=>(s.prime:ℝ)⁻¹) ss =
    ((ss.map SieveStep.prime).map (fun p : ℕ=>1-(p:ℝ)⁻¹)).prod := by
  induction ss with
  | nil=>rfl
  | cons s ss ih=>simp only [density,List.map_cons,List.prod_cons,ih]

theorem true_density (c : ℕ→ℕ→Bool) {v : ℕ} (hv : 4<v) :
    density (fun s=>(s.prime:ℝ)⁻¹) (schedule c v)=V (prefixPrimes v) := by
  rw [density_list,←List.prod_toFinset _ (nd c v),primeSet c hv,V]

theorem below {c : ℕ→ℕ→Bool} {v : ℕ} {s : SieveStep} (h : s∈schedule c v) :
    (s.prime:ℝ)≤(2:ℝ)^((v:ℝ)/4) := by
  apply (scored h).trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast (label h).2.2

theorem block_set (v : ℕ) : (primes v).toFinset=bucket v := sort_toFinset .. 

theorem density_pos (c : ℕ→ℕ→Bool) (v : ℕ) :
    0<density (fun s=>(s.prime:ℝ)⁻¹) (schedule c v) := by
  rw [density_list,←List.prod_toFinset _ (nd c v)]
  apply V_pos
  intro p hp
  exact (member.mp (List.mem_toFinset.mp hp)).1

private theorem density_append (a b : List SieveStep) (t : SieveStep→ℝ) :
    density t (a++b)=density t a*density t b := by
  induction a with
  | nil=>simp [density]
  | cons s a ih=>simp only [List.cons_append,density,ih,mul_assoc]

theorem next_density (c : ℕ→ℕ→Bool) (v : ℕ) :
    density (fun s=>(s.prime:ℝ)⁻¹) (schedule c (v+1)) =
      V (bucket (v+1))*density (fun s=>(s.prime:ℝ)⁻¹) (schedule c v) := by
  rw [schedule,density_append,density_list,masked_primes,
    ←List.prod_toFinset _ ((primes_descending _).imp (fun h=>ne_of_gt h)),block_set,V]

/-- Induction with exactly the legal lower slots. An empty score bucket
advances the legal level while leaving the prime list unchanged. -/
theorem induct_legal (c : ℕ→ℕ→Bool) (L : ℕ) (H : ℕ→List SieveStep→Bool→ℕ→Prop)
    (base : ∀ b j,j<L→H 0 [] b j)
    (empty : ∀ v,primes (v+1)=[] →
      (∀ b j,j<L→(b=true ∨ v≤j)→H v (schedule c v) b j) →
      ∀ b j,j<L→(b=true ∨ v+1≤j)→H (v+1) (schedule c v) b j)
    (group : ∀ v p ps, primes (v+1)=p::ps →
      (∀ b j,j<L→(b=true ∨ v≤j)→H v (schedule c v) b j) →
      ∀ b j,j<L→(b=true ∨ v+1≤j)→
        H (v+1) (maskedSteps (v+1) (c (v+1)) (p::ps)++schedule c v) b j)
    (v : ℕ) : ∀b j,j<L→(b=true ∨ v≤j)→H v (schedule c v) b j := by
  induction v with
  | zero=>exact fun b j hj _=>base b j hj
  | succ v ih=>
    cases e : primes (v+1) with
    | nil=>simpa only [schedule,e,maskedSteps,List.nil_append] using empty v e ih
    | cons p ps=>simpa only [schedule,e] using group v p ps e ih

end
end LegendreP2.DyadicRosserSchedule
