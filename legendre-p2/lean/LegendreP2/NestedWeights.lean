module

public import LegendreP2.NestedGeometry
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.BigOperators.Ring.List

@[expose] public section

namespace LegendreP2.NestedWeights
open scoped Classical
noncomputable section

variable {σ : Type*}

/-- Only selected primes advance the state and alternate the tested parity. -/
def accepted (next : σ → ℕ → σ) (test : σ → ℕ → Prop) (s : σ) (checked : Bool) : List ℕ → Prop
  | [] => True
  | p::xs => (checked=true → test s p) ∧ accepted next test (next s p) (!checked) xs

def coefficient (next : σ → ℕ → σ) (test : σ → ℕ → Prop)
    (t : ℕ → ℝ) (s : σ) (b : Bool) (xs : List ℕ) : ℝ :=
  if accepted next test s b xs then (xs.map fun p => -t p).prod else 0

def total (next : σ → ℕ → σ) (test : σ → ℕ → Prop)
    (t : ℕ → ℝ) (s : σ) (b : Bool) (ps : List ℕ) :=
  (ps.sublists'.map (coefficient next test t s b)).sum

theorem cons_eq (next : σ → ℕ → σ) (test : σ → ℕ → Prop)
    (t : ℕ → ℝ) (s : σ) (b : Bool) (p : ℕ) (ps : List ℕ) :
    total next test t s b (p::ps) = total next test t s b ps -
      (if b=true → test s p then t p * total next test t (next s p) (!b) ps else 0) := by
  dsimp only [total]
  rw [List.sublists'_cons,List.map_append,List.sum_append,List.map_map]
  by_cases h : b=true → test s p
  · rw [if_pos h]
    have e : coefficient next test t s b ∘ List.cons p =
        (fun xs => -(t p) * coefficient next test t (next s p) (!b) xs) := by
      funext xs
      by_cases h' : accepted next test (next s p) (!b) xs
      · simp only [Function.comp_apply,coefficient,if_pos h',accepted,if_pos (And.intro h h'),List.map_cons,List.prod_cons]
      · have hh : ¬ ((b=true → test s p) ∧ accepted next test (next s p) (!b) xs) := fun hh => h' hh.2
        simp only [Function.comp_apply,coefficient,accepted,if_neg h',mul_zero]
        exact if_neg hh
    rw [e,List.sum_map_mul_left]; ring
  · rw [if_neg h]
    have e : coefficient next test t s b ∘ List.cons p = (fun _ => (0:ℝ)) := by
      funext xs; simp [coefficient,accepted,h]
    simp [e]

/-- Both parities bound the complete inclusion–exclusion product. This
applies equally to divisor indicators and to independent reciprocal weights. -/
theorem brackets (next : σ → ℕ → σ) (test : σ → ℕ → Prop) (t : ℕ → ℝ)
    (s : σ) (ps : List ℕ) (ht : ∀ p∈ps, 0≤t p ∧ t p≤1) :
    total next test t s false ps ≤ (ps.map (fun p => 1-t p)).prod ∧
      (ps.map (fun p => 1-t p)).prod ≤ total next test t s true ps := by
  induction ps generalizing s with
  | nil => simp [total,coefficient,accepted]
  | cons p ps ih =>
    have ht' : ∀ q∈ps, 0≤t q ∧ t q≤1 := fun q h => ht q (List.mem_cons_of_mem _ h)
    obtain ⟨l,u⟩ := ih s ht'
    obtain ⟨l',u'⟩ := ih (next s p) ht'
    obtain ⟨pos,bound⟩ := ht p List.mem_cons_self
    have vel : 0 ≤ (ps.map (fun q => 1-t q)).prod :=
      List.prod_nonneg (fun x hx => by
        obtain ⟨q,h,rfl⟩ := List.mem_map.mp hx
        exact sub_nonneg.mpr (ht' q h).2)
    simp only [cons_eq,List.map_cons,List.prod_cons,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,false_implies,if_true,true_implies]
    constructor
    · linarith only [l,mul_le_mul_of_nonneg_left u' pos]
    · split_ifs
      · linarith only [u,mul_le_mul_of_nonneg_left l' pos]
      · linarith only [u,mul_nonneg pos vel]

/-- Exact compatibility with the large-prime Rosser modulus support. -/
theorem large_support (D : ℝ) (P : ℕ) (b : Bool) (xs : List ℕ) :
    accepted (· * ·) (fun a p => (a:ℝ)*p^3 < D) P b xs ↔ NestedGeometry.supported D P b xs := by
  induction xs generalizing P b with
  | nil => rfl
  | cons p ps ih => exact and_congr_right (fun _ => ih (P*p) (!b))

def score (p : ℕ) := (p^4-1).size
def smallNext (S p : ℕ) := S+score p
def smallTest (S p : ℕ) := S+2*score p < 433

/-- Any selected prefix from strictly descending primes below the cutoff
has final score below 433, including an unchecked last layer. -/
theorem small_support {xs : List ℕ} (ord : xs.Pairwise (· ≥ ·)) {S : ℕ} {b : Bool} (s0 : S<433)
    (first : ∀ p ts, xs=p::ts → b=false → S+score p<433)
    (h : accepted smallNext smallTest S b xs) : S + (xs.map score).sum < 433 := by
  induction xs generalizing S b with
  | nil => simpa using s0
  | cons p ps ih =>
    obtain ⟨hc,tail⟩ := h
    have pair := List.pairwise_cons.mp ord
    have admiss : S+score p<433 := by
      cases b
      · exact first p ps rfl rfl
      · have v := hc rfl; unfold smallTest at v; omega
    have next (q : ℕ) (qs : List ℕ) (hq : ps=q::qs) (hb : (!b)=false) : S+score p+score q<433 := by
      have qp := pair.1 q (by simp [hq])
      have mono : score q≤score p := Nat.size_le_size (Nat.sub_le_sub_right (Nat.pow_le_pow_left qp 4) 1)
      have tr := hc (by cases b <;> simp_all)
      unfold smallTest at tr; omega
    have res := ih pair.2 (S:=S+score p) (b:=!b) admiss next tail
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using res

def divides (m p : ℕ) : ℝ := if p ∣ m then 1 else 0

private theorem clean (ps : List ℕ) (m : ℕ) :
    (ps.map (fun p => 1-divides m p)).prod = if ∀ p∈ps, ¬p ∣ m then 1 else 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.prod_cons,ih,List.forall_mem_cons]
    by_cases h : p ∣ m <;> simp [divides,h]

/-- The combined weights in the nested chapter enclose the actual
    indicator that none of the listed small and ordinary primes divides m. -/
theorem combined (small ordinary : List ℕ) (m : ℕ) (D : ℝ) :
    let U := total smallNext smallTest (divides m) 0 true small
    let Ulo := total smallNext smallTest (divides m) 0 false small
    let W := total (· * ·) (fun (P q : ℕ) => (P:ℝ)*q^3<D) (divides m) 1 true ordinary
    let Wlo := total (· * ·) (fun (P q : ℕ) => (P:ℝ)*q^3<D) (divides m) 1 false ordinary
    let I : ℝ := if ∀ p∈small++ordinary, ¬p ∣ m then 1 else 0
    U*Wlo-(U-Ulo)*W ≤ I ∧ I ≤ U*W := by
  dsimp only
  let d := divides m
  have one (p : ℕ) : 0 ≤ d p ∧ d p ≤ 1 := by dsimp [d,divides]; split <;> norm_num
  have s := brackets smallNext smallTest d 0 small (fun p _ => one p)
  have t := brackets (· * ·) (fun (P q : ℕ) => (P:ℝ)*q^3<D) d 1 ordinary (fun p _ => one p)
  let prod (xs : List ℕ) := (xs.map (fun p => 1-d p)).prod
  have zero (xs : List ℕ) : 0≤prod xs := List.prod_nonneg (fun x h => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp h; exact sub_nonneg.mpr (one p).2)
  have eqn : (if ∀ p∈small++ordinary, ¬p ∣ m then (1:ℝ) else 0)=prod small*prod ordinary := by
    rw [←clean,List.map_append,List.prod_append]
  rw [eqn]
  have pu := (zero small).trans s.2
  have gap := sub_nonneg.mpr (s.1.trans s.2)
  constructor
  · exact (sub_le_sub (mul_le_mul_of_nonneg_left t.1 pu) (mul_le_mul_of_nonneg_left t.2 gap)).trans
      (by linarith only [mul_le_mul_of_nonneg_right s.1 (zero ordinary)])
  · exact (mul_le_mul_of_nonneg_right s.2 (zero ordinary)).trans (mul_le_mul_of_nonneg_left t.2 pu)

private theorem prod_score (xs : List ℕ) : xs.prod^4 ≤ 2^(xs.map score).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have h := Nat.lt_size_self (p^4-1)
    have bound : p^4≤2^(score p) := by unfold score; omega
    simpa only [List.prod_cons,mul_pow,List.map_cons,List.sum_cons,pow_add] using Nat.mul_le_mul bound ih

set_option exponentiation.threshold 1024 in
/-- The admissibility condition controls the actual pre-sieve modulus e in
every nonzero term, including an unchecked last prime. -/
theorem modulus_bound {X : ℝ} (hx : 0<X) (hl : 8900 ≤ Real.log X) {xs : List ℕ}
    (ord : xs.Pairwise (· ≥ ·)) (pr : ∀ p∈xs, p.Prime ∧ (p:ℝ)<Real.exp 15)
    (b : Bool) (ok : accepted smallNext smallTest 0 b xs) : (xs.prod:ℝ) ≤ X^(0.009:ℝ) := by
  have lim (p : ℕ) (hp : p∈xs) : score p < 433 := by
    have ep : Real.exp 15 ≤ (2:ℝ)^30 := by
      rw [show (15:ℝ)=(15:ℕ)*1 by norm_num,Real.exp_nat_mul,show (30:ℕ)=2*15 by decide,pow_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    have pl : p≤2^30 := by exact_mod_cast ((pr p hp).2.trans_le ep).le
    have p4 := Nat.pow_le_pow_left pl 4
    have u : p^4 - 1 < 2^432 := by norm_num at p4 ⊢; omega
    exact Nat.lt_succ_of_le (Nat.size_le.mpr u)
  have s := small_support ord (S:=0) (by decide) (fun p ps h _ => by simpa using lim p (by simp [h])) ok
  have npos : 0 < xs.prod := List.prod_pos (fun p hp => (pr p hp).1.pos)
  have rp : (0:ℝ)<xs.prod := by exact_mod_cast npos
  have four : ((xs.prod:ℝ))^4 ≤ (2:ℝ)^433 := by
    exact_mod_cast (prod_score xs).trans (Nat.pow_le_pow_right (by decide) (by omega : (xs.map score).sum≤433))
  have logbound := Real.log_le_log (pow_pos rp 4) four
  rw [Real.log_pow,Real.log_pow] at logbound
  have two : Real.log 2 < 0.7 := by linarith only [Real.log_two_lt_d9]
  rw [Real.rpow_def_of_pos hx,←Real.log_le_iff_le_exp rp]
  norm_num only [Nat.cast_ofNat] at logbound
  linarith only [hl,two,logbound]

end
end LegendreP2.NestedWeights
