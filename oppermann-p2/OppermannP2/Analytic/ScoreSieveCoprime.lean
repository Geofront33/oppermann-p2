import OppermannP2.Analytic.EulerScoreLaw
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! The cross-axis Möbius fold and the arithmetic support of tied score bins. -/

namespace OppermannP2.ScoreSieveCoprime

open Finset Real EulerScoreLaw ArithmeticFunction
open scoped BigOperators

noncomputable section

/-- Two distinct odd primes can share a prefix score only above the wheel cutoff. -/
theorem tied_charge_large {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p3 : 3 ≤ p) (q3 : 3 ≤ q)
    (ne : p ≠ q) (same : charge p = charge q) : 4001 ≤ p := by
  have lower {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (a3 : 3 ≤ a) (b3 : 3 ≤ b)
      (ab : a < b) (tied : charge a = charge b) : 3999 ≤ a := by
    have amod := ha.eq_two_or_odd.resolve_left (by omega)
    have bmod := hb.eq_two_or_odd.resolve_left (by omega)
    have spacing : a+2 ≤ b := by omega
    have ap : (0:ℝ)<a := by exact_mod_cast ha.pos
    have bp : (0:ℝ)<b := by exact_mod_cast hb.pos
    have dx : 0 < (2:ℝ)/a := div_pos (by norm_num) ap
    have hpfx := log_le_charge b
    have logPos : 0 ≤ log (a:ℝ) := log_nonneg (by exact_mod_cast ha.one_lt.le)
    have ceilBound := Nat.ceil_lt_add_one (div_nonneg logPos
      (by norm_num : (0:ℝ)≤delta))
    have ceilBound' : (charge a:ℝ) < log (a:ℝ)/delta+1 := by
      simpa only [charge,prefixScore,Int.cast_natCast] using ceilBound
    rw [←tied] at hpfx
    have diff : log (b:ℝ)-log (a:ℝ) < delta := by
      have quot := hpfx.trans_lt ceilBound'
      have eq : (log (b:ℝ)-log (a:ℝ))/delta = log (b:ℝ)/delta-log (a:ℝ)/delta := sub_div ..
      rw [←div_lt_one (by norm_num : (0:ℝ)<delta),eq]
      linarith only [quot]
    have step : log (1+(2:ℝ)/a) ≤ log (b:ℝ)-log (a:ℝ) := by
      rw [←log_div bp.ne' ap.ne']
      apply log_le_log (by positivity)
      have eq : 1+(2:ℝ)/a = ((a:ℝ)+2)/a := by rw [add_div,div_self ap.ne']
      rw [eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast spacing) ap.le
    have lowerLog := lt_log_one_add_of_pos dx
    have lowerEq : 2*((2:ℝ)/a)/((2:ℝ)/a+2) = 2/((a:ℝ)+1) := by
      field_simp
      ring
    rw [lowerEq] at lowerLog
    have small := lowerLog.trans (step.trans_lt diff)
    have finish := (div_lt_iff₀ (by positivity : (0:ℝ)<(a:ℝ)+1)).mp small
    have a3999 : (3999:ℝ) < a+1 := by norm_num [delta] at finish ⊢; linarith only [finish]
    have natOrder : 3999 < a+1 := by exact_mod_cast a3999
    omega
  have p3999 : 3999 ≤ p := by
    rcases lt_or_gt_of_ne ne with pq | qp
    · exact lower hp hq p3 q3 pq same
    · exact (lower hq hp q3 p3 qp same.symm).trans qp.le
  by_contra! small
  have cases : p=3999 ∨ p=4000 := by omega
  rcases cases with rfl | rfl <;> norm_num at hp

/-- A key eligible for a split occurs at two distinct odd primes. The terminal coordinate
can be any assignment, including one of the positive-mass laws. -/
def SplitKey (terminal : ℕ → ℤ) (key : ℤ × ℤ) : Prop :=
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 3 ≤ a ∧ 3 ≤ b ∧ a ≠ b ∧
    (charge a,terminal a) = key ∧ (charge b,terminal b) = key

theorem split_key_large {terminal : ℕ → ℤ} {p : ℕ} (hp : p.Prime) (p3 : 3 ≤ p)
    (split : SplitKey terminal (charge p,terminal p)) : 4001 ≤ p := by
  obtain ⟨a,b,ha,hb,a3,b3,ne,ak,bk⟩ := split
  by_cases eq : p=a
  · subst p
    exact tied_charge_large ha hb a3 b3 ne (congrArg Prod.fst bk).symm
  · exact tied_charge_large hp ha p3 a3 eq (congrArg Prod.fst ak).symm

/-- Every prime in a common divisor must be in a split key on the two axes. -/
def CommonKeys (terminal : ℕ → ℤ) (m c : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p ∣ c → 3 ≤ p ∧ SplitKey terminal (charge p,terminal p)

/-- A strict order comparison already excludes overlap in the one
prime band shared by the putative row and column. -/
theorem coprime_of_strict_seam {κ : Type*} [Preorder κ] {m c : ℕ}
    (band : Set ℕ) (key : ℕ → κ) (rowBottom columnTop : κ)
    (overlap : ∀ p, p.Prime → p ∣ m → p ∣ c → p ∈ band)
    (rowBound : ∀ p, p.Prime → p ∣ m → p ∈ band → rowBottom ≤ key p)
    (columnBound : ∀ p, p.Prime → p ∣ c → p ∈ band → key p ≤ columnTop)
    (strict : columnTop < rowBottom) : m.Coprime c := by
  apply Nat.coprime_of_dvd
  intro p hp hm hc
  have inside := overlap p hp hm hc
  exact strict.not_ge ((rowBound p hp hm inside).trans (columnBound p hp hc inside))

/-- On an equal endpoint, any common prime has exactly the shared key.
Thus the strict and tied terms have different coprimality costs. -/
theorem common_prime_at_tied_seam {κ : Type*} [PartialOrder κ] {m c : ℕ}
    (band : Set ℕ) (key : ℕ → κ) (edge : κ)
    (overlap : ∀ p, p.Prime → p ∣ m → p ∣ c → p ∈ band)
    (rowBound : ∀ p, p.Prime → p ∣ m → p ∈ band → edge ≤ key p)
    (columnBound : ∀ p, p.Prime → p ∣ c → p ∈ band → key p ≤ edge)
    {p : ℕ} (hp : p.Prime) (hm : p ∣ m) (hc : p ∣ c) : key p = edge := by
  have inside := overlap p hp hm hc
  exact le_antisymm (columnBound p hp hc inside) (rowBound p hp hm inside)

theorem split_key_of_disjoint_axes {terminal : ℕ → ℤ} {rows columns : Finset ℕ} {p q : ℕ}
    (disjoint : Disjoint rows columns) (inRows : p ∈ rows) (inColumns : q ∈ columns)
    (hp : p.Prime) (hq : q.Prime) (p3 : 3 ≤ p) (q3 : 3 ≤ q)
    (shared : (charge q,terminal q) = (charge p,terminal p)) :
    SplitKey terminal (charge p,terminal p) := by
  have ne : p≠q := fun eq => Finset.disjoint_left.mp disjoint inRows (eq ▸ inColumns)
  exact ⟨p,q,hp,hq,p3,q3,ne,rfl,shared⟩

theorem common_keys_of_axes {terminal : ℕ → ℤ} {rows columns : Finset ℕ}
    (rowPrimes : ∀ p ∈ rows, p.Prime ∧ 3 ≤ p) (columnPrimes : ∀ q ∈ columns, q.Prime)
    (shared : ∀ p ∈ rows, p ∈ columns → SplitKey terminal (charge p,terminal p)) :
    CommonKeys terminal (∏ p ∈ rows, p) (∏ q ∈ columns, q) := by
  intro p hp pr pc
  obtain ⟨a,ar,pa⟩ := (hp.prime.dvd_finsetProd_iff id).mp pr
  obtain ⟨b,bc,pb⟩ := (hp.prime.dvd_finsetProd_iff id).mp pc
  have inRows : p ∈ rows := (Nat.prime_dvd_prime_iff_eq hp (rowPrimes a ar).1).mp pa ▸ ar
  have inColumns : p ∈ columns := (Nat.prime_dvd_prime_iff_eq hp (columnPrimes b bc)).mp pb ▸ bc
  exact ⟨(rowPrimes p inRows).2,shared p inRows inColumns⟩

/-- The outside mark does not contribute to the common-divisor expansion. -/
theorem common_keys_of_marked_axes {terminal : ℕ → ℤ} {rows columns : Finset ℕ} {mark : ℕ}
    (rowPrimes : ∀ p ∈ rows, p.Prime ∧ 3 ≤ p) (columnPrimes : ∀ q ∈ columns, q.Prime)
    (outside : mark = 1 ∨ mark.Prime ∧ mark ∉ rows)
    (shared : ∀ p ∈ rows, p ∈ columns → SplitKey terminal (charge p,terminal p)) :
    CommonKeys terminal (∏ p ∈ rows, p) (mark*(∏ q ∈ columns, q)) := by
  intro p hp pr pc
  have columnOnly : p ∣ ∏ q ∈ columns, q := by
    apply (hp.dvd_mul.mp pc).resolve_left
    intro dvd
    rcases outside with rfl | ⟨prime,absent⟩
    · exact hp.not_dvd_one dvd
    · obtain ⟨a,ar,pa⟩ := (hp.prime.dvd_finsetProd_iff id).mp pr
      have same := (Nat.prime_dvd_prime_iff_eq hp prime).mp dvd
      have inRows : p ∈ rows := (Nat.prime_dvd_prime_iff_eq hp (rowPrimes a ar).1).mp pa ▸ ar
      exact absent (same ▸ inRows)
  exact common_keys_of_axes rowPrimes columnPrimes shared p hp pr columnOnly

theorem common_divisor_support {terminal : ℕ → ℤ} {m c e : ℕ}
    (keys : CommonKeys terminal m c) (em : e ∣ m) (ec : e ∣ c) (nontrivial : 1 < e) :
    4001 ≤ e ∧ e.Coprime 210 := by
  have large (p : ℕ) (hp : p.Prime) (pe : p ∣ e) : 4001 ≤ p := by
    obtain ⟨p3,split⟩ := keys p hp (pe.trans em) (pe.trans ec)
    exact split_key_large hp p3 split
  have limit : 4001 ≤ e :=
    (large e.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd e)).trans (Nat.minFac_le (by omega))
  refine ⟨limit,Nat.coprime_of_dvd fun p pp pd common => ?_⟩
  exact (show 4001 ≤ p from large p pp pd).not_gt ((Nat.le_of_dvd (by decide) common).trans_lt (by decide))

/-- The finite Möbius expansion of the cross-axis coprimality indicator. -/
theorem coprime_indicator (m c : ℕ) :
    (if m.Coprime c then (1:ℝ) else 0) = ∑ e ∈ (m.gcd c).divisors, (moebius e:ℝ) := by
  have sum := coe_mul_zeta_apply (f:=(moebius:ArithmeticFunction ℝ)) (x:=m.gcd c)
  rw [coe_moebius_mul_coe_zeta,one_apply] at sum
  simpa only [Nat.coprime_iff_gcd_eq_one,intCoe_apply] using sum

/-- On admissible axes every nontrivial term belongs to the same 210 wheel. -/
def eligible (e : ℕ) : Prop := e=1 ∨ (4001 ≤ e ∧ e.Coprime 210)

instance (e : ℕ) : Decidable (eligible e) := by unfold eligible; infer_instance

theorem coprime_indicator_on_range {terminal : ℕ → ℤ} {m c bound : ℕ}
    (hm : 0 < m) (upper : m ≤ bound) (keys : CommonKeys terminal m c) :
    (if m.Coprime c then (1:ℝ) else 0) = ∑ e ∈ (range (bound+1)).filter eligible,
      if e ∣ m ∧ e ∣ c then (moebius e:ℝ) else 0 := by
  have gcdPos := Nat.gcd_pos_of_pos_left c hm
  have inside : (m.gcd c).divisors ⊆ (range (bound+1)).filter eligible := by
    intro e he
    have d := (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp he).1)
    have ePos := Nat.pos_of_dvd_of_pos d.1 hm
    have eMax := (Nat.le_of_dvd hm d.1).trans upper
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rcases Nat.eq_or_lt_of_le ePos with eq | bigger
    · exact Or.inl eq.symm
    · exact Or.inr (common_divisor_support keys d.1 d.2 bigger)
  rw [coprime_indicator m c]
  calc
    _ = ∑ e ∈ (m.gcd c).divisors, if e ∣ m ∧ e ∣ c then (moebius e:ℝ) else 0 := by
      apply sum_congr rfl
      intro e he
      rw [ite_eq_left (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp he).1)]
    _ = _ := sum_subset inside fun e _ he => by
      apply ite_eq_right
      intro hd
      exact he (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd.1 hd.2,gcdPos.ne'⟩)

/-- Quotient coordinates on the part of an axis divisible by the folding divisor. -/
def dividedAxis (rows : Finset ℕ) (e : ℕ) : Finset ℕ :=
  (rows.filter fun m => e ∣ m).image fun m => m/e

theorem mem_dividedAxis {rows : Finset ℕ} {e a : ℕ} (he : 0 < e) :
    a ∈ dividedAxis rows e ↔ e*a ∈ rows := by
  constructor
  · intro mem
    obtain ⟨m,h,eq⟩ := mem_image.mp mem
    obtain ⟨inRows,dvd⟩ := mem_filter.mp h
    rwa [←eq,Nat.mul_comm e,Nat.div_mul_cancel dvd]
  · intro mem
    refine mem_image.mpr ⟨e*a,mem_filter.mpr ⟨mem,dvd_mul_right e a⟩,?_⟩
    rw [Nat.mul_comm,Nat.mul_div_cancel _ he]

theorem sum_dividedAxis (rows : Finset ℕ) {e : ℕ} (f : ℕ → ℝ) :
    (∑ a ∈ dividedAxis rows e, f (e*a)) = ∑ m ∈ rows.filter (fun m => e ∣ m), f m := by
  unfold dividedAxis
  rw [sum_image]
  · apply sum_congr rfl
    intro m hm
    rw [Nat.mul_comm e,Nat.div_mul_cancel (mem_filter.mp hm).2]
  · intro a ha b hb eq
    calc
      a = (a/e)*e := (Nat.div_mul_cancel (mem_filter.mp ha).2).symm
      _ = (b/e)*e := congrArg (·*e) eq
      _ = b := Nat.div_mul_cancel (mem_filter.mp hb).2

/-- The overlap indicator expands over the finite wheel and the multiples on each
axis are reindexed by their two quotient coordinates. -/
theorem sum_folded {terminal : ℕ → ℤ} (rows columns : Finset ℕ) (bound : ℕ)
    (rowBounds : ∀ m ∈ rows, 0 < m ∧ m ≤ bound) (f : ℕ → ℕ → ℝ)
    (keys : ∀ m ∈ rows, ∀ c ∈ columns, f m c ≠ 0 → CommonKeys terminal m c) :
    (∑ m ∈ rows, ∑ c ∈ columns, if m.Coprime c then f m c else 0) =
      ∑ e ∈ (range (bound+1)).filter eligible, (moebius e:ℝ) *
        ∑ a ∈ dividedAxis rows e, ∑ b ∈ dividedAxis columns e, f (e*a) (e*b) := by
  let wheel := (range (bound+1)).filter eligible
  have expand : (∑ m ∈ rows, ∑ c ∈ columns, if m.Coprime c then f m c else 0) =
      ∑ m ∈ rows, ∑ c ∈ columns, ∑ e ∈ wheel,
        if e ∣ m ∧ e ∣ c then (moebius e:ℝ)*f m c else 0 := by
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro c hc
    by_cases zero : f m c=0
    · simp [zero]
    · have counted := coprime_indicator_on_range (rowBounds m hm).1 (rowBounds m hm).2 (keys m hm c hc zero)
      calc
        _ = (if m.Coprime c then (1:ℝ) else 0)*f m c := by split_ifs <;> simp
        _ = _ := by rw [counted, sum_mul]; simp only [ite_mul,zero_mul,wheel]
  rw [expand]
  rw [sum_comm (s:=rows) (t:=columns)]
  simp_rw [sum_comm (s:=rows) (t:=wheel)]
  rw [sum_comm (s:=columns) (t:=wheel)]
  apply sum_congr rfl
  intro e _
  rw [sum_comm (s:=columns) (t:=rows)]
  rw [sum_dividedAxis rows (e:=e) (fun m => ∑ b ∈ dividedAxis columns e, f m (e*b))]
  simp_rw [sum_dividedAxis columns (e:=e) (f := f _)]
  rw [mul_sum]
  simp only [sum_filter]
  apply sum_congr rfl
  intro m hm
  by_cases a : e ∣ m
  · simp [a, mul_sum, mul_ite]
  · simp [a]

#print axioms tied_charge_large
#print axioms common_divisor_support
#print axioms common_keys_of_marked_axes
#print axioms coprime_indicator_on_range
#print axioms sum_folded

end
end OppermannP2.ScoreSieveCoprime
