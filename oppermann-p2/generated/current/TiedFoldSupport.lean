import OppermannP2.Analytic.ScoreSieveCoprime

/-! A nonzero cross-axis fold is supported on products of primes having
an actual Euler-charge tie. The finite Möbius sum can restrict every
factor to this support, before any analytic estimate on the quotient. -/

namespace OppermannP2.ScoreSieveCoprime

open Finset Real EulerScoreLaw ArithmeticFunction

noncomputable section

theorem tied_charge_gap {p q : ℕ} (positive : 0 < p) (order : p < q)
    (same : charge p=charge q) : 2000*(q-p) < q := by
  have pPos : (0:ℝ)<p := by exact_mod_cast positive
  have qPos : (0:ℝ)<q := by exact_mod_cast (positive.trans order)
  have pLog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast positive)
  have cap := Nat.ceil_lt_add_one (div_nonneg pLog (by norm_num : (0:ℝ)≤delta))
  have ceilBound : (charge p:ℝ)<Real.log (p:ℝ)/delta+1 := by
    simpa only [charge,prefixScore,Int.cast_natCast] using cap
  have floorBound := log_le_charge q
  rw [←same] at floorBound
  have quot : Real.log (q:ℝ)/delta < Real.log (p:ℝ)/delta+1 := floorBound.trans_lt ceilBound
  have denom : 0 < delta := by norm_num
  have diff : Real.log (q:ℝ)-Real.log (p:ℝ)<delta := by
    apply (div_lt_one denom).mp
    rw [sub_div]
    linarith only [quot]
  have logarithm := Real.log_le_sub_one_of_pos (div_pos pPos qPos)
  rw [Real.log_div pPos.ne' qPos.ne'] at logarithm
  have rational : ((q:ℝ)-p)/q<delta := by
    rw [sub_div,div_self qPos.ne']
    calc
      _ = -((p:ℝ)/q-1) := by ring
      _ ≤ -(Real.log (p:ℝ)-Real.log (q:ℝ)) := neg_le_neg logarithm
      _ = Real.log (q:ℝ)-Real.log (p:ℝ) := by ring
      _ < delta := diff
  have converted := (div_lt_iff₀ qPos).mp rational
  have bound : (2000:ℝ)*((q:ℝ)-p)<q := by norm_num [delta] at converted ⊢; linarith only [converted]
  have cast : (((2000*(q-p):ℕ)):ℝ)<(q:ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub order.le] using bound
  exact_mod_cast cast

/-- A competing prime is below twice the original prime, which makes the
membership predicate a finite test even when the fold is used globally. -/
def TiedPrime (p : ℕ) : Prop :=
  4001≤p ∧ p.Prime ∧
    ∃ q ∈ range (2*p), q.Prime ∧ 3≤q ∧ q≠p ∧ charge q=charge p

instance (p : ℕ) : Decidable (TiedPrime p) := by unfold TiedPrime; infer_instance

theorem tied_prime_of_split {terminal : ℕ → ℤ} {p : ℕ} (prime : p.Prime) (odd : 3≤p)
    (split : SplitKey terminal (charge p,terminal p)) : TiedPrime p := by
  have large := split_key_large prime odd split
  obtain ⟨a,b,pa,pb,odd_a,odd_b,distinct,ka,kb⟩ := split
  refine ⟨large,prime,?_⟩
  have bound {q : ℕ} (same : charge q=charge p) : q<2*p := by
    by_cases order : p<q
    · have close := tied_charge_gap prime.pos order same.symm
      omega
    · omega
  by_cases eq : p=a
  · have same := congrArg Prod.fst kb
    exact ⟨b,mem_range.mpr (bound same),pb,odd_b,by omega,same⟩
  · have same := congrArg Prod.fst ka
    exact ⟨a,mem_range.mpr (bound same),pa,odd_a,Ne.symm eq,same⟩

def tiedEligible (e : ℕ) : Prop := ∀ p ∈ e.primeFactors, TiedPrime p

instance (e : ℕ) : Decidable (tiedEligible e) := by unfold tiedEligible; infer_instance

theorem common_divisor_tied {terminal : ℕ → ℤ} {m c e : ℕ}
    (keys : CommonKeys terminal m c) (em : e ∣ m) (ec : e ∣ c) : tiedEligible e := by
  intro p support
  obtain ⟨prime,divides,_⟩ := Nat.mem_primeFactors.mp support
  obtain ⟨odd,split⟩ := keys p prime (divides.trans em) (divides.trans ec)
  exact tied_prime_of_split prime odd split

theorem coprime_indicator_on_ties {terminal : ℕ → ℤ} {m c bound : ℕ}
    (positive : 0 < m) (upper : m ≤ bound) (keys : CommonKeys terminal m c) :
    (if m.Coprime c then (1:ℝ) else 0) = ∑ e ∈ (range (bound+1)).filter tiedEligible,
      if e ∣ m ∧ e ∣ c then (moebius e:ℝ) else 0 := by
  have gcdPos := Nat.gcd_pos_of_pos_left c positive
  have inside : (m.gcd c).divisors ⊆ (range (bound+1)).filter tiedEligible := by
    intro e h
    have divides := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp h).1
    have eMax := (Nat.le_of_dvd positive divides.1).trans upper
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le eMax), common_divisor_tied keys divides.1 divides.2⟩
  rw [coprime_indicator m c]
  calc
    _ = ∑ e ∈ (m.gcd c).divisors, if e ∣ m ∧ e ∣ c then (moebius e:ℝ) else 0 := by
      apply sum_congr rfl
      intro e h
      rw [ite_eq_left (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp h).1)]
    _ = _ := sum_subset inside fun e _ outside => by
      apply ite_eq_right
      intro divides
      exact outside (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd divides.1 divides.2,gcdPos.ne'⟩)

/-- The restriction can be applied directly to an existing folded sum,
while retaining its original wheel conditions for use on the quotient. -/
theorem sum_folded_restrict_ties {terminal : ℕ → ℤ} (rows columns : Finset ℕ)
    (bound : ℕ) (f : ℕ → ℕ → ℝ)
    (keys : ∀ m ∈ rows, ∀ c ∈ columns, f m c ≠ 0 → CommonKeys terminal m c) :
    (∑ e ∈ (range (bound+1)).filter eligible, (moebius e:ℝ) *
        ∑ a ∈ dividedAxis rows e, ∑ b ∈ dividedAxis columns e, f (e*a) (e*b)) =
      ∑ e ∈ ((range (bound+1)).filter eligible).filter tiedEligible, (moebius e:ℝ) *
        ∑ a ∈ dividedAxis rows e, ∑ b ∈ dividedAxis columns e, f (e*a) (e*b) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro e inWheel outside
  have pos : 0 < e := by
    rcases (mem_filter.mp inWheel).2 with rfl | ⟨h,_⟩ <;> omega
  have unsupported : ¬ tiedEligible e := fun h => outside (mem_filter.mpr ⟨inWheel,h⟩)
  have allZero : ∀ a ∈ dividedAxis rows e, ∀ b ∈ dividedAxis columns e,
      f (e*a) (e*b) = 0 := by
    intro a ha b hb
    by_contra nz
    have common := keys (e*a) ((mem_dividedAxis pos).mp ha) (e*b) ((mem_dividedAxis pos).mp hb) nz
    exact unsupported (common_divisor_tied common (dvd_mul_right e a) (dvd_mul_right e b))
  have inner : (∑ a ∈ dividedAxis rows e, ∑ b ∈ dividedAxis columns e, f (e*a) (e*b)) = 0 := by
    apply sum_eq_zero
    intro a ha
    exact sum_eq_zero (allZero a ha)
  rw [inner,mul_zero]

#print axioms tied_charge_gap
#print axioms coprime_indicator_on_ties
#print axioms sum_folded_restrict_ties

end
end OppermannP2.ScoreSieveCoprime
