import OppermannP2.Basic
import AdaptivePrimeWindow

namespace OppermannP2.AdaptiveInitial

open LegendreP2.FiniteCheck

private def smallPrime (p : ℕ) : Bool :=
  if p ≤ 512 then decide p.Prime
  else decide (2 ≤ p ∧ p < 513 ^ 2 ∧ p.Coprime (Nat.factorial 512))

private theorem smallPrime_sound {p : ℕ} (hp : smallPrime p = true) : p.Prime := by
  unfold smallPrime at hp
  split at hp
  · exact of_decide_eq_true hp
  obtain ⟨p2, hb, hc⟩ := of_decide_eq_true hp
  refine Nat.prime_def_le_sqrt.mpr ⟨p2, ?_⟩
  intro d hd hs hdvd
  have ds : d ≤ 512 := hs.trans (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hb))
  have divides := Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega) ds)
  rw [show p.gcd (Nat.factorial 512) = 1 from hc] at divides
  have := Nat.dvd_one.mp divides
  omega

private def searchPrime (left right : ℕ) : Bool :=
  (List.range (right - left - 1)).any fun j => smallPrime (left + 1 + j)

private theorem searchPrime_sound {left right : ℕ} (h : searchPrime left right = true) :
    ∃ m : ℕ, left < m ∧ m < right ∧ IsP2 m := by
  rcases List.any_eq_true.mp h with ⟨j, hj, hp⟩
  have hj' := List.mem_range.mp hj
  exact ⟨left + 1 + j, by omega, by omega, Or.inl (smallPrime_sound hp)⟩

private def smallCheck (n : ℕ) : Bool :=
  n < 2 || (searchPrime (n ^ 2) (n * (n + 1)) &&
     searchPrime (n * (n + 1)) ((n + 1) ^ 2))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem small_table : (List.range 513).all smallCheck = true := by decide +kernel

theorem through512 {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 512) : HoldsAt n := by
  have check := List.all_eq_true.mp small_table n (List.mem_range.mpr (by omega))
  have both : (searchPrime (n ^ 2) (n * (n + 1)) &&
      searchPrime (n * (n + 1)) ((n + 1) ^ 2)) = true := by
    simpa [smallCheck, show ¬ n < 2 by omega] using check
  exact ⟨searchPrime_sound (Bool.and_eq_true_iff.mp both).1,
    searchPrime_sound (Bool.and_eq_true_iff.mp both).2⟩

/-- The input prime window needs to contain the quotient of the left endpoint only. -/
theorem witness_of_primeWindow {x w p a b gap : ℕ} (hp : p.Prime)
    (hw : PrimeWindow a b gap) (hlo : a ≤ x / p) (hhi : x / p < b)
    (hwidth : gap * p < w) :
    ∃ q : ℕ, q.Prime ∧ x < q * p ∧ q * p < x + w := by
  obtain ⟨q, hq, hl, hu⟩ := hw (x / p) hlo hhi
  refine ⟨q, hq, (Nat.div_lt_iff_lt_mul hp.pos).mp hl, ?_⟩
  calc
    q * p ≤ (x / p + gap) * p := Nat.mul_le_mul_right p hu
    _ = (x / p) * p + gap * p := Nat.add_mul ..
    _ ≤ x + gap * p := Nat.add_le_add_right (Nat.div_mul_le_self ..) _
    _ < x + w := Nat.add_lt_add_left hwidth _

private theorem of_half_witnesses {n : ℕ}
    (h : ∀ x : ℕ, n ^ 2 ≤ x → x ≤ (n + 1) ^ 2 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ x < q * p ∧ q * p < x + n) :
    HoldsAt n := by
  obtain ⟨p, q, hp, hq, hll, hlu⟩ := h (n ^ 2) le_rfl
    (Nat.pow_le_pow_left (Nat.le_succ n) 2)
  obtain ⟨r, s, hr, hs, hrl, hru⟩ := h (n * (n + 1)) (nested_endpoints n).1
    (nested_endpoints n).2.le
  have middle : n ^ 2 + n = n * (n + 1) := by ring
  have last : n * (n + 1) + n < (n + 1) ^ 2 := by
    rw [show (n + 1) ^ 2 = n * (n + 1) + n + 1 by ring]
    exact Nat.lt_succ_self _
  exact ⟨⟨q * p, hll, middle ▸ hlu, Or.inr
    ⟨q, p, hq, hp, factors_ne_of_between_squares hll
      (hlu.trans (middle.symm ▸ (nested_endpoints n).2)), rfl⟩⟩,
    ⟨s * r, hrl, hru.trans last, Or.inr
      ⟨s, r, hs, hr, factors_ne_of_between_squares
        ((nested_endpoints n).1.trans_lt hrl) (hru.trans last), rfl⟩⟩⟩

private theorem fixed_band {lo hi p cap gap : ℕ} (prime : p.Prime)
    (window : PrimeWindow 0 cap gap) (wide : gap * p < lo)
    (below : (hi + 1) ^ 2 < cap * p) {n : ℕ} (hn : lo ≤ n) (hu : n ≤ hi) :
    HoldsAt n := by
  apply of_half_witnesses
  intro x _ hx
  have least : x / p < cap := (Nat.div_lt_iff_lt_mul prime.pos).mpr <|
    hx.trans_lt ((Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) 2).trans_lt below)
  obtain ⟨q, hq, hl, hlt⟩ := witness_of_primeWindow prime window (Nat.zero_le _) least
    (wide.trans_le hn)
  exact ⟨p, q, prime, hq, hl, hlt⟩


private theorem quadratic_slack_int {B D c lo hi n : ℤ}
    (positive : 0 ≤ D) (low : lo ≤ n) (high : n ≤ hi)
    (beginFits : D*((lo+1)^2+c*B) < B*lo)
    (endFits : D*((hi+1)^2+c*B) < B*hi) :
    D*((n+1)^2+c*B) < B*n := by
  by_cases same : n = hi
  · exact same.symm ▸ endFits
  have notLast : n < hi := lt_of_le_of_ne high same
  have wide : 0 < hi-lo := by omega
  have beginTerm : 0 < (hi-n)*(B*lo-D*((lo+1)^2+c*B)) :=
    mul_pos (sub_pos.mpr notLast) (sub_pos.mpr beginFits)
  have endTerm : 0 ≤ (n-lo)*(B*hi-D*((hi+1)^2+c*B)) :=
    mul_nonneg (sub_nonneg.mpr low) (sub_pos.mpr endFits).le
  have curveTerm : 0 ≤ D*(hi-lo)*(n-lo)*(hi-n) :=
    mul_nonneg (mul_nonneg (mul_nonneg positive wide.le) (sub_nonneg.mpr low))
      (sub_pos.mpr notLast).le
  have slack : 0 < (hi-lo)*(B*n-D*((n+1)^2+c*B)) := calc
    0 < (hi-n)*(B*lo-D*((lo+1)^2+c*B))+
        (n-lo)*(B*hi-D*((hi+1)^2+c*B))+D*(hi-lo)*(n-lo)*(hi-n) :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg beginTerm endTerm) curveTerm
    _ = _ := by ring
  exact sub_pos.mp ((mul_pos_iff_of_pos_left wide).mp slack)

/-- Each first prime is chosen using the same quotient threshold.
For nonzero quotients the bound on the first prime only needs the two
endpoints of the quadratic slack function. -/
theorem of_adaptive_windows {lo hi startup cap gap firstCap step : ℕ}
    (firstPrimes : PrimeWindow 0 firstCap step)
    (secondPrimes : PrimeWindow 0 cap gap)
    (capPos : 0 < cap)
    (capFits : (hi+1)^2 < firstCap*cap)
    (shortFits : lo^2 < cap)
    (firstFits : gap*2 < startup)
    (beginFits : gap*((lo+1)^2+step*cap) < cap*lo)
    (endFits : gap*((hi+1)^2+step*cap) < cap*hi)
    {n : ℕ} (start : startup ≤ n) (high : n ≤ hi) : HoldsAt n := by
  apply of_half_witnesses
  intro x _ xhi
  have choose : ∃ p : ℕ, p.Prime ∧ x/p < cap ∧ gap*p < n := by
    by_cases fits : x < cap
    · exact ⟨2, Nat.prime_two, (Nat.div_le_self ..).trans_lt fits, firstFits.trans_le start⟩
    have low : lo ≤ n := by
      by_contra! small
      exact fits ((xhi.trans (Nat.pow_le_pow_left small 2)).trans_lt shortFits)
    have xLimit := xhi.trans (Nat.pow_le_pow_left (Nat.succ_le_succ high) 2)
    have available := (Nat.div_lt_iff_lt_mul capPos).mpr (xLimit.trans_lt capFits)
    obtain ⟨p, hp, pLarge, pSmall⟩ := firstPrimes (x/cap) (Nat.zero_le _) available
    have quotientFits : x/p < cap := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul capPos).mp pLarge)
    have slackInt : (gap:ℤ)*(((n:ℤ)+1)^2+(step:ℤ)*cap) < (cap:ℤ)*n :=
      quadratic_slack_int (lo:=(lo:ℤ)) (hi:=(hi:ℤ)) (c:=(step:ℤ)) (Int.natCast_nonneg gap)
        (by exact_mod_cast low) (by exact_mod_cast high) (by exact_mod_cast beginFits)
        (by exact_mod_cast endFits)
    have slack : gap*((n+1)^2+step*cap) < cap*n := by exact_mod_cast slackInt
    have enough : (gap*p)*cap < n*cap := calc
      (gap*p)*cap ≤ (gap*(x/cap+step))*cap :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pSmall)
      _ = gap*((x/cap)*cap+step*cap) := by ring
      _ ≤ gap*((n+1)^2+step*cap) := Nat.mul_le_mul_left _
        (Nat.add_le_add_right ((Nat.div_mul_le_self _ _).trans xhi) _)
      _ < n*cap := by simpa only [Nat.mul_comm cap n] using slack
    exact ⟨p, hp, quotientFits, Nat.lt_of_mul_lt_mul_right enough⟩
  obtain ⟨p, hp, quotientFits, fits⟩ := choose
  obtain ⟨q, hq, hl, hlt⟩ := witness_of_primeWindow hp secondPrimes (Nat.zero_le _) quotientFits fits
  exact ⟨p, q, hp, hq, hl, hlt⟩

theorem through16383 {n : ℕ} (two : 2 ≤ n) (endAt : n ≤ 16383) : HoldsAt n := by
  by_cases small : n ≤ 512
  · exact through512 two small
  · exact of_adaptive_windows (lo:=1300) (startup:=513) factorWindow quotientWindow
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) endAt

#print axioms of_adaptive_windows
#print axioms through16383

end OppermannP2.AdaptiveInitial
