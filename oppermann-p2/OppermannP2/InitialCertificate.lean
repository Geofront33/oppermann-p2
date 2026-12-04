import OppermannP2.Basic
import LegendreP2.InitialGlobal

namespace OppermannP2.InitialCertificate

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

/-- For each half choose a first prime using a low window and a second prime from the
local window. The numerical premises concern just the two band endpoints. -/
theorem of_local_window {lo hi cap gap step a b : ℕ} (base : PrimeWindow 0 cap gap)
    (localWindow : PrimeWindow a b step) (ha : 0 < a) (hab : a ≤ b)
    (hcap : (hi + 1) ^ 2 < cap * b) (hspan : gap * a * b ≤ lo ^ 2 * (b - a))
    (hstep : step * (hi + 3) ≤ a)
    {n : ℕ} (htwo : 2 ≤ n) (hn : lo ≤ n) (hu : n ≤ hi) : HoldsAt n := by
  apply of_half_witnesses
  intro x hl hx
  have hb := ha.trans_le hab
  have xhi := hx.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right hu 1) 2))
  obtain ⟨p, hp, hp₁, hp₂⟩ := base (x / b) (Nat.zero_le _)
    ((Nat.div_lt_iff_lt_mul hb).mpr (xhi.trans_lt hcap))
  have nx : lo ^ 2 ≤ x := (Nat.pow_le_pow_left hn 2).trans hl
  have span := hspan.trans (Nat.mul_le_mul_right (b - a) nx)
  have arithmetic : (x / b + gap) * a * b ≤ x * b := calc
    (x / b + gap) * a * b = (x / b * b) * a + gap * a * b := by ring
    _ ≤ x * a + x * (b - a) :=
      Nat.add_le_add (Nat.mul_le_mul_right a (Nat.div_mul_le_self x b)) span
    _ = x * b := by rw [← Nat.mul_add, Nat.add_sub_of_le hab]
  have pla : p * a ≤ x := (Nat.mul_le_mul_right a hp₂).trans
    (Nat.le_of_mul_le_mul_right arithmetic hb)
  have pua : x < p * b := (Nat.div_lt_iff_lt_mul hb).mp hp₁
  have nhit : step * (n + 3) ≤ a :=
    (Nat.mul_le_mul_left step (Nat.add_le_add_right hu 3)).trans hstep
  have wlt : step * p < n := by
    have hmul : step * p * (n + 3) ≤ p * a := calc
      step * p * (n + 3) = p * (step * (n + 3)) := by ring
      _ ≤ p * a := Nat.mul_le_mul_left p nhit
    have right : (n + 1) ^ 2 < n * (n + 3) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right (hmul.trans_lt (pla.trans_lt (hx.trans_lt right)))
  obtain ⟨q, hq, hql, hqu⟩ := witness_of_primeWindow (x := x) hp localWindow
    ((Nat.le_div_iff_mul_le hp.pos).mpr (by simpa only [Nat.mul_comm p a] using pla))
    ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [Nat.mul_comm p b] using pua)) wlt
  exact ⟨p, q, hp, hq, hql, hqu⟩

/-- The first ranges use the Legendre project's certified global prime window. -/
theorem through150000 {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 150000) : HoldsAt n := by
  have win := LegendreP2.Initial.global_window
  by_cases h₁ : n ≤ 512
  · exact through512 hn h₁
  by_cases h₂ : n ≤ 11500
  · exact fixed_band (lo := 513) Nat.prime_two win (by decide) (by decide) (by omega) h₂
  by_cases h₃ : n ≤ 52000
  · exact fixed_band (lo := 11501) (p := 41) (by decide +kernel) win
      (by decide) (by decide) (by omega) h₃
  by_cases h₄ : n ≤ 115000
  · exact fixed_band (lo := 52001) (p := 199) (by decide +kernel) win
      (by decide) (by decide) (by omega) h₄
  exact fixed_band (lo := 115001) (p := 443) (by decide +kernel) win
    (by decide) (by decide) (by omega) hu

end OppermannP2.InitialCertificate
