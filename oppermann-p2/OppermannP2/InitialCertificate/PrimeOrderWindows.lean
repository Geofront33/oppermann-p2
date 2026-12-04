import LegendreP2.Finite
import LegendreP2.CompletePrimes
import Mathlib.FieldTheory.Finite.Basic

namespace OppermannP2.InitialCertificate.PrimeOrderWindows

open LegendreP2.FiniteCheck
open LegendreP2.CompletePrimes (bits bits_spec limit)

/-- Square-and-multiply with structural recursion for kernel replay. -/
private def powFuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | k + 1, a, e =>
    let r := powFuel m k (a * a % m) (e / 2)
    if e % 2 = 1 then r * a % m else r

private theorem powFuel_eq (m k a e : ℕ) (bound : e < 2 ^ k) : powFuel m k a e = a ^ e % m := by
  induction k generalizing a e with
  | zero =>
    have he : e = 0 := by simpa using bound
    simp [powFuel, he]
  | succ k ih =>
    have half : e / 2 < 2 ^ k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using bound)
    rw [powFuel]
    rw [ih _ _ half, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
    split_ifs with odd
    · rw [Nat.mod_mul_mod, ← Nat.pow_succ, show (2 * (e / 2)).succ = e by omega]
    · rw [show 2 * (e / 2) = e by omega]

private def orderPow (a e m : ℕ) : ℕ := powFuel m (e.log2 + 1) a e

private theorem orderPow_eq (a e m : ℕ) : orderPow a e m = Nat.powMod a e m := by
  rw [orderPow, powFuel_eq _ _ _ _ Nat.lt_log2_self, Nat.powMod_def]

private theorem cast_powMod {n p : ℕ} (hp : p ∣ n) (a e : ℕ) :
    ((Nat.powMod a e n : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  rw [Nat.powMod_def, ← ZMod.natCast_mod (a ^ e % n) p,
    Nat.mod_mod_of_dvd _ hp, ZMod.natCast_mod, Nat.cast_pow]

private theorem order_dvd_pred {n r u p : ℕ} (hn : 2 ≤ n) (hr : r.Prime)
    (hp : p.Prime) (dvd : p ∣ n) (power : Nat.powMod u r n = 1)
    (coprime : (u + n - 1).Coprime n) : r ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have root : (u : ZMod p) ^ r = 1 := by rw [← cast_powMod dvd u r, power, Nat.cast_one]
  have nonzero : (u : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hr.ne_zero] at root
    exact zero_ne_one root
  have notOne : (u : ZMod p) ≠ 1 := by
    intro hu
    have castN : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr dvd
    have castDiff : ((u + n - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ u + n), Nat.cast_add, Nat.cast_one, hu, castN, add_zero, sub_self]
    have divideDiff := (ZMod.natCast_eq_zero_iff (u + n - 1) p).mp castDiff
    have divideOne := Nat.dvd_gcd divideDiff dvd
    change (u + n - 1).gcd n = 1 at coprime
    rw [coprime] at divideOne
    exact hp.not_dvd_one divideOne
  have order : orderOf (u : ZMod p) = r := by
    obtain one | full := (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one root)
    · exact False.elim (notOne (orderOf_eq_one_iff.mp one))
    · exact full
  exact order ▸ ZMod.orderOf_dvd_card_sub_one nonzero

/-- Distinct certified prime orders can be combined as a single Pocklington bound. -/
theorem prime_of_order_set {n : ℕ} {orders : Finset ℕ} (hn : 2 ≤ n)
    (size : n < (∏ r ∈ orders, r) ^ 2)
    (witnesses : ∀ r ∈ orders, r.Prime ∧ ∃ u, Nat.powMod u r n = 1 ∧ (u + n - 1).Coprime n) :
    n.Prime := by
  by_contra notPrime
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have dvd : p ∣ n := Nat.minFac_dvd n
  have hsmall : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) notPrime
  have product : (∏ r ∈ orders, r) ∣ p - 1 := by
    clear size
    induction orders using Finset.induction_on with
    | empty => simp
    | @insert r others fresh ih =>
      rw [Finset.prod_insert fresh]
      have ⟨pr, u, pow, coprime⟩ := witnesses r (Finset.mem_insert_self ..)
      have disjoint : r.Coprime (∏ s ∈ others, s) := Nat.Coprime.prod_right fun s hs =>
        (Nat.coprime_primes pr (witnesses s (Finset.mem_insert_of_mem hs)).1).mpr
          (fun eq => fresh (eq.symm ▸ hs))
      exact disjoint.mul_dvd_of_dvd_of_dvd (order_dvd_pred hn pr hp dvd pow coprime)
        (ih fun s hs => witnesses s (Finset.mem_insert_of_mem hs))
  have pos : 0 < p - 1 := by have := hp.two_le; omega
  have lower : (∏ r ∈ orders, r) ≤ p := (Nat.le_of_dvd pos product).trans (Nat.sub_le ..)
  exact (Nat.not_lt_of_le ((Nat.pow_le_pow_left lower 2).trans hsmall)) size

/-- A certificate in which a single large prime order suffices. -/
theorem prime_of_large_order {n r u : ℕ} (hn : 2 ≤ n) (hr : r.Prime) (size : n < r ^ 2)
    (power : Nat.powMod u r n = 1) (coprime : (u + n - 1).Coprime n) : n.Prime := by
  apply prime_of_order_set (orders := {r}) hn (by simpa using size)
  intro q member
  have eq := Finset.mem_singleton.mp member
  subst q
  exact ⟨hr, u, power, coprime⟩

/-- Each entry gives the next certified prime order and the corresponding
residue of that order. The final order is read from the checked prime bitmap. -/
def checkChain (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (n < limit) && bits.testBit n
  | (r, u) :: rest => decide (2 ≤ n ∧ n < r ^ 2 ∧ orderPow u r n = 1 ∧
      (u + n - 1).Coprime n) && checkChain r rest

theorem checkChain_sound {n : ℕ} {steps : List (ℕ × ℕ)}
    (ok : checkChain n steps = true) : n.Prime := by
  induction steps generalizing n with
  | nil =>
    obtain ⟨bound, bit⟩ := Bool.and_eq_true_iff.mp ok
    exact (bits_spec (of_decide_eq_true bound)).mp bit
  | cons row rest ih =>
    obtain ⟨r, u⟩ := row
    obtain ⟨this, tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hn, size, pow, coprime⟩ := of_decide_eq_true this
    exact prime_of_large_order hn (ih tail) size (by rwa [orderPow_eq] at pow) coprime

/-- A certified prime order and a residue witnessing it for the current anchor. -/
structure OrderWitness where
  prime : ℕ
  residue : ℕ
  proof : List (ℕ × ℕ)

def checkOrders (n : ℕ) (orders : List OrderWitness) : Bool :=
  let primes := orders.map OrderWitness.prime
  decide (2 ≤ n ∧ primes.Nodup ∧ n < primes.prod ^ 2) && orders.all (fun o =>
    checkChain o.prime o.proof && decide (orderPow o.residue o.prime n = 1 ∧ (o.residue + n - 1).Coprime n))

theorem checkOrders_sound {n : ℕ} {orders : List OrderWitness}
    (ok : checkOrders n orders = true) : n.Prime := by
  let primes := orders.map OrderWitness.prime
  have ⟨numeric, rows⟩ := Bool.and_eq_true_iff.mp ok
  have ⟨(hn : 2 ≤ n), (distinct : primes.Nodup), (size : n < primes.prod ^ 2)⟩ := of_decide_eq_true numeric
  have eq : (∏ r ∈ primes.toFinset, r) = primes.prod := by simpa using List.prod_toFinset id distinct
  apply prime_of_order_set hn (orders := primes.toFinset) (by rwa [eq])
  intro r member
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  have ⟨checked, witness⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows o ho)
  have ⟨power, coprime⟩ := of_decide_eq_true witness
  exact ⟨checkChain_sound checked, o.residue, by rwa [orderPow_eq] at power, coprime⟩

abbrev Anchor := ℕ × List OrderWitness

/-- Check coverage and prime-order certificates together. The initial
endpoint is omitted from the anchor list. -/
def checkWindow (hi gap lo : ℕ) : List Anchor → Bool
  | [] => decide (hi ≤ lo)
  | (p, orders) :: rest =>
    (decide (lo < p ∧ p ≤ lo + gap) && checkOrders p orders) && checkWindow hi gap p rest

theorem checkWindow_sound {lo hi gap : ℕ} {anchors : List Anchor}
    (check : checkWindow hi gap lo anchors = true) : PrimeWindow lo hi gap := by
  induction anchors generalizing lo with
  | nil =>
    have empty : hi ≤ lo := of_decide_eq_true check
    intro t lower upper
    omega
  | cons item rest ih =>
    obtain ⟨p, orders⟩ := item
    obtain ⟨here, tail⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨spacing, prime⟩ := Bool.and_eq_true_iff.mp here
    obtain ⟨_, hp⟩ := of_decide_eq_true spacing
    intro t lower upper
    by_cases before : t < p
    · exact ⟨p, checkOrders_sound prime, before, hp.trans (Nat.add_le_add_right lower gap)⟩
    · exact ih tail t (Nat.le_of_not_gt before) upper

end OppermannP2.InitialCertificate.PrimeOrderWindows
