import OppermannP2.InitialCertificate
import OppermannP2.InitialCertificate.PrimeOrderWindows
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.InitialCertificate

open LegendreP2.FiniteCheck PrimeOrderWindows
open private of_half_witnesses from OppermannP2.InitialCertificate

/-- A single certified prime and a local window suffice whenever both
half-interval quotients fall in that window. -/
theorem of_fixed_prime_band {lo hi p a b gap : ℕ} (prime : p.Prime)
    (window : PrimeWindow a b gap) (lower : a * p ≤ lo ^ 2)
    (upper : (hi + 1) ^ 2 < b * p) (width : gap * p < lo)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) : HoldsAt n := by
  apply of_half_witnesses
  intro x hxlo hxhi
  have begin : a ≤ x / p := (Nat.le_div_iff_mul_le prime.pos).mpr
    (lower.trans ((Nat.pow_le_pow_left hlo 2).trans hxlo))
  have stop : x / p < b := (Nat.div_lt_iff_lt_mul prime.pos).mpr
    (hxhi.trans_lt ((Nat.pow_le_pow_left (Nat.add_le_add_right hhi 1) 2).trans_lt upper))
  obtain ⟨q, hq, above, below⟩ := witness_of_primeWindow prime window begin stop (width.trans_le hlo)
  exact ⟨p, q, prime, hq, above, below⟩

private def anchors : List Anchor := [
  (60000000000000293, [⟨19610432227, 21235796073533801, [(14148941, 5815259596), (54419, 2507631)]⟩]),
  (60000000000000677, [⟨1686319, 47415968315474453, []⟩, ⟨11, 58824438613095766, []⟩,
    ⟨7, 50750274181002673, []⟩, ⟨2, 60000000000000676, []⟩]),
  (60000000000001027, [⟨82753370131, 6977641277845307, [(37786927, 51539319426), (6217, 27119353)]⟩]),
  (60000000000001247, [⟨79860935491, 19445780611397523,
    [(54327167, 70651581054), (27163583, 4), (8389, 25273572)]⟩]),
  (60000000000001597, [⟨120607339, 2550261742541457, [(24847, 52321984)]⟩,
    ⟨22397, 33652635927838437, []⟩]),
  (60000000000001967, [⟨11748180109, 32297821208971861, [(519923, 11218709256)]⟩]),
  (60000000000002341, [⟨2953967, 16310376703936446, []⟩, ⟨686669, 54275750478483090, []⟩]),
  (60000000000002471, [⟨715883071, 37915237660650543, [(38303, 542462217)]⟩]),
  (60000000000002849, [⟨37993, 425629642156829, []⟩, ⟨33181, 23547936709724970, []⟩]),
  (60000000000003157, [⟨20411, 40270658957275662, []⟩, ⟨4027, 14933966988073591, []⟩,
    ⟨2789, 17366020647830949, []⟩]),
  (60000000000003499, [⟨68941268933, 58890912359833953, [(2098541, 27305087334)]⟩]),
  (60000000000003857, [⟨3389, 17224515497650570, []⟩, ⟨283, 12272607158028546, []⟩,
    ⟨43, 27323597478530272, []⟩, ⟨13, 23952374625668856, []⟩]),
  (60000000000004087, [⟨2339, 33940577773501109, []⟩, ⟨1481, 30641425441138103, []⟩,
    ⟨47, 13289311773928428, []⟩, ⟨11, 56072387801425789, []⟩]),
  (60000000000004451, [⟨2799637, 23043196981760304, []⟩, ⟨41, 42753029180627265, []⟩,
    ⟨5, 1351447824844372, []⟩])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
/-- The large anchors are verified by modular-order certificates. -/
theorem primeWindowNear6e16 : PrimeWindow 60000000000000000 60000000000004096 384 :=
  checkWindow_sound (anchors := anchors) (by decide +kernel)

private theorem multiplier : Nat.Prime 81666666709 :=
  checkOrders_sound (orders := [⟨607151, 78453601146, []⟩]) (by decide +kernel)

/-- An independent certified band near 7 × 10^13, using the order certificates. -/
theorem bandNear7e13 {n : ℕ} (hlo : 70000000018143 ≤ n) (hhi : n ≤ 70000000018144) : HoldsAt n :=
  of_fixed_prime_band multiplier primeWindowNear6e16 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hlo hhi

#print axioms bandNear7e13

end OppermannP2.InitialCertificate
