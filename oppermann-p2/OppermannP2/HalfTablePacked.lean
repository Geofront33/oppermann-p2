import OppermannP2.HalfTableWide
import LegendreP2.SimdMin

/-! Parallel arithmetic for the physical cofactor recurrence. The natural
number fields and their overflow checks follow the frozen Legendre replay
(Apache-2.0). The half-window formulas are those of `HalfTable`. -/

namespace OppermannP2.HalfTable.Packed
open Finset LegendreP2 LegendreP2.FiniteSieve.SimdWords
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)

abbrev Rows := ℕ × ℕ

def lane (w : Rows) (b : Bool) : ℕ := if b then w.2 else w.1

def read (w : Rows) : Table := fun b s => digit (lane w b) s

def withTail (K m tail a : ℕ) : Option ℕ := do
  if radix ≤ tail then none else
    let v ← checkedAdd K a (splat K tail)
    checkedMulDiv K v (reciprocalWord m) true

def prepare (K m : ℕ) (cap : Option ℕ) (w : Rows) (b : Bool) : Option Rows := do
  let a := lane w b
  if b then
    let e ← withTail K m (coeffWord m cap 1) a
    return (a, e)
  else return (a, splat K scale)

def advance (K m : ℕ) (cap : Option ℕ) (v : ℕ) (w : Rows) (b : Bool) (j : ℕ)
    (old : Rows) : Option Rows := do
  let x ← checkedMulDiv K (drop (lane w (flip b j)) (j * v)) (coeffWord m cap j) true
  let a ← checkedAdd K old.1 x
  if b = decide (Even j) then
    let c ← withTail K m (coeffWord m cap (j + 1)) a
    let lower ← guardedMin K c old.2
    return (a, mix (K - j * v) lower old.2)
  else return (a, old.2)

def scan (K m : ℕ) (cap : Option ℕ) (v : ℕ) (w : Rows) (b : Bool) : ℕ → Option Rows
  | 0 => prepare K m cap w b
  | j + 1 => (scan K m cap v w b j).bind (advance K m cap v w b (j + 1))

def stage (K v m : ℕ) (cap : Option ℕ) (w : Rows) : Option Rows := do
  let j := lastOrder K 0 v cap
  let lower ← scan K m cap v w false j
  let upper ← scan K m cap v w true j
  return (lower.2, upper.2)

private theorem mulDiv_digit {K x c w i : ℕ}
    (run : checkedMulDiv K x c true = some w) (hi : i < K) :
    digit w i = roundProduct (digit x i) c := by
  have h := checkedMulDiv_get run hi
  simpa only [roundProduct, Elementary.up, scale, ite_true,
    Nat.add_sub_assoc (by decide : 1 ≤ (2 : ℕ) ^ 43)] using h

private theorem tail_digit {K m tail a w i : ℕ}
    (run : withTail K m tail a = some w) (hi : i < K) :
    digit w i = roundProduct (digit a i + tail) (reciprocalWord m) := by
  unfold withTail at run
  split at run
  · contradiction
  · rename_i fit
    simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨x, hx, hw⟩ := run
    rw [mulDiv_digit hw hi, checkedAdd_get hx, digit_splat _ _ _ (Nat.lt_of_not_ge fit), ite_eq_left hi]

private theorem order_mono (K v i : ℕ) (cap : Option ℕ) :
    lastOrder K i v cap ≤ lastOrder K 0 v cap := by
  unfold lastOrder
  rw [Nat.sub_zero]
  exact min_le_min (min_le_min le_rfl (Nat.div_le_div_right (Nat.sub_le ..))) le_rfl

private theorem order_reachable {K v i j : ℕ} {cap : Option ℕ} (hv : 0 < v) (hi : i < K)
    (hGlobal : j ≤ lastOrder K 0 v cap) : j ≤ lastOrder K i v cap ↔ i + j * v < K := by
  have h := le_min_iff.mp hGlobal
  unfold lastOrder
  rw [le_min_iff, le_min_iff, Nat.le_div_iff_mul_le hv]
  have left := (le_min_iff.mp h.1).1
  have right := h.2
  omega

private def Invariant (K m : ℕ) (cap : Option ℕ) (v : ℕ) (w : Rows) (b : Bool)
    (j : ℕ) (r : Rows) : Prop :=
  (∀ i, i + j * v < K → digit r.1 i = partialWord (read w) m cap i v b j) ∧
  (∀ i, i < K → digit r.2 i = best (read w) m cap i v b (min j (lastOrder K i v cap)))

private theorem scale_fits : scale < radix := by norm_num [scale, radix, LegendreP2.FiniteSieve.SimdWords.width]

private theorem prepare_invariant {K m v : ℕ} {cap : Option ℕ} {w r : Rows} {b : Bool}
    (run : prepare K m cap w b = some r) : Invariant K m cap v w b 0 r := by
  cases b with
  | false =>
    change some (lane w false, splat K scale) = some r at run
    obtain rfl := Option.some.inj run
    constructor
    · intro i _
      simp only [partialWord.eq_1, read]
    · intro i hi
      change digit (splat K scale) i = best (read w) m cap i v false (min 0 (lastOrder K i v cap))
      rw [digit_splat K scale i scale_fits, ite_eq_left hi, min_eq_left (Nat.zero_le _), best.eq_1]
      rfl
  | true =>
    change (withTail K m (coeffWord m cap 1) (lane w true)).bind
      (fun z => some (lane w true, z)) = some r at run
    rw [Option.bind_eq_some_iff] at run
    obtain ⟨z, hz, hr⟩ := run
    obtain rfl := Option.some.inj hr
    constructor
    · intro i _
      simp only [partialWord.eq_1, read]
    · intro i hi
      change digit z i = best (read w) m cap i v true (min 0 (lastOrder K i v cap))
      rw [tail_digit hz hi, min_eq_left (Nat.zero_le _), best.eq_1, ite_eq_left (show true = true from rfl), candidate, partialWord.eq_1]
      rfl

private theorem advance_invariant {K m v j : ℕ} {cap : Option ℕ} {w old r : Rows} {b : Bool}
    (hv : 0 < v) (limit : j + 1 ≤ lastOrder K 0 v cap)
    (ih : Invariant K m cap v w b j old)
    (run : advance K m cap v w b (j + 1) old = some r) :
    Invariant K m cap v w b (j + 1) r := by
  simp only [advance, bind, pure, Option.bind_eq_some_iff] at run
  obtain ⟨x, hx, t, ht, rest⟩ := run
  have accum (i : ℕ) (live : i + (j + 1) * v < K) :
      digit t i = partialWord (read w) m cap i v b (j + 1) := by
    have hl : i < K := by omega
    have prior : i + j * v < K := by rw [Nat.add_mul, one_mul] at live; omega
    rw [checkedAdd_get ht, mulDiv_digit hx hl, digit_drop, ih.1 _ prior, partialWord]
    rw [Nat.add_comm ((j + 1) * v)]
    rfl
  have index (i : ℕ) (hl : i < K) (live : i + (j + 1) * v < K) :
      min j (lastOrder K i v cap) = j ∧ min (j + 1) (lastOrder K i v cap) = j + 1 := by
    have live' := (order_reachable hv hl limit).mpr live
    exact ⟨min_eq_left (by omega), min_eq_left live'⟩
  have indexOut (i : ℕ) (hl : i < K) (live : ¬ i + (j + 1) * v < K) :
      min j (lastOrder K i v cap) = min (j + 1) (lastOrder K i v cap) := by
    have notReach : ¬ j + 1 ≤ lastOrder K i v cap := mt (order_reachable hv hl limit).mp live
    rw [min_eq_right (by omega), min_eq_right (by omega)]
  split_ifs at rest with par
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
    obtain ⟨c, hc, picked, hp, rfl⟩ := rest
    refine ⟨accum, ?_⟩
    intro i hl
    change digit (mix (K - (j + 1) * v) picked old.2) i = _
    rw [mix_get]
    by_cases live : i + (j + 1) * v < K
    · have inMix : i < K - (j + 1) * v := by omega
      obtain ⟨prev, next⟩ := index i hl live
      rw [ite_eq_left inMix, guardedMin_get hp hl, tail_digit hc hl, accum i live,
        ih.2 i hl, prev, next, best, ite_eq_left par, min_comm]
      rfl
    · have outMix : ¬ i < K - (j + 1) * v := by omega
      rw [ite_eq_right outMix, ih.2 i hl, indexOut i hl live]
  · obtain rfl : (t, old.2) = r := Option.some.inj rest
    refine ⟨accum, ?_⟩
    intro i hl
    change digit old.2 i = _
    rw [ih.2 i hl]
    by_cases live : i + (j + 1) * v < K
    · obtain ⟨prev, next⟩ := index i hl live
      rw [prev, next, best, ite_eq_right par]
    · rw [indexOut i hl live]

private theorem scan_invariant {K m v j : ℕ} {cap : Option ℕ} {w r : Rows} {b : Bool}
    (hv : 0 < v) (limit : j ≤ lastOrder K 0 v cap)
    (run : scan K m cap v w b j = some r) :
    Invariant K m cap v w b j r := by
  induction j generalizing r with
  | zero => exact prepare_invariant run
  | succ j ih =>
    simp only [scan, Option.bind_eq_some_iff] at run
    obtain ⟨t, ht, hr⟩ := run
    exact advance_invariant hv limit (ih (Nat.le_of_succ_le limit) ht) hr

/-- Every field of a successful packed step agrees with the scalar step,
including the truncated orders at the right edge. -/
theorem stage_digits {K v m : ℕ} {cap : Option ℕ} {w r : Rows} (hv : 0 < v)
    (run : stage K v m cap w = some r) (b : Bool) {i : ℕ} (hi : i < K) :
    read r b i = next K v m cap (read w) b i := by
  simp only [stage, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨lo, hlo, up, hup, rfl⟩ := run
  rw [next_eq_best]
  have hmin := min_eq_right (order_mono K v i cap)
  cases b with
  | false =>
    change digit lo.2 i = _
    rw [(scan_invariant hv le_rfl hlo).2 _ hi, hmin]
  | true =>
    change digit up.2 i = _
    rw [(scan_invariant hv le_rfl hup).2 _ hi, hmin]

def pack (f : ℕ → ℕ) (start : ℕ) : ℕ → Option ℕ
  | 0 => some 0
  | n + 1 => do
    let t ← pack f (start + 1) n
    if f start < radix then some (f start + radix * t) else none

def seed (K master first : ℕ) : Option Rows := do
  let lo ← pack (fun s => HalfWheelShortcut.seedError false master (first + s)) 0 K
  let hi ← pack (fun s => HalfWheelShortcut.seedError true master (first + s)) 0 K
  return (lo, hi)

def stepSmall (K top v : ℕ) (w : Rows) : Option Rows :=
  let B := smallBlock top v
  if B.card = 0 then some w else
    let m := smallMass B
    if m < scale then stage K v m (some B.card) w else none

def stepWide (K a : ℕ) (w : Rows) : Option Rows :=
  let m := wideMass a
  if m < scale then stage K (4 * (a + 1)) m none w else none

def runSmall (K top start : ℕ) : ℕ → Rows → Option Rows
  | 0, w => some w
  | k + 1, w => (runSmall K top start k w).bind (stepSmall K top (start + (k + 1)))

def runWide (K start : ℕ) : ℕ → Rows → Option Rows
  | 0, w => some w
  | k + 1, w => (runWide K start k w).bind (stepWide K (start + k))

def replay (K master steps first : ℕ) : Option Rows :=
  (seed K master first).bind (runSmall K CompletePrimes.limit 56 296) |>.bind (runWide K 88 steps)

theorem pack_digit {f : ℕ → ℕ} {start K w : ℕ} (run : pack f start K = some w)
    {i : ℕ} (hi : i < K) : digit w i = f (start + i) := by
  induction K generalizing start w i with
  | zero => omega
  | succ K ih =>
    simp only [pack, bind, Option.bind_eq_some_iff] at run
    obtain ⟨t, ht, rest⟩ := run
    split_ifs at rest with fit
    obtain rfl := Option.some.inj rest
    cases i with
    | zero => simp [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fit]
    | succ i =>
      rw [digit_succ, Nat.add_mul_div_left _ _ (by decide : 0 < radix),
        Nat.div_eq_of_lt fit, zero_add, ih ht (by omega)]
      congr 1
      omega

private theorem seed_sound {K master first a n left : ℕ} {w : Rows}
    (hn : 2 ^ 48 ≤ n) (hm : a ≤ master) (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (hK : first + K ≤ 2 * master + 49) (hFirst : first ≤ 2 * (master - a) + 16)
    (run : seed K master first = some w) :
    Bounds (2 * (master - a) + 16 - first) n left K (Nat.primesBelow 12) (read w) := by
  simp only [seed, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨lo, hlo, hi, hhi, rfl⟩ := run
  intro d s hd hs live
  have dn := pack_digit hlo live
  have up := pack_digit hhi live
  simpa only [read, lane, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true, zero_add,
    dn, up] using HalfTable.seed_sound hn hm height hK hFirst d s hd hs live

theorem seed_bounds {K master first a n left : ℕ} {w : Rows}
    (hn : 2 ^ 48 ≤ n) (hm : a ≤ master) (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (hK : first + K ≤ 2 * master + 49) (hFirst : first ≤ 2 * (master - a) + 16)
    (run : seed K master first = some w) :
    Bounds (2 * (master - a) + 16 - first) n left K (Nat.primesBelow 12) (read w) :=
  seed_sound hn hm height hK hFirst run

theorem stepSmall_sound {offset n left K top v : ℕ} {w r : Rows}
    (ht : top ≤ CompletePrimes.limit) (hv : 0 < v)
    (old : Bounds offset n left K (smallPrefix top (v - 1)) (read w))
    (step : stepSmall K top v w = some r) :
    Bounds offset n left K (smallPrefix top v) (read r) := by
  by_cases empty : (smallBlock top v).card = 0
  · obtain rfl : w = r := by simpa [stepSmall, empty] using step
    have same : smallPrefix top (v - 1) = smallPrefix top v := by
      simpa only [card_eq_zero.mp empty, union_empty] using smallBlock_join (v := v) ht
    rwa [same] at old
  · by_cases fits : smallMass (smallBlock top v) < scale
    · have he : stage K v (smallMass (smallBlock top v)) (some (smallBlock top v).card) w = some r := by
        simpa [stepSmall, empty, fits] using step
      intro d s hd hs live
      rw [stage_digits hv he false live, stage_digits hv he true live]
      exact nextSmall_sound ht hv fits old d s hd hs live
    · simp [stepSmall, empty, fits] at step

theorem stepWide_sound (theta : Theta4) (root : ThetaRoot) {offset n left K a : ℕ} {w r : Rows}
    (ha : 88 ≤ a) (old : Bounds offset n left K (quarterPrefix a) (read w))
    (step : stepWide K a w = some r) :
    Bounds offset n left K (quarterPrefix (a + 1)) (read r) := by
  by_cases fits : wideMass a < scale
  · have he : stage K (4 * (a + 1)) (wideMass a) none w = some r := by
      simpa [stepWide, fits] using step
    have hv : 0 < 4 * (a + 1) := by omega
    intro d s hd hs live
    rw [stage_digits hv he false live, stage_digits hv he true live]
    exact nextWide_sound theta root ha fits old d s hd hs live
  · simp [stepWide, fits] at step

theorem runSmall_sound {offset n left K top start steps : ℕ} {w r : Rows}
    (ht : top ≤ CompletePrimes.limit) (old : Bounds offset n left K (smallPrefix top start) (read w))
    (run : runSmall K top start steps w = some r) :
    Bounds offset n left K (smallPrefix top (start + steps)) (read r) := by
  induction steps generalizing r with
  | zero =>
    obtain rfl : w = r := by simpa [runSmall] using run
    simpa using old
  | succ k ih =>
    rw [runSmall, Option.bind_eq_some_iff] at run
    obtain ⟨t, prev, step⟩ := run
    have before := ih prev
    have idx : start + (k + 1) - 1 = start + k := by omega
    exact stepSmall_sound ht (by omega) (by simpa only [idx] using before) step

theorem runWide_sound (theta : Theta4) (root : ThetaRoot) {offset n left K start steps : ℕ} {w r : Rows}
    (hs : 88 ≤ start) (old : Bounds offset n left K (quarterPrefix start) (read w))
    (run : runWide K start steps w = some r) :
    Bounds offset n left K (quarterPrefix (start + steps)) (read r) := by
  induction steps generalizing r with
  | zero =>
    obtain rfl : w = r := by simpa [runWide] using run
    simpa using old
  | succ k ih =>
    rw [runWide, Option.bind_eq_some_iff] at run
    obtain ⟨t, prev, step⟩ := run
    simpa only [Nat.add_assoc] using stepWide_sound theta root (show 88 ≤ start + k by omega) (ih prev) step

/-- The packed replay yields the same signed analytic bounds as the original
D3 recurrence for the actual half-window tent. -/
theorem replay_sound (theta : Theta4) (root : ThetaRoot) {n left a master K steps first : ℕ} {r : Rows}
    (hn : 2 ^ 48 ≤ n) (hm : a ≤ master) (height : 2 ^ a ≤ ((n + 1) ^ 2 - 1) ^ 4)
    (hK : first + K ≤ 2 * master + 49) (hFirst : first ≤ 2 * (master - a) + 16)
    (run : replay K master steps first = some r) :
    Bounds (2 * (master - a) + 16 - first) n left K (quarterPrefix (88 + steps)) (read r) := by
  simp only [replay, Option.bind_eq_some_iff] at run
  obtain ⟨mid, ⟨w, init, small⟩, wide⟩ := run
  have seeded := seed_sound (left := left) hn hm height hK hFirst init
  rw [← smallPrefix_seed le_rfl (by decide : 12 ≤ CompletePrimes.limit)] at seeded
  have base := runSmall_sound le_rfl seeded small
  rw [show 56 + 296 = 352 by decide, smallWide_join] at base
  exact runWide_sound theta root le_rfl base wide

end OppermannP2.HalfTable.Packed
