import OppermannP2.HalfGreavesPilot

/-! Connect packed integer packet replay to the directed upper prices
of the first physical half row. -/

namespace OppermannP2.HalfGreaves.Pilot

open LegendreP2
open LegendreP2.FiniteSieve
open OppermannP2.HalfGreaves.Recurrence (hardTable)
open LegendreP2.Greaves (slice strideTable step_slice stride_step)
open LegendreP2.Greaves.First (compressed stages)
open Simd (Agrees words stage stage_agrees words_correct)
open Packed (Pair)
open private unstretch from LegendreP2.GreavesFirstAgreement

noncomputable section

def stored (k : ℕ) : ℕ := (k+3)/4

noncomputable def source (j : ℕ) : Pair :=
  let hard := Recurrence.archivedSlice lo 9
  ⟨SimdWords.drop hard.a (stored (start j)), SimdWords.drop hard.b (stored (start j))⟩

noncomputable def packedRun (j : ℕ) : Option Pair :=
  stages (top/4-stored (start j)) (blocks j (used j)) (source j)

noncomputable def quotePrice (j k : ℕ) (out : Pair) : ℕ :=
  let a := SimdWords.digit (Recurrence.archivedSlice lo 9).a (stored (k+1))
  let b := SimdWords.digit out.a (stored (k+1)-stored (start j))
  priceAt k j a b

private theorem crop_agrees {top l : ℕ} {t : Table} {w : Pair}
    (lbound : l ≤ top) (base : Agrees words top t w) :
    Agrees words (top-l) (slice t l) ⟨SimdWords.drop w.a l, SimdWords.drop w.b l⟩ := by
  intro k hk
  have h := base (l+k) (by omega)
  simpa only [slice, Simd.wordTable, words, SimdWords.digit_drop] using h

private theorem packed_fold {T l : ℕ} (hℓ : l ≤ T/4) (gs : List Group)
    (orders : ∀ g∈gs, 0 < g.score ∧ 4∣g.score) {t : Table} {w out : Pair}
    (base : Agrees words (T/4-l) (slice (strideTable 4 t) l) w)
    (run : stages (T/4-l) gs w = some out) :
    Agrees words (T/4-l)
      (slice (strideTable 4 (gs.foldl (fun tab g => step Grid.Q T g tab) t)) l) out := by
  induction gs generalizing t w with
  | nil =>
    change some w = some out at run
    cases run
    exact base
  | cons g gs ih =>
    have hb := orders g (List.mem_cons_self ..)
    have hpos : 0 < (compressed g).score := by
      have eq := Nat.mul_div_cancel' hb.2
      change 0 < g.score/4
      omega
    change (stage words (T/4-l) (compressed g) w >>= fun v => stages (T/4-l) gs v) = some out at run
    obtain ⟨mid, next, tail⟩ := Option.bind_eq_some_iff.mp run
    have read := @stage_agrees words words_correct (T/4-l) (compressed g) hpos
      (slice (strideTable 4 t) l) w mid base next
    rw [step_slice Grid.Q (T/4) (compressed g) (strideTable 4 t) hℓ] at read
    rw [stride_step Grid.Q T (d:=4) (by decide), unstretch g hb.2] at read
    simp only [List.foldl_cons]
    exact ih (fun q hq => orders q (List.mem_cons_of_mem g hq)) read tail

private theorem softened_order (j i : ℕ) : 0 < (softened j i).score ∧ 4 ∣ (softened j i).score := by
  change 0 < edgeAt (i+1) ∧ 4 ∣ edgeAt (i+1)
  change 0 < 1152+128*(i+1) ∧ 4 ∣ 1152+128*(i+1)
  omega

private theorem word_hard :
    Agrees words (top/4) (strideTable 4 (hardTable lo 224)) (Recurrence.archivedSlice lo 9) := by
  have h := Recurrence.hard_packed_agrees (lo:=lo) (bits:=9) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [Recurrence.compressedHard_eq] at h
  exact h

theorem packet_agrees {j : ℕ} (hj : j < 23) {out : Pair} (trace : packedRun j = some out) :
    Agrees words (top/4-stored (start j))
      (slice (strideTable 4 (dense j (used j))) (stored (start j))) out := by
  have hℓ : stored (start j) ≤ top/4 := by
    change (1152+256*j+3)/4 ≤ 7551/4
    omega
  have fst := crop_agrees hℓ word_hard
  apply packed_fold hℓ (blocks j (used j)) _ fst trace
  intro b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  exact softened_order j i

attribute [local irreducible] hardTable dense Recurrence.archivedSlice

private theorem address_eq (k : ℕ) : 4*stored (k+1) = address k := by
  unfold stored address
  congr 2

private theorem hard_read_generic {T : Table} {w : Pair} {bound q : ℕ}
    (table : Agrees words bound (strideTable 4 T) w) (ok : q ≤ bound) :
    T.pos (4*q) = (SimdWords.digit w.a q : ℤ) := (table q ok).1

private theorem crop_read_generic {T : Table} {w : Pair} {bound offset q : ℕ}
    (table : Agrees words (bound-offset) (slice (strideTable 4 T) offset) w)
    (low : offset ≤ q) (ok : q-offset ≤ bound-offset) :
    T.pos (4*q) = (SimdWords.digit w.a (q-offset) : ℤ) := by
  have h := (table (q-offset) ok).1
  simpa only [slice, strideTable, Simd.wordTable, words, Nat.add_sub_of_le low] using h

private theorem hard_read (k : ℕ) (old : stored (k+1) ≤ top/4) :
    (hardTable lo 224).pos (address k) =
      (SimdWords.digit (Recurrence.archivedSlice lo 9).a (stored (k+1)) : ℤ) :=
  (congrArg (hardTable lo 224).pos (address_eq k).symm).trans (hard_read_generic word_hard old)

private theorem soft_read {j k : ℕ} (hj : j < 23) (left : stored (start j) ≤ stored (k+1))
    (idx : stored (k+1)-stored (start j) ≤ top/4-stored (start j))
    {out : Pair} (pass : packedRun j = some out) :
    (dense j (used j)).pos (address k) =
      (SimdWords.digit out.a (stored (k+1)-stored (start j)) : ℤ) :=
  (congrArg (dense j (used j)).pos (address_eq k).symm).trans
    (@crop_read_generic (dense j (used j)) out (top/4) (stored (start j)) (stored (k+1))
      (packet_agrees hj pass) left idx)

private theorem quote_price_def (k j : ℕ) (out : Pair) :
    quotePrice j k out =
      priceAt k j (SimdWords.digit (Recurrence.archivedSlice lo 9).a (stored (k+1)) : ℤ)
        (SimdWords.digit out.a (stored (k+1)-stored (start j)) : ℤ) := rfl

/-- Every price word read from a checked packet is exactly the directed
integer bound for the actual half-tent sum. -/
theorem quote_eq {k j : ℕ} (hk : Z ≤ k) (hy : k < Y) (hj : j = (k-Z)/256)
    {out : Pair} (pass : packedRun j = some out) : price k = quotePrice j k out := by
  subst j
  let i := (k-Z)/256
  have jlo : i < 23 := by change k < 7040 at hy; change (k-1152)/256 < 23; omega
  have old : stored (k+1) ≤ top/4 := by
    change (k+1+3)/4 ≤ 7551/4
    change k < 7040 at hy
    omega
  have left : stored (start i) ≤ stored (k+1) := by
    change (1152+256*((k-1152)/256)+3)/4 ≤ (k+1+3)/4
    change 1152 ≤ k at hk
    omega
  have idx : stored (k+1) - stored (start i) ≤ top/4-stored (start i) := by omega
  exact (price_at_def k).trans
    ((congrArg₂ (priceAt k i) (hard_read k old) (soft_read jlo left idx pass)).trans
      (quote_price_def k i out).symm)

end

end OppermannP2.HalfGreaves.Pilot
