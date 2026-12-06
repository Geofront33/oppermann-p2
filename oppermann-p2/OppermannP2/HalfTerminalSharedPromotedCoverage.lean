import OppermannP2.HalfTerminalSharedBudget
import OppermannP2.HalfTerminalSharedRestart

/-! The promoted cutoff uses the same row budgets, with a new rough support
and normalization. The only remaining arithmetic inputs are marked receipts. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.Restart

open Finset LegendreP2 FiniteSieve HalfJoint HalfTerminalFive
open LegendreP2.Cutpoints (edge)
open LegendreP2.MarkBuckets (bucket)
open HalfJoint.ImplicitGroups (MassEdgeBound)
open SievePointwise (halfSupport)
open HalfGreaves (peakWeight)
open HalfGreaves.Recurrence (multiples hardWeight)
open private rough_support from OppermannP2.HalfJointFee

set_option exponentiation.threshold 6200

def ready (b : Budget) : Prop :=
  4992≤b.lo ∧ b.lo≤b.hi ∧ b.hi≤b.lo+128 ∧ b.hi≤31296 ∧
    b.debit+squareWordsOdd b.lo b.hi 14 (b.hi-400) Grid.Q < grossWord b.base b.hi (b.hi-400)

instance (b : Budget) : Decidable (ready b) := by unfold ready; infer_instance

def covers : List Budget → ℕ → ℕ → Bool
  | [], lo, hi => decide (lo=hi)
  | b::rest, lo, hi => decide (b.lo=lo ∧ ready b) && covers rest b.hi hi

theorem hit {bs : List Budget} {lo hi n : ℕ} (nonempty : bs≠[])
    (scan : covers bs lo hi = true) (band : InFiniteScore lo hi n) :
    ∃ b∈bs, ready b ∧ InFiniteScore b.lo b.hi n := by
  induction bs generalizing lo with
  | nil => exact (nonempty rfl).elim
  | cons b rest ih =>
    obtain ⟨start,restCheck⟩ := Bool.and_eq_true_iff.mp scan
    obtain ⟨ends,valid⟩ := of_decide_eq_true start
    by_cases inFirst : (n+1)^128≤2^b.hi
    · exact ⟨b,List.mem_cons_self,valid,ends.symm ▸ band.1,inFirst⟩
    · have more : rest≠[] := by
        rintro rfl
        exact inFirst ((of_decide_eq_true restCheck : b.hi=hi).symm ▸ band.2)
      obtain ⟨c,hc,good,inside⟩ := ih more restCheck ⟨(lt_of_not_ge inFirst).le,band.2⟩
      exact ⟨c,List.mem_cons_of_mem _ hc,good,inside⟩

structure Receipts (b : Budget) (base : Table) (frames : ℕ → TerminalWords) (last : ℕ) where
  fee : ℕ → ℕ
  base_read : (b.base:ℤ) ≤ -base.neg (33536-(b.lo-1))
  debit_read : centeredDebitFrom 1792 (b.hi-400) fee ≤ b.debit
  mark_read : ∀ k, 1792≤k → k<b.hi-400 →
    ∃ i, i≤last ∧ level 128 i≤k ∧ 2*level 128 i+(b.hi-400)≤2*b.hi ∧
      rawOffer (frames i) (feeAddress (b.lo-1) k 0) (b.hi-(b.lo-1)) ≤ ((b.hi-400)*fee k:ℕ)

theorem holdsAt_of_ready_fee_mass {n : ℕ} {b : Budget} {seed : Table}
    (large : 511≤n) (valid : ready b) (within : InFiniteScore b.lo b.hi n)
    (seedBound : ∀ {A d s}, A=n^2 ∨ A=n*(n+1) →
      TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow) d s →
      hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.pos s ∧
      -hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.neg s)
    (fee : ℕ → ℕ) (base_read : (b.base:ℤ) ≤ -seed.neg (33536-(b.lo-1)))
    (debit_read : (∑ p∈bucket 1792 (b.hi-400), (fee (smallScore p):ℝ)/p) ≤ b.debit)
    (quote : ∀ {A p : ℕ}, A=n^2 ∨ A=n*(n+1) → p.Prime → 2^14 ≤ p → (p:ℝ) < edge (b.hi-400:ℕ) →
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p (2^14:ℕ) (2*b.hi:ℕ) (b.hi-400:ℕ)/(b.hi-400:ℕ) ≤
        fee (smallScore p)) : HoldsAt n := by
  obtain ⟨low,ordered,short,high,positive⟩ := valid
  refine holdsAt_of_row_words_odd (Q:=Grid.Q) (Y:=b.hi-400) (base:=b.base) (marks:=b.debit)
    large (by omega) short (bits:=14)
    (by decide) (by omega) (by omega) (by omega) (by omega) within ?_ ?_ ?_
  · intro A side
    have one : TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow) 1 (33536-(b.lo-1)) :=
      ⟨by decide,(Nat.sub_le ..).trans (by decide),le_rfl,by simp,fun _ _ => Nat.coprime_one_left _⟩
    have cap : (b.base:ℝ) ≤ -(seed.neg (33536-(b.lo-1)):ℝ) := by exact_mod_cast base_read
    have real := cap.trans (neg_le.mp (seedBound side one).2)
    rw [show (2:ℝ)^14=((2^14:ℕ):ℝ) by norm_num,rough_support,sum_filter]
    simpa [hardMass,signed,sign,multiples,hardWeight,div_eq_mul_inv] using real
  · intro A side
    refine (marked_readout_prime_sum_at_bits (bits:=14) fee
      (fun _ hm => (Nat.zero_le A).trans_lt (SievePointwise.mem_halfSupport.mp hm).1.1) ?_).trans debit_read
    exact fun _ prime cut lastPrime => quote side prime cut lastPrime
  · exact positive

theorem holdsAt_of_ready_quotes {n : ℕ} {b : Budget} {seed : Table}
    (large : 511≤n) (valid : ready b) (within : InFiniteScore b.lo b.hi n)
    (seedBound : ∀ {A d s}, A=n^2 ∨ A=n*(n+1) →
      TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow) d s →
      hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.pos s ∧
      -hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.neg s)
    (fee : ℕ → ℕ) (base_read : (b.base:ℤ) ≤ -seed.neg (33536-(b.lo-1)))
    (debit_read : centeredDebitFrom 1792 (b.hi-400) fee ≤ b.debit)
    (quote : ∀ {A p : ℕ}, A=n^2 ∨ A=n*(n+1) → p.Prime → 2^14 ≤ p → (p:ℝ) < edge (b.hi-400:ℕ) →
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p (2^14:ℕ) (2*b.hi:ℕ) (b.hi-400:ℕ)/(b.hi-400:ℕ) ≤
        fee (smallScore p)) : HoldsAt n := by
  have live : 3200 ≤ b.hi-400 := by have := valid.1; have := valid.2.1; omega
  exact holdsAt_of_ready_fee_mass large valid within seedBound fee base_read
    ((centeredDebitFrom_sound (by decide) (by decide) live fee).trans (Nat.cast_le.mpr debit_read)) quote

/-- The same physical readout supplies the prime fee used by the witness and
count conclusions. -/
theorem quote_of_ready_address_reads {n : ℕ} {b : Budget} {frames : ℕ → TerminalWords}
    {fee : ℕ → ℕ} {retained : ℕ → ℕ → Prop} {last : ℕ} (valid : ready b) (mass : MassEdgeBound)
    (read : ∀ k, 1792 ≤ k → k < b.hi-400 →
      ∃ i s, i ≤ last ∧ level 128 i ≤ k ∧ 2*level 128 i+(b.hi-400) ≤ 2*b.hi ∧
        feeAddress (b.lo-1) k 0 ≤ s ∧ s ≤ terminalHigh ∧ retained i s ∧
        rawOfferAt (frames i) (feeAddress (b.lo-1) k 0) s (b.hi-(b.lo-1)) ≤ ((b.hi-400)*fee k:ℕ))
    (hard : ∀ {A i d s anchor}, A=n^2 ∨ A=n*(n+1) → i ≤ last → retained i anchor →
      TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow ∪ selected 128 i) d s →
      hardMass Grid.Q n A d ((2^14:ℕ).primesBelow ∪ selected 128 i) ≤ (frames i).hard.pos s ∧
      -hardMass Grid.Q n A d ((2^14:ℕ).primesBelow ∪ selected 128 i) ≤ (frames i).hard.neg s)
    (marked : ∀ {A i d s}, A=n^2 ∨ A=n*(n+1) → i ≤ last → retained i s →
      TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow ∪ selected 128 i) d s → (0+1)*level 128 i ≤ s →
      signed Grid.Q n A d (jointWeight n A ((2^14:ℕ).primesBelow) (selected 128 i)
        (price 128 400 i) (Rebate.residual 400 s 0)) true ≤ (frames i).marks 0 s true) :
    ∀ {A p : ℕ}, A=n^2 ∨ A=n*(n+1) → p.Prime → 2^14 ≤ p → (p:ℝ) < edge (b.hi-400:ℕ) →
      (p:ℝ)*((Grid.Q:ℝ)/«width» n)*localFee n A p (2^14:ℕ) (2*b.hi:ℕ) (b.hi-400:ℕ)/(b.hi-400:ℕ) ≤
        fee (smallScore p) := by
  intro A p side prime cut lastPrime
  obtain ⟨low,ordered,short,high,_⟩ := valid
  let k := smallScore p
  have lo : 1792≤k := (Nat.le_log2 (pow_ne_zero 128 prime.ne_zero)).mpr (by
    have power := Nat.pow_le_pow_left cut 128
    rwa [←pow_mul] at power)
  have hi : k<b.hi-400 := (BuchstabTwoCut.score_lt_edge prime).mpr lastPrime
  obtain ⟨i,s,available,before,pairRoom,later,visible,keep,paid⟩ := read k lo hi
  exact quote_of_raw_at_address (bits:=14) (trim:=400) (n:=n) (A:=A) (lower:=b.lo-1) (hi:=b.hi)
    (level:=level 128 i) (p:=p) (fee:=fee k) (words:=frames i)
    (by omega) (by omega) (by omega) (by decide)
    prime cut lastPrime before pairRoom later visible (fun q hp => by
      obtain ⟨pr,below,cost,_,_⟩ := marks (origin:=128) (trim:=400) (i:=i) (by decide) mass q hp
      exact ⟨pr,below,cost⟩) (hard side available keep) (marked side available keep) paid

theorem holdsAt_of_ready_address_reads {n : ℕ} {b : Budget} {seed : Table} {frames : ℕ → TerminalWords}
    {retained : ℕ → ℕ → Prop} {last : ℕ} (large : 511≤n) (valid : ready b)
    (within : InFiniteScore b.lo b.hi n)
    (mass : MassEdgeBound)
    (seedBound : ∀ {A d s}, A=n^2 ∨ A=n*(n+1) →
      TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow) d s →
      hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.pos s ∧
      -hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.neg s)
    (fee : ℕ → ℕ) (base_read : (b.base:ℤ) ≤ -seed.neg (33536-(b.lo-1)))
    (debit_read : centeredDebitFrom 1792 (b.hi-400) fee ≤ b.debit)
    (read : ∀ k, 1792 ≤ k → k < b.hi-400 →
      ∃ i s, i ≤ last ∧ level 128 i ≤ k ∧ 2*level 128 i+(b.hi-400) ≤ 2*b.hi ∧
        feeAddress (b.lo-1) k 0 ≤ s ∧ s ≤ terminalHigh ∧ retained i s ∧
        rawOfferAt (frames i) (feeAddress (b.lo-1) k 0) s (b.hi-(b.lo-1)) ≤ ((b.hi-400)*fee k:ℕ))
    (hard : ∀ {A i d s anchor}, A=n^2 ∨ A=n*(n+1) → i ≤ last → retained i anchor →
      TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow ∪ selected 128 i) d s →
      hardMass Grid.Q n A d ((2^14:ℕ).primesBelow ∪ selected 128 i) ≤ (frames i).hard.pos s ∧
      -hardMass Grid.Q n A d ((2^14:ℕ).primesBelow ∪ selected 128 i) ≤ (frames i).hard.neg s)
    (marked : ∀ {A i d s}, A=n^2 ∨ A=n*(n+1) → i ≤ last → retained i s →
      TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow ∪ selected 128 i) d s → (0+1)*level 128 i ≤ s →
      signed Grid.Q n A d (jointWeight n A ((2^14:ℕ).primesBelow) (selected 128 i)
        (price 128 400 i) (Rebate.residual 400 s 0)) true ≤ (frames i).marks 0 s true) : HoldsAt n :=
  holdsAt_of_ready_quotes large valid within seedBound fee base_read debit_read
    (quote_of_ready_address_reads valid mass read hard marked)

theorem holdsAt_of_ready_receipt {n : ℕ} {b : Budget} {seed : Table} {frames : ℕ → TerminalWords}
    {last : ℕ} (large : 511≤n) (valid : ready b) (within : InFiniteScore b.lo b.hi n)
    (mass : MassEdgeBound)
    (seedBound : ∀ {A d s}, A=n^2 ∨ A=n*(n+1) →
      TerminalCell (b.lo-1) ((2^14:ℕ).primesBelow) d s →
      hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.pos s ∧
      -hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.neg s)
    (replay : Certificates 128 400 34 seed frames last)
    (input : Receipts b seed frames last) : HoldsAt n := by
  have short := valid.2.2.1
  have high := valid.2.2.2.1
  have state {A i : ℕ} (side : A=n^2 ∨ A=n*(n+1)) (available : i≤last) :
      Sound 400 Grid.Q n A (b.lo-1) (level 128 i) (decide (i=0))
        ((2^14:ℕ).primesBelow) (selected 128 i) (price 128 400 i) (frames i) := by
    have atSeed {d s : ℕ} (cell : TerminalCell (b.lo-1) (Layout.prior 128) d s) :
        hardMass Grid.Q n A d (Layout.prior 128) ≤ seed.pos s ∧
        -hardMass Grid.Q n A d (Layout.prior 128) ≤ seed.neg s := by
      rw [Layout.prior,endpoint128] at cell ⊢
      exact seedBound side cell
    have physical := replay_sound (origin:=128) (trim:=400) (capacity:=34) (n:=n) (A:=A)
      (lower:=b.lo-1) (seed:=seed) (frames:=frames) (i:=i) (by decide) (by decide) mass
      (fun _ _ member => hits_from128 within high side member mass) atSeed replay available
    simpa only [Layout.prior,endpoint128] using physical
  refine holdsAt_of_ready_address_reads (retained:=fun _ _ => True) (last:=last) large
    valid within mass seedBound input.fee input.base_read input.debit_read ?_
    (fun side available _ cell => (state side available).hard cell)
    (fun side available _ cell room => (state side available).marked cell (by decide) room true)
  intro k lowK highK
  obtain ⟨i,available,before,pairRoom,paid⟩ := input.mark_read k lowK highK
  have visible : feeAddress (b.lo-1) k 0≤terminalHigh := by unfold feeAddress terminalHigh; omega
  refine ⟨i,_,available,before,pairRoom,le_rfl,visible,trivial,?_⟩
  simpa [rawOfferAt,rawOffer] using paid

/-- A block can export interval implications while keeping its replay data private. -/
theorem holdsAt_of_certified_rows {bs : List Budget} {lo hi n : ℕ} (nonempty : bs≠[])
    (scan : covers bs lo hi = true) (band : InFiniteScore lo hi n)
    (rows : ∀ b∈bs, ready b → InFiniteScore b.lo b.hi n → HoldsAt n) : HoldsAt n := by
  obtain ⟨b,member,valid,within⟩ := hit nonempty scan band
  exact rows b member valid within

theorem holdsAt_of_receipts_on {n lo hi : ℕ} {bs : List Budget} {seed : Table} {frames : ℕ → TerminalWords}
    {last : ℕ} (starts : 4992≤lo) (nonempty : bs≠[])
    (scan : covers bs lo hi = true) (band : InFiniteScore lo hi n)
    (mass : MassEdgeBound)
    (seedBound : ∀ {A lo d s}, A=n^2 ∨ A=n*(n+1) → 4992≤lo → lo≤31296 →
      2^lo≤(n+1)^128 → TerminalCell (lo-1) ((2^14:ℕ).primesBelow) d s →
      hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.pos s ∧
      -hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.neg s)
    (replay : Certificates 128 400 34 seed frames last)
    (readouts : ∀ b∈bs, Receipts b seed frames last) : HoldsAt n := by
  have large : 511≤n := by
    by_contra! small
    have power := Nat.pow_le_pow_left (show n+1≤(2:ℕ)^9 by omega) 128
    rw [←pow_mul] at power
    have first : (2:ℕ)^4992≤2^lo := Nat.pow_le_pow_right (by decide) starts
    exact (not_le_of_gt (by decide : (2:ℕ)^1152<2^4992)) (first.trans (band.1.trans power))
  apply holdsAt_of_certified_rows nonempty scan band
  intro b member valid within
  exact holdsAt_of_ready_receipt large valid within mass
    (fun side cell => seedBound side valid.1 (valid.2.1.trans valid.2.2.2.1) within.1 cell)
    replay (readouts b member)

theorem holdsAt_of_receipts {n : ℕ} {bs : List Budget} {seed : Table} {frames : ℕ → TerminalWords}
    {last : ℕ} (scan : covers bs 4992 31296 = true) (band : InFiniteScore 4992 31296 n)
    (mass : MassEdgeBound)
    (seedBound : ∀ {A lo d s}, A=n^2 ∨ A=n*(n+1) → 4992≤lo → lo≤31296 →
      2^lo≤(n+1)^128 → TerminalCell (lo-1) ((2^14:ℕ).primesBelow) d s →
      hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.pos s ∧
      -hardMass Grid.Q n A d ((2^14:ℕ).primesBelow) ≤ seed.neg s)
    (replay : Certificates 128 400 34 seed frames last)
    (readouts : ∀ b∈bs, Receipts b seed frames last) : HoldsAt n := by
  have nonempty : bs≠[] := by
    rintro rfl
    exact (by decide : ¬4992=31296) (of_decide_eq_true scan)
  exact holdsAt_of_receipts_on le_rfl nonempty scan band mass seedBound replay readouts

#print axioms hit
#print axioms holdsAt_of_ready_fee_mass
#print axioms holdsAt_of_ready_quotes
#print axioms quote_of_ready_address_reads
#print axioms holdsAt_of_ready_address_reads
#print axioms holdsAt_of_ready_receipt
#print axioms holdsAt_of_certified_rows
#print axioms holdsAt_of_receipts_on
#print axioms holdsAt_of_receipts

end OppermannP2.HalfTerminalQuadratic.Shared.Restart
