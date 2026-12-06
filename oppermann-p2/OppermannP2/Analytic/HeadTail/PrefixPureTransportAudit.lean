import OppermannP2.Analytic.HeadTail.PrefixAssemblyAudit
import OppermannP2.Analytic.HeadTail.PrefixPacketAudit
import OppermannP2.Analytic.HeadTail.PrefixRankAudit

/-! Exact rectangular support of the uncrossed marked contribution. Its
only joint test is whether the row rank is below the marked column cap. -/

namespace OppermannP2.PrefixPureTransport

open Finset Real TentTailCount PrefixAssembly PrefixPhysical ScoreSievePhysical
open ScoreSievePhysicalAxes ScoreSievePhysicalPackets ScoreSieveWordMasks
open ScoreSieveShiftedAssembly ScoreSieveDyadicBudget ScoreSieveShiftedMass
open EulerScoreLaw (charge law)
open LegendreP2.FullScore (Cell)
open LegendreP2.NestedWeights (accepted)
open LegendreP2.Comparison (Bounded)
open private transport_lt from OppermannP2.Analytic.ScoreSieveWordMasksTransport

noncomputable section

def rows (n : ℕ) (k : Cell) : Finset ℕ := by
  classical
  exact (oddAxis k.1).filter (fun m => rowOK n m ∧ ((rowWord m).map PrefixPhysical.cost).sum < target n)

def columns (n : ℕ) (k : Cell) : Finset ℕ := (oddAxis k.2) ∩ markedPrimes (logReference n)

private theorem row_ordinary {n m : ℕ} (valid : rowOK n m) (q : ℕ) (hq : q ∈ rowWord m) :
    q ∈ ordinarySet (reference n) := valid.2.2 (by simpa [rowWord] using hq)

private theorem marked_readback {n c : ℕ} (hp : c ∈ markedPrimes (logReference n)) :
    mark n c = c ∧ columnWord n c = [] := by
  have data := mem_markedPrimes.mp hp
  have outside : c ∉ ordinarySet (reference n) := by
    intro hc
    have low := data.2.1
    change exp ((31/250:ℝ)*logReference n) ≤ (c:ℝ) at low
    exact (mem_ordinarySet.mp hc).2.2.not_ge low
  have factors : c.primeFactors = {c} := by
    ext p
    constructor
    · intro h
      have pq := Nat.prime_of_mem_primeFactors h
      exact mem_singleton.mpr ((data.1.dvd_iff_eq pq.ne_one).mp (Nat.dvd_of_mem_primeFactors h)).symm
    · intro h
      rw [mem_singleton.mp h]
      exact data.1.mem_primeFactors_self
  have dis : Disjoint ({c} : Finset ℕ) (ordinarySet (reference n)) := by
    exact disjoint_left.mpr (fun p hm hm' => outside (mem_singleton.mp hm ▸ hm'))
  exact ⟨by rw [mark, factors, sdiff_eq_left.mpr dis]; simp [product],
    by rw [columnWord, factors, disjoint_iff_inter_eq_empty.mp dis]; simp⟩

private theorem rank_readback {n m c s : ℕ} {terminal : ℕ → ℤ} (rowValid : rowOK n m)
    (hp : c ∈ markedPrimes (logReference n))
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q) :
    let p := mark n c
    accepted (fun l q => l - charge q) (fun l q => terminal q < l)
      (capAt (ScoreSieveLevels.base (logReference n) - s)
        (fun q => ScoreSieveLevels.marked (logReference n) q - s) p : ℤ)
      (markChecked p) (rowWord m ++ columnWord n c) ↔
      rank terminal charge true (rowWord m) ≤ ScoreSieveLevels.marked (logReference n) c - s := by
  dsimp only
  obtain ⟨markEq, empty⟩ := marked_readback hp
  have ne1 := (mem_markedPrimes.mp hp).1.ne_one
  have scores (q : ℕ) (hq : q ∈ rowWord m) : 0 ≤ charge q ∧ 0 ≤ terminal q := by
    have ord := row_ordinary rowValid q hq
    obtain ⟨w, wp, hw⟩ := choices q ord
    have charge0 : 0 ≤ charge q := by unfold charge; positivity
    have lo := EulerScoreLaw.terminal_support (mem_ordinarySet.mp ord).2.1 hw wp
    exact ⟨charge0, by omega⟩
  rw [markEq, empty, List.append_nil]
  simp only [capAt, markChecked, ite_eq_right ne1, ne_eq, decide_not, decide_eq_false_iff_not.mpr ne1, Bool.not_false]
  rw [accepted_iff_rank scores, Int.toNat_natCast]

/-- Projected pure rows and marked columns form the full rectangle once
the single rank test is imposed. -/
theorem active_iff {n s : ℕ} {terminal : ℕ → ℤ} {k : Cell} {m c : ℕ}
    (large : 3 ≤ cutoff n) (height : 1000 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (live : (1/10:ℝ)*logReference n ≤ (k.2:ℝ)*log 2)
    (hm : m ∈ oddAxis k.1) (hc : c ∈ oddAxis k.2) :
    (m,c) ∈ branchSupport n terminal s .pure ↔
      m ∈ rows n k ∧ c ∈ columns n k ∧
        rank terminal charge true (rowWord m) ≤ ScoreSieveLevels.marked (logReference n) c - s := by
  let a := decode (ordinarySet (reference n)) (m,c)
  have scale := (mem_oddAxis.mp hc).1
  have live' : ¬ (c.log2:ℝ)*log 2 < (1/10:ℝ)*logReference n := by rw [scale]; exact not_lt_of_ge live
  have notOne : c ≠ 1 := by
    intro unit
    apply live'
    rw [unit, show Nat.log2 1 = 0 by decide, Nat.cast_zero, zero_mul]
    linarith only [height]
  have tp : 0 < target n := by unfold target; linarith only [height]
  have branch_eq : branchOf n (m,c) = .pure ↔ ((rowWord m).map PrefixPhysical.cost).sum < target n := by
    unfold branchOf
    dsimp only [Prod.fst, Prod.snd]
    rw [ite_eq_right live']
    change (if target n ≤ ((rowWord m).map PrefixPhysical.cost).sum then Branch.crossed else Branch.pure) = _ ↔ _
    by_cases h : target n ≤ ((rowWord m).map PrefixPhysical.cost).sum <;> simp [h, lt_of_not_ge]
  constructor
  · intro active
    obtain ⟨hs, hb⟩ := mem_filter.mp active
    obtain ⟨readback, sqM, sqC⟩ := local_of_support large choices hs
    have past : ((rowWord m).map PrefixPhysical.cost).sum < target n := branch_eq.mp hb
    have rowValid : rowOK n m := ⟨Nat.pos_of_ne_zero sqM.ne_zero, sqM,
      fun q hq => readback.2.1 (mem_union_left a.2.2 hq)⟩
    have sel : PrefixSplit.takeTo (target n) ((rowWord m ++ columnWord n c).map PrefixPhysical.cost) =
        (rowWord m).map PrefixPhysical.cost := readback.2.2.2.2.1
    have empty : columnWord n c = [] := by
      rcases (PrefixPacket.selector_local tp _ _).mp sel with h | h
      · exact (past.not_ge h.2).elim
      · exact h.2
    have markEq := PrefixPacket.column_only_mark rowValid ⟨Nat.pos_of_ne_zero sqC.ne_zero,sqC⟩ empty
    have legal : mark n c ∈ insert 1 (markedPrimes (logReference n)) := readback.1
    rw [markEq] at legal
    have hp := (mem_insert.mp legal).resolve_left notOne
    have pass := (rank_readback (s := s) rowValid hp choices).mp readback.2.2.2.2.2
    exact ⟨mem_filter.mpr ⟨hm,rowValid,past⟩, mem_inter.mpr ⟨hc,hp⟩, pass⟩
  · rintro ⟨hr, hcol, hRank⟩
    obtain ⟨_, rowValid, past⟩ := mem_filter.mp hr
    have hp := (mem_inter.mp hcol).2
    obtain ⟨markEq, empty⟩ := marked_readback hp
    have col_nil : a.2.2 = ∅ := by
      have cols := primeWord_toFinset a.2.2
      change (columnWord n c).toFinset = _ at cols
      simpa only [empty, List.toFinset_nil] using cols.symm
    have sel := (PrefixPacket.selector_local tp (rowWord m) (columnWord n c)).mpr (Or.inr ⟨past,empty⟩)
    have ordered := key_order_of_prime_order choices (row_ordinary rowValid) (pairwise_sort _ (· ≥ ·))
    have levels := (rank_readback (s := s) rowValid hp choices).mpr hRank
    have readback : PrefixPhysical.LocalPair n terminal (ScoreSieveLevels.base (logReference n) - s)
        (fun q => ScoreSieveLevels.marked (logReference n) q - s) (target n) a := by
      refine ⟨?_, ?_, ?_, ?_, sel, levels⟩
      · change mark n c ∈ insert 1 (markedPrimes (logReference n))
        rw [markEq]
        exact mem_insert_of_mem hp
      · rw [col_nil, union_empty]
        exact rowValid.2.2
      · rw [col_nil]
        exact disjoint_empty_right _
      · change (rowWord m ++ columnWord n c).Pairwise _
        simpa only [empty, List.append_nil] using ordered
    have mem := physical_support_iff_local (n := n) (k := (m,c)) (target := target n)
      (baseCap := ScoreSieveLevels.base (logReference n) - s)
      (markCap := fun q => ScoreSieveLevels.marked (logReference n) q - s) large choices
    dsimp only at mem
    exact mem_filter.mpr ⟨mem.mpr ⟨readback, (encode_decode_iff_squarefree _ _).mpr
      ⟨rowValid.2.1, (mem_markedPrimes.mp hp).1.squarefree⟩⟩, branch_eq.mpr past⟩

private def signedRow (m : ℕ) : ℝ := (-1:ℝ)^m.primeFactors.card
private def signedColumn (n c : ℕ) : ℝ := -markWeight (logReference n) c

private theorem payoff_eq {n A B s : ℕ} {terminal : ℕ → ℤ} {m c : ℕ}
    (large : 3 ≤ cutoff n) (hp : c ∈ markedPrimes (logReference n))
    (hit : (m,c) ∈ support n terminal s) :
    payoff n A B terminal m c = signedRow m * signedColumn n c * ScoreSieveOddTent.discrepancy (B-A) A (m*c) := by
  let a := decode (ordinarySet (reference n)) (m,c)
  have active : a ∈ source n terminal s :=
    ((mem_physicalSupport (fun _ h => admissible_at large (by exact h)) (ordinarySet_primes _)).mp hit).1
  obtain ⟨markEq, empty⟩ := marked_readback hp
  have col_nil : a.2.2 = ∅ := by
    have cols := primeWord_toFinset a.2.2
    change (columnWord n c).toFinset = _ at cols
    simpa only [empty, List.toFinset_nil] using cols.symm
  unfold payoff
  change weightAt (reference n) (PrefixPhysical.prefixSelector (target n)) (actualKey terminal) a * _ = _
  rw [weight_at_factorized active]
  change a.1 = c at markEq
  rw [markEq, col_nil]
  simp only [card_empty, pow_zero, image_empty, inter_empty, prod_empty, mul_one]
  rw [markCoefficient, ite_eq_right (mem_markedPrimes.mp hp).1.ne_one]
  change signedColumn n c * signedRow m * _ = _
  ac_rfl

/-- The exact signed pure box at any shift. -/
theorem fixed_sum {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell}
    (large : 3 ≤ cutoff n) (height : 1000 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (live : (1/10:ℝ)*logReference n ≤ (k.2:ℝ)*log 2) :
    boxPiece n A B terminal s .pure k = ∑ m ∈ rows n k, ∑ c ∈ columns n k,
      if rank terminal charge true (rowWord m) ≤ ScoreSieveLevels.marked (logReference n) c - s then
        signedRow m * signedColumn n c * ScoreSieveOddTent.discrepancy (B-A) A (m*c) else 0 := by
  classical
  have col_eq : columns n k = (oddAxis k.2).filter (fun c => c ∈ markedPrimes (logReference n)) := by
    ext c
    simp [columns]
  unfold boxPiece
  simp_rw [rows, col_eq, sum_filter]
  apply sum_congr rfl
  intro m hm
  by_cases hrow : rowOK n m ∧ ((rowWord m).map PrefixPhysical.cost).sum < target n
  · rw [ite_eq_left hrow]
    apply sum_congr rfl
    intro c hc
    have exactSupport := active_iff (s := s) (terminal := terminal) large height choices live hm hc
    have rowMem : m ∈ rows n k := mem_filter.mpr ⟨hm,hrow⟩
    by_cases colPrime : c ∈ markedPrimes (logReference n)
    · rw [ite_eq_left colPrime]
      have colMem : c ∈ columns n k := mem_inter.mpr ⟨hc,colPrime⟩
      by_cases rankOk : rank terminal charge true (rowWord m) ≤ ScoreSieveLevels.marked (logReference n) c - s
      · have actual := exactSupport.mpr ⟨rowMem,colMem,rankOk⟩
        rw [ite_eq_left actual, ite_eq_left rankOk, payoff_eq large colPrime (mem_filter.mp actual).1]
      · rw [ite_eq_right (fun h => rankOk (exactSupport.mp h).2.2), ite_eq_right rankOk]
    · rw [ite_eq_right colPrime, ite_eq_right (fun h => colPrime (mem_inter.mp (exactSupport.mp h).2.1).2)]
  · rw [ite_eq_right hrow]
    apply sum_eq_zero
    intro c hc
    refine ite_eq_right fun hit => hrow ?_
    exact (mem_filter.mp ((active_iff large height choices live hm hc).mp hit).1).2

private theorem fixed_price {n A B s : ℕ} {terminal : ℕ → ℤ} {k : Cell} {S : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (large : 3 ≤ cutoff n) (height : 1262 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (live : (1/10:ℝ)*logReference n ≤ (k.2:ℝ)*log 2) (nonneg : 0 ≤ S)
    (kernel : Bounded (rows n k) (columns n k)
      (fun m c => (ScoreSieveOddTent.discrepancy (B-A) A (m*c) : ℂ)) S) :
    |boxPiece n A B terminal s .pure k| ≤ 0.74 * ScoreSieveWordMasks.comparisonCost (1104*logReference n) * S := by
  have low : 1000 ≤ logReference n := by linarith only [height]
  let _ : NeZero (addrSize n) := ⟨(addrSize_pos low).ne'⟩
  let R (m : ℕ) := clipped n (rank terminal charge true (rowWord m))
  let C (c : ℕ) := clipped n (ScoreSieveLevels.marked (logReference n) c - s + 1)
  have mask := transport_lt kernel nonneg (padding low) R C (fun _ => clipped_lt low _) (fun _ => clipped_lt low _)
  have pass (m : ℕ) (hm : m ∈ rows n k) (c : ℕ) (hc : c ∈ columns n k) : R m < C c ↔
      rank terminal charge true (rowWord m) ≤ ScoreSieveLevels.marked (logReference n) c - s := by
    obtain ⟨_, rowValid, below⟩ := mem_filter.mp hm
    have hp := (mem_inter.mp hc).2
    have sel := (PrefixPacket.selector_local (target := target n) (by unfold target; linarith only [height])
      (rowWord m) []).mpr (Or.inr ⟨below,rfl⟩)
    rw [target, show (7/80:ℝ) = 0.0875 by norm_num] at sel
    have rd := (PrefixRank.short_rank_caps theta height (row_ordinary rowValid)
      (fun q hq => choices q (row_ordinary rowValid q hq)) sel true).1
    have markCap := (PrefixRank.marked_shift_fits height hp).2
    have pad := size_ok (by exact low)
    change ScoreSieveLevels.marked (logReference n) c ≤ levelMax n at markCap
    dsimp only [R,C,clipped]
    rw [min_eq_right (by omega), min_eq_right (by omega)]
    omega
  let a (m : ℕ) : ℂ := (signedRow m : ℝ)
  let b (c : ℕ) : ℂ := (signedColumn n c / 0.74 : ℝ)
  have anorm (m : ℕ) (_ : m ∈ rows n k) : ‖a m‖ ≤ 1 := by
    simp [a, signedRow]
  have bnorm (c : ℕ) (hc : c ∈ columns n k) : ‖b c‖ ≤ 1 := by
    have limits := markWeight_bounds (by linarith only [height]) (mem_inter.mp hc).2
    dsimp only [b]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, signedColumn, abs_neg, abs_of_pos limits.1]
    norm_num only [abs_of_nonneg (by norm_num : (0:ℝ)≤0.74)]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith only [limits.2])
  have uniform := mask a b anorm bnorm
  have actual : (boxPiece n A B terminal s .pure k : ℂ) = (0.74:ℂ)*
      ∑ m ∈ rows n k, ∑ c ∈ columns n k, a m*b c*((bit (R m < C c):ℂ) *
        (ScoreSieveOddTent.discrepancy (B-A) A (m*c):ℂ)) := by
    rw [fixed_sum large low choices live]
    push_cast
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro c hc
    rw [bit, pass m hm c hc]
    split_ifs <;> simp [a,b] <;> ring
  have priced := mul_le_mul_of_nonneg_left uniform (by norm_num : (0:ℝ)≤0.74)
  have magnitude : ‖(0.74:ℂ)‖ = 0.74 := by
    rw [show (0.74:ℂ) = ((0.74:ℝ):ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [← Real.norm_eq_abs, ← Complex.norm_real, actual, norm_mul, magnitude]
  simpa only [mul_assoc] using priced

/-- The pure marked rectangle pays just one comparison, even after taking
the common shift average. -/
theorem averaged_price {n A B : ℕ} {terminal : ℕ → ℤ} {k : Cell} {S : ℝ}
    (theta : LegendreP2.DyadicPrimeMass.Theta4) (large : 3 ≤ cutoff n) (height : 1262 ≤ logReference n)
    (choices : ∀ q ∈ ordinarySet (reference n), ∃ w > 0, (terminal q,w) ∈ law q)
    (hk : k ∈ boxes n terminal .pure) (nonneg : 0 ≤ S)
    (kernel : Bounded (rows n k) (columns n k)
      (fun m c => (ScoreSieveOddTent.discrepancy (B-A) A (m*c) : ℂ)) S) :
    |averagedBox n A B terminal .pure k| ≤ 0.74 * ScoreSieveWordMasks.comparisonCost (1104*logReference n) * S := by
  have low : 1000 ≤ logReference n := by linarith only [height]
  have bound : 0.123 * logReference n ≤ (k.2:ℝ)*log 2 := (geometry_of_boxes large low choices hk).2.2.2.2
  have live : (1/10:ℝ)*logReference n ≤ (k.2:ℝ)*log 2 := by linarith only [bound, height]
  have Wpos : 0 < shiftWidth (logReference n) := by simp [shiftWidth]
  have price (s : ℕ) := fixed_price (s := s) theta large height choices live nonneg kernel
  unfold averagedBox
  apply abs_le.mpr
  constructor
  · rw [← mean_const Wpos (-(0.74 * ScoreSieveWordMasks.comparisonCost (1104*logReference n) * S))]
    exact mean_mono fun u _ v _ => (abs_le.mp (price (u+v))).1
  · rw [← mean_const Wpos (0.74 * ScoreSieveWordMasks.comparisonCost (1104*logReference n) * S)]
    exact mean_mono fun u _ v _ => (abs_le.mp (price (u+v))).2

#print axioms active_iff
#print axioms fixed_sum
#print axioms averaged_price

end
end OppermannP2.PrefixPureTransport
