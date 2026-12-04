import OppermannP2.Analytic.D9RunTable651
import OppermannP2.Analytic.D9RunTableDual651
import OppermannP2.Analytic.D9TerminalNumbers651
import OppermannP2.Analytic.D9QuarterPairs651
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H651

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers651
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2615) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2604≤first) (earlier : first≤a)
    (last : a<2615) :
    (∑ i∈Ico 297 318,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1270 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7102) (first:=first) (h:=a)
      (Y:=1270) (split:=297) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2604) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2604≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 297) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1270)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry651.checked Registry651.lookup Registry651.packedPrice
    Registry651.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 297,spatialAt a i:ℕ):ℝ) ≤
      (73400000000:ℝ)*quarterSlowRatio^(a-2604)+(25080000000:ℝ)*quarterFastRatio^(a-2604)+458 := by
  have cap : (∑ i∈Ico 70 297,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤98480000000 := by
    calc
      _ = ∑ i∈Ico 70 297,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry651.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 25080000000 ≤ ∑ i∈Ico 70 297,runFastSpatial i :=
    (by decide : 25080000000 ≤ 25090000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 297) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2604) 98480000000 25080000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2604_eq : rough 2604 = 8761096475322 := by decide +kernel

private theorem top2604_eq : top 2604 = 181675245177 := by decide +kernel

private theorem margin2604_left :
    230000000 < quarterEnvelopeMargin 8761096475322 1270 2604 8091139655205
      181675245177 1 62483605742 73400000000 25080000000 458 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2604_right :
    230000000 < quarterEnvelopeMargin 8761096475322 1270 2604 8091139655205
      181675245177 1 62483605742 73400000000 25080000000 458 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2610_eq : rough 2610 = 8762032106648 := by decide +kernel

private theorem top2610_eq : top 2610 = 176409365441 := by decide +kernel

private theorem margin2610_left :
    230000000 < quarterEnvelopeMargin 8762032106648 1270 2604 8091139655205
      176409365441 1 62483605742 73400000000 25080000000 458 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2610_right :
    230000000 < quarterEnvelopeMargin 8762032106648 1270 2604 8091139655205
      176409365441 1 62483605742 73400000000 25080000000 458 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2612_eq : rough 2612 = 8762338666871 := by decide +kernel

private theorem top2612_eq : top 2612 = 174729504086 := by decide +kernel

private theorem margin2612_left :
    230000000 < quarterEnvelopeMargin 8762338666871 1270 2604 8091139655205
      174729504086 1 66313665536 73400000000 25080000000 458 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2612_right :
    230000000 < quarterEnvelopeMargin 8762338666871 1270 2604 8091139655205
      174729504086 1 66313665536 73400000000 25080000000 458 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2614_eq : rough 2614 = 8762642604915 := by decide +kernel

private theorem top2614_eq : top 2614 = 173085429590 := by decide +kernel

private theorem margin2614_left :
    230000000 < quarterEnvelopeMargin 8762642604915 1270 2604 8091139655205
      173085429590 1 66313665536 73400000000 25080000000 458 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2614_right :
    230000000 < quarterEnvelopeMargin 8762642604915 1270 2604 8091139655205
      173085429590 1 66313665536 73400000000 25080000000 458 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2604≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2615)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1270*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1270 m)
    (leftMargin : (230000000:ℝ) < quarterEnvelopeMargin B 1270 2604 8091139655205
      T 1 F 73400000000 25080000000 458 (first-2604:ℕ))
    (rightMargin : (230000000:ℝ) < quarterEnvelopeMargin B 1270 2604 8091139655205
      T 1 F 73400000000 25080000000 458 (past-1-2604:ℕ)) : HoldsAt n := by
  have last : a<2615 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2604≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2604 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1270) (anchor:=2604)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8091139655205) (late:=T) (squares:=1)
    (refund:=F) (slow:=73400000000) (fast:=25080000000) (rounding:=458) (reserve:=230000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<230000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1270/scale:ℕ):ℤ) -
      ((8091139655205+(∑ i∈Ico 70 297,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1270) («width»:=28913) (offset:=scoreOffset a) (split:=297)
    (F:=F) (B:=B) (H:=8091139655205) (S:=∑ i∈Ico 70 297,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1270-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (spatialAt_sound hn side (anchorUsed.trans loHeight) lower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact credit A large left

private theorem verified_score_cell {n a : ℕ} (first : 2604≤a) (last : a<2615)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2610 : a<2610
  · refine verified_panel (first:=2604) (past:=2610) (B:=8761096475322) (T:=181675245177) (F:=62483605742)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2604_eq top2604_eq ?_ margin2604_left margin2604_right
    intro A large one
    exact refund2604 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2604≤a)).trans lo) (by omega)
  by_cases before2612 : a<2612
  · refine verified_panel (first:=2610) (past:=2612) (B:=8762032106648) (T:=176409365441) (F:=62483605742)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2610_eq top2610_eq ?_ margin2610_left margin2610_right
    intro A large one
    exact refund2604 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2604≤a)).trans lo) (by omega)
  by_cases before2614 : a<2614
  · refine verified_panel (first:=2612) (past:=2614) (B:=8762338666871) (T:=174729504086) (F:=66313665536)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2612_eq top2612_eq ?_ margin2612_left margin2612_right
    intro A large one
    exact refund2612 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2612≤a)).trans lo) (by omega)
  refine verified_panel (first:=2614) (past:=2615) (B:=8762642604915) (T:=173085429590) (F:=66313665536)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2614_eq top2614_eq ?_ margin2614_left margin2614_right
  intro A large one
  exact refund2612 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2612≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2604≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2615) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H651
