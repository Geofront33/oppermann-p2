import OppermannP2.Analytic.D9RunTable653
import OppermannP2.Analytic.D9RunTableDual653
import OppermannP2.Analytic.D9TerminalNumbers653
import OppermannP2.Analytic.D9QuarterPairs653
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H653

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers653
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2626) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2612≤first) (earlier : first≤a)
    (last : a<2626) :
    (∑ i∈Ico 299 320,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1278 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7105) (first:=first) (h:=a)
      (Y:=1278) (split:=299) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2612) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2612≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 299) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1278)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry653.checked Registry653.lookup Registry653.packedPrice
    Registry653.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 299,spatialAt a i:ℕ):ℝ) ≤
      (93900000000:ℝ)*quarterSlowRatio^(a-2612)+(32810000000:ℝ)*quarterFastRatio^(a-2612)+462 := by
  have cap : (∑ i∈Ico 70 299,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤126710000000 := by
    calc
      _ = ∑ i∈Ico 70 299,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry653.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 32810000000 ≤ ∑ i∈Ico 70 299,runFastSpatial i :=
    (by decide : 32810000000 ≤ 32810000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 299) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2612) 126710000000 32810000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2615_eq : rough 2615 = 8762642604915 := by decide +kernel

private theorem top2615_eq : top 2615 = 184918584230 := by decide +kernel

private theorem margin2615_left :
    1449000000 < quarterEnvelopeMargin 8762642604915 1278 2612 8128556792001
      184918584230 1 66209229526 93900000000 32810000000 462 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2615_right :
    1449000000 < quarterEnvelopeMargin 8762642604915 1278 2612 8128556792001
      184918584230 1 66209229526 93900000000 32810000000 462 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2618_eq : rough 2618 = 8763242700227 := by decide +kernel

private theorem top2618_eq : top 2618 = 181171228901 := by decide +kernel

private theorem margin2618_left :
    1449000000 < quarterEnvelopeMargin 8763242700227 1278 2612 8128556792001
      181171228901 1 66209229526 93900000000 32810000000 462 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2618_right :
    1449000000 < quarterEnvelopeMargin 8763242700227 1278 2612 8128556792001
      181171228901 1 66209229526 93900000000 32810000000 462 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2622_eq : rough 2622 = 8763832562483 := by decide +kernel

private theorem top2622_eq : top 2622 = 177589150544 := by decide +kernel

private theorem margin2622_left :
    1449000000 < quarterEnvelopeMargin 8763832562483 1278 2612 8128556792001
      177589150544 1 66209229526 93900000000 32810000000 462 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2622_right :
    1449000000 < quarterEnvelopeMargin 8763832562483 1278 2612 8128556792001
      177589150544 1 66209229526 93900000000 32810000000 462 (11:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2624_eq : rough 2624 = 8764123708586 := by decide +kernel

private theorem top2624_eq : top 2624 = 175856490733 := by decide +kernel

private theorem margin2624_left :
    1449000000 < quarterEnvelopeMargin 8764123708586 1278 2612 8128556792001
      175856490733 1 70163051209 93900000000 32810000000 462 (12:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2624_right :
    1449000000 < quarterEnvelopeMargin 8764123708586 1278 2612 8128556792001
      175856490733 1 70163051209 93900000000 32810000000 462 (13:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2612≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2626)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1278*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1278 m)
    (leftMargin : (1449000000:ℝ) < quarterEnvelopeMargin B 1278 2612 8128556792001
      T 1 F 93900000000 32810000000 462 (first-2612:ℕ))
    (rightMargin : (1449000000:ℝ) < quarterEnvelopeMargin B 1278 2612 8128556792001
      T 1 F 93900000000 32810000000 462 (past-1-2612:ℕ)) : HoldsAt n := by
  have last : a<2626 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2612≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2612 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1278) (anchor:=2612)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8128556792001) (late:=T) (squares:=1)
    (refund:=F) (slow:=93900000000) (fast:=32810000000) (rounding:=462) (reserve:=1449000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1449000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1278/scale:ℕ):ℤ) -
      ((8128556792001+(∑ i∈Ico 70 299,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1278) («width»:=28913) (offset:=scoreOffset a) (split:=299)
    (F:=F) (B:=B) (H:=8128556792001) (S:=∑ i∈Ico 70 299,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1278-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2615≤a) (last : a<2626)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2618 : a<2618
  · refine verified_panel (first:=2615) (past:=2618) (B:=8762642604915) (T:=184918584230) (F:=66209229526)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2615_eq top2615_eq ?_ margin2615_left margin2615_right
    intro A large one
    exact refund2615 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2615≤a)).trans lo) (by omega)
  by_cases before2622 : a<2622
  · refine verified_panel (first:=2618) (past:=2622) (B:=8763242700227) (T:=181171228901) (F:=66209229526)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2618_eq top2618_eq ?_ margin2618_left margin2618_right
    intro A large one
    exact refund2615 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2615≤a)).trans lo) (by omega)
  by_cases before2624 : a<2624
  · refine verified_panel (first:=2622) (past:=2624) (B:=8763832562483) (T:=177589150544) (F:=66209229526)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2622_eq top2622_eq ?_ margin2622_left margin2622_right
    intro A large one
    exact refund2615 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2615≤a)).trans lo) (by omega)
  refine verified_panel (first:=2624) (past:=2626) (B:=8764123708586) (T:=175856490733) (F:=70163051209)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2624_eq top2624_eq ?_ margin2624_left margin2624_right
  intro A large one
  exact refund2623 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2623≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2615≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2626) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H653
