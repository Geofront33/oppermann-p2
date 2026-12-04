import OppermannP2.Analytic.D9RunTable647
import OppermannP2.Analytic.D9RunTableDual647
import OppermannP2.Analytic.D9TerminalNumbers647
import OppermannP2.Analytic.D9QuarterPairs647
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H647

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers647
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2595) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2588≤first) (earlier : first≤a)
    (last : a<2595) :
    (∑ i∈Ico 295 316,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1262 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7104) (first:=first) (h:=a)
      (Y:=1262) (split:=295) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2588) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2588≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 295) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1262)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry647.checked Registry647.lookup Registry647.packedPrice
    Registry647.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 295,spatialAt a i:ℕ):ℝ) ≤
      (65000000000:ℝ)*quarterSlowRatio^(a-2588)+(22300000000:ℝ)*quarterFastRatio^(a-2588)+454 := by
  have cap : (∑ i∈Ico 70 295,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤87300000000 := by
    calc
      _ = ∑ i∈Ico 70 295,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry647.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 22300000000 ≤ ∑ i∈Ico 70 295,runFastSpatial i :=
    (by decide : 22300000000 ≤ 22300000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 295) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2588) 87300000000 22300000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2588_eq : rough 2588 = 8758480553320 := by decide +kernel

private theorem top2588_eq : top 2588 = 184035279402 := by decide +kernel

private theorem margin2588_left :
    60000000 < quarterEnvelopeMargin 8758480553320 1262 2588 8090283577990
      184035279402 1 56251355806 65000000000 22300000000 454 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2588_right :
    60000000 < quarterEnvelopeMargin 8758480553320 1262 2588 8090283577990
      184035279402 1 56251355806 65000000000 22300000000 454 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2590_eq : rough 2590 = 8758817427677 := by decide +kernel

private theorem top2590_eq : top 2590 = 182218036504 := by decide +kernel

private theorem margin2590_left :
    60000000 < quarterEnvelopeMargin 8758817427677 1262 2588 8090283577990
      182218036504 1 56251355806 65000000000 22300000000 454 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2590_right :
    60000000 < quarterEnvelopeMargin 8758817427677 1262 2588 8090283577990
      182218036504 1 56251355806 65000000000 22300000000 454 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2592_eq : rough 2592 = 8759151431441 := by decide +kernel

private theorem top2592_eq : top 2592 = 180440308946 := by decide +kernel

private theorem margin2592_left :
    60000000 < quarterEnvelopeMargin 8759151431441 1262 2588 8090283577990
      180440308946 1 58035145155 65000000000 22300000000 454 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2592_right :
    60000000 < quarterEnvelopeMargin 8759151431441 1262 2588 8090283577990
      180440308946 1 58035145155 65000000000 22300000000 454 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2594_eq : rough 2594 = 8759482588151 := by decide +kernel

private theorem top2594_eq : top 2594 = 178701134633 := by decide +kernel

private theorem margin2594_left :
    60000000 < quarterEnvelopeMargin 8759482588151 1262 2588 8090283577990
      178701134633 1 58035145155 65000000000 22300000000 454 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2594_right :
    60000000 < quarterEnvelopeMargin 8759482588151 1262 2588 8090283577990
      178701134633 1 58035145155 65000000000 22300000000 454 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2588≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2595)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1262*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1262 m)
    (leftMargin : (60000000:ℝ) < quarterEnvelopeMargin B 1262 2588 8090283577990
      T 1 F 65000000000 22300000000 454 (first-2588:ℕ))
    (rightMargin : (60000000:ℝ) < quarterEnvelopeMargin B 1262 2588 8090283577990
      T 1 F 65000000000 22300000000 454 (past-1-2588:ℕ)) : HoldsAt n := by
  have last : a<2595 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2588≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2588 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1262) (anchor:=2588)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8090283577990) (late:=T) (squares:=1)
    (refund:=F) (slow:=65000000000) (fast:=22300000000) (rounding:=454) (reserve:=60000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<60000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1262/scale:ℕ):ℤ) -
      ((8090283577990+(∑ i∈Ico 70 295,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1262) («width»:=28913) (offset:=scoreOffset a) (split:=295)
    (F:=F) (B:=B) (H:=8090283577990) (S:=∑ i∈Ico 70 295,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1262-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2588≤a) (last : a<2595)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2590 : a<2590
  · refine verified_panel (first:=2588) (past:=2590) (B:=8758480553320) (T:=184035279402) (F:=56251355806)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2588_eq top2588_eq ?_ margin2588_left margin2588_right
    intro A large one
    exact refund2588 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2588≤a)).trans lo) (by omega)
  by_cases before2592 : a<2592
  · refine verified_panel (first:=2590) (past:=2592) (B:=8758817427677) (T:=182218036504) (F:=56251355806)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2590_eq top2590_eq ?_ margin2590_left margin2590_right
    intro A large one
    exact refund2588 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2588≤a)).trans lo) (by omega)
  by_cases before2594 : a<2594
  · refine verified_panel (first:=2592) (past:=2594) (B:=8759151431441) (T:=180440308946) (F:=58035145155)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2592_eq top2592_eq ?_ margin2592_left margin2592_right
    intro A large one
    exact refund2592 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2592≤a)).trans lo) (by omega)
  refine verified_panel (first:=2594) (past:=2595) (B:=8759482588151) (T:=178701134633) (F:=58035145155)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2594_eq top2594_eq ?_ margin2594_left margin2594_right
  intro A large one
  exact refund2592 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2592≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2588≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2595) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H647
