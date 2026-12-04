import OppermannP2.Analytic.D9RunTable666
import OppermannP2.Analytic.D9RunTableDual666
import OppermannP2.Analytic.D9TerminalNumbers666
import OppermannP2.Analytic.D9QuarterPairs666
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H666

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers666
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2682) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2664≤first) (earlier : first≤a)
    (last : a<2682) :
    (∑ i∈Ico 306 327,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1306 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7105) (first:=first) (h:=a)
      (Y:=1306) (split:=306) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2664) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2664≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 306) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1306)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry666.checked Registry666.lookup Registry666.packedPrice
    Registry666.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 306,spatialAt a i:ℕ):ℝ) ≤
      (87490000000:ℝ)*quarterSlowRatio^(a-2664)+(32060000000:ℝ)*quarterFastRatio^(a-2664)+476 := by
  have cap : (∑ i∈Ico 70 306,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤119550000000 := by
    calc
      _ = ∑ i∈Ico 70 306,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry666.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 32060000000 ≤ ∑ i∈Ico 70 306,runFastSpatial i :=
    (by decide : 32060000000 ≤ 32060000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 306) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2664) 119550000000 32060000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2664_eq : rough 2664 = 8769448775880 := by decide +kernel

private theorem top2664_eq : top 2664 = 182606848130 := by decide +kernel

private theorem margin2664_left :
    1300000000 < quarterEnvelopeMargin 8769448775880 1306 2664 8193561944749
      182606848130 1 87776645536 87490000000 32060000000 476 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2664_right :
    1300000000 < quarterEnvelopeMargin 8769448775880 1306 2664 8193561944749
      182606848130 1 87776645536 87490000000 32060000000 476 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2674_eq : rough 2674 = 8770642063731 := by decide +kernel

private theorem top2674_eq : top 2674 = 173329955336 := by decide +kernel

private theorem margin2674_left :
    1300000000 < quarterEnvelopeMargin 8770642063731 1306 2664 8193561944749
      173329955336 1 87776645536 87490000000 32060000000 476 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2674_right :
    1300000000 < quarterEnvelopeMargin 8770642063731 1306 2664 8193561944749
      173329955336 1 87776645536 87490000000 32060000000 476 (13:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2678_eq : rough 2678 = 8771105045071 := by decide +kernel

private theorem top2678_eq : top 2678 = 169902599815 := by decide +kernel

private theorem margin2678_left :
    1300000000 < quarterEnvelopeMargin 8771105045071 1306 2664 8193561944749
      169902599815 1 95991523627 87490000000 32060000000 476 (14:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2678_right :
    1300000000 < quarterEnvelopeMargin 8771105045071 1306 2664 8193561944749
      169902599815 1 95991523627 87490000000 32060000000 476 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2680_eq : rough 2680 = 8771333531431 := by decide +kernel

private theorem top2680_eq : top 2680 = 168244785847 := by decide +kernel

private theorem margin2680_left :
    1300000000 < quarterEnvelopeMargin 8771333531431 1306 2664 8193561944749
      168244785847 1 95991523627 87490000000 32060000000 476 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2680_right :
    1300000000 < quarterEnvelopeMargin 8771333531431 1306 2664 8193561944749
      168244785847 1 95991523627 87490000000 32060000000 476 (17:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2664≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2682)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1306*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1306 m)
    (leftMargin : (1300000000:ℝ) < quarterEnvelopeMargin B 1306 2664 8193561944749
      T 1 F 87490000000 32060000000 476 (first-2664:ℕ))
    (rightMargin : (1300000000:ℝ) < quarterEnvelopeMargin B 1306 2664 8193561944749
      T 1 F 87490000000 32060000000 476 (past-1-2664:ℕ)) : HoldsAt n := by
  have last : a<2682 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2664≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2664 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1306) (anchor:=2664)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8193561944749) (late:=T) (squares:=1)
    (refund:=F) (slow:=87490000000) (fast:=32060000000) (rounding:=476) (reserve:=1300000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1300000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1306/scale:ℕ):ℤ) -
      ((8193561944749+(∑ i∈Ico 70 306,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1306) («width»:=28913) (offset:=scoreOffset a) (split:=306)
    (F:=F) (B:=B) (H:=8193561944749) (S:=∑ i∈Ico 70 306,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1306-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2664≤a) (last : a<2682)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2674 : a<2674
  · refine verified_panel (first:=2664) (past:=2674) (B:=8769448775880) (T:=182606848130) (F:=87776645536)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2664_eq top2664_eq ?_ margin2664_left margin2664_right
    intro A large one
    exact refund2664 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2664≤a)).trans lo) (by omega)
  by_cases before2678 : a<2678
  · refine verified_panel (first:=2674) (past:=2678) (B:=8770642063731) (T:=173329955336) (F:=87776645536)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2674_eq top2674_eq ?_ margin2674_left margin2674_right
    intro A large one
    exact refund2664 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2664≤a)).trans lo) (by omega)
  by_cases before2680 : a<2680
  · refine verified_panel (first:=2678) (past:=2680) (B:=8771105045071) (T:=169902599815) (F:=95991523627)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2678_eq top2678_eq ?_ margin2678_left margin2678_right
    intro A large one
    exact refund2678 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2678≤a)).trans lo) (by omega)
  refine verified_panel (first:=2680) (past:=2682) (B:=8771333531431) (T:=168244785847) (F:=95991523627)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2680_eq top2680_eq ?_ margin2680_left margin2680_right
  intro A large one
  exact refund2678 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2678≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2664≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2682) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H666
