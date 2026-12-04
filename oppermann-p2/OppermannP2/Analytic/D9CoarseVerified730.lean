import OppermannP2.Analytic.D9RunTable730
import OppermannP2.Analytic.D9RunTableDual730
import OppermannP2.Analytic.D9TerminalNumbers730
import OppermannP2.Analytic.D9QuarterPairs730
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H730

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers730
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2946) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2920≤first) (earlier : first≤a)
    (last : a<2946) :
    (∑ i∈Ico 339 360,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1438 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7105) (first:=first) (h:=a)
      (Y:=1438) (split:=339) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2920) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2920≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 339) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1438)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry730.checked Registry730.lookup Registry730.packedPrice
    Registry730.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 339,spatialAt a i:ℕ):ℝ) ≤
      (90750000000:ℝ)*quarterSlowRatio^(a-2920)+(35700000000:ℝ)*quarterFastRatio^(a-2920)+542 := by
  have cap : (∑ i∈Ico 70 339,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤126450000000 := by
    calc
      _ = ∑ i∈Ico 70 339,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry730.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 35700000000 ≤ ∑ i∈Ico 70 339,runFastSpatial i :=
    (by decide : 35700000000 ≤ 35710000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 339) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2920) 126450000000 35700000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2920_eq : rough 2920 = 8788139225755 := by decide +kernel

private theorem top2920_eq : top 2920 = 156831181160 := by decide +kernel

private theorem margin2920_left :
    621000000 < quarterEnvelopeMargin 8788139225755 1438 2920 8469504366639
      156831181160 1 247408787166 90750000000 35700000000 542 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2920_right :
    621000000 < quarterEnvelopeMargin 8788139225755 1438 2920 8469504366639
      156831181160 1 247408787166 90750000000 35700000000 542 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2936_eq : rough 2936 = 8788736370701 := by decide +kernel

private theorem top2936_eq : top 2936 = 143889877241 := by decide +kernel

private theorem margin2936_left :
    621000000 < quarterEnvelopeMargin 8788736370701 1438 2920 8469504366639
      143889877241 1 247408787166 90750000000 35700000000 542 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2936_right :
    621000000 < quarterEnvelopeMargin 8788736370701 1438 2920 8469504366639
      143889877241 1 247408787166 90750000000 35700000000 542 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2940_eq : rough 2940 = 8788878829659 := by decide +kernel

private theorem top2940_eq : top 2940 = 141008477407 := by decide +kernel

private theorem margin2940_left :
    621000000 < quarterEnvelopeMargin 8788878829659 1438 2920 8469504366639
      141008477407 1 268164718661 90750000000 35700000000 542 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2940_right :
    621000000 < quarterEnvelopeMargin 8788878829659 1438 2920 8469504366639
      141008477407 1 268164718661 90750000000 35700000000 542 (23:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2944_eq : rough 2944 = 8789018651786 := by decide +kernel

private theorem top2944_eq : top 2944 = 138252568974 := by decide +kernel

private theorem margin2944_left :
    621000000 < quarterEnvelopeMargin 8789018651786 1438 2920 8469504366639
      138252568974 1 268164718661 90750000000 35700000000 542 (24:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2944_right :
    621000000 < quarterEnvelopeMargin 8789018651786 1438 2920 8469504366639
      138252568974 1 268164718661 90750000000 35700000000 542 (25:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2920≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2946)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1438*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1438 m)
    (leftMargin : (621000000:ℝ) < quarterEnvelopeMargin B 1438 2920 8469504366639
      T 1 F 90750000000 35700000000 542 (first-2920:ℕ))
    (rightMargin : (621000000:ℝ) < quarterEnvelopeMargin B 1438 2920 8469504366639
      T 1 F 90750000000 35700000000 542 (past-1-2920:ℕ)) : HoldsAt n := by
  have last : a<2946 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2920≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2920 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1438) (anchor:=2920)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8469504366639) (late:=T) (squares:=1)
    (refund:=F) (slow:=90750000000) (fast:=35700000000) (rounding:=542) (reserve:=621000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<621000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1438/scale:ℕ):ℤ) -
      ((8469504366639+(∑ i∈Ico 70 339,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1438) («width»:=28913) (offset:=scoreOffset a) (split:=339)
    (F:=F) (B:=B) (H:=8469504366639) (S:=∑ i∈Ico 70 339,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1438-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2920≤a) (last : a<2946)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2936 : a<2936
  · refine verified_panel (first:=2920) (past:=2936) (B:=8788139225755) (T:=156831181160) (F:=247408787166)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2920_eq top2920_eq ?_ margin2920_left margin2920_right
    intro A large one
    exact refund2920 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2920≤a)).trans lo) (by omega)
  by_cases before2940 : a<2940
  · refine verified_panel (first:=2936) (past:=2940) (B:=8788736370701) (T:=143889877241) (F:=247408787166)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2936_eq top2936_eq ?_ margin2936_left margin2936_right
    intro A large one
    exact refund2920 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2920≤a)).trans lo) (by omega)
  by_cases before2944 : a<2944
  · refine verified_panel (first:=2940) (past:=2944) (B:=8788878829659) (T:=141008477407) (F:=268164718661)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2940_eq top2940_eq ?_ margin2940_left margin2940_right
    intro A large one
    exact refund2940 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2940≤a)).trans lo) (by omega)
  refine verified_panel (first:=2944) (past:=2946) (B:=8789018651786) (T:=138252568974) (F:=268164718661)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2944_eq top2944_eq ?_ margin2944_left margin2944_right
  intro A large one
  exact refund2940 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2940≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2920≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2946) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H730
