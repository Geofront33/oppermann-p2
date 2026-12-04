import OppermannP2.Analytic.D9RunTable722
import OppermannP2.Analytic.D9RunTableDual722
import OppermannP2.Analytic.D9TerminalNumbers722
import OppermannP2.Analytic.D9QuarterPairs722
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H722

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers722
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2914) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2888≤first) (earlier : first≤a)
    (last : a<2914) :
    (∑ i∈Ico 335 356,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1422 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7105) (first:=first) (h:=a)
      (Y:=1422) (split:=335) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2888) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2888≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 335) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1422)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry722.checked Registry722.lookup Registry722.packedPrice
    Registry722.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 335,spatialAt a i:ℕ):ℝ) ≤
      (93140000000:ℝ)*quarterSlowRatio^(a-2888)+(36480000000:ℝ)*quarterFastRatio^(a-2888)+534 := by
  have cap : (∑ i∈Ico 70 335,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤129620000000 := by
    calc
      _ = ∑ i∈Ico 70 335,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry722.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 36480000000 ≤ ∑ i∈Ico 70 335,runFastSpatial i :=
    (by decide : 36480000000 ≤ 36490000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 335) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2888) 129620000000 36480000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2888_eq : rough 2888 = 8786803491199 := by decide +kernel

private theorem top2888_eq : top 2888 = 160446514846 := by decide +kernel

private theorem margin2888_left :
    1728000000 < quarterEnvelopeMargin 8786803491199 1422 2888 8434259144941
      160446514846 1 223313323114 93140000000 36480000000 534 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2888_right :
    1728000000 < quarterEnvelopeMargin 8786803491199 1422 2888 8434259144941
      160446514846 1 223313323114 93140000000 36480000000 534 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2904_eq : rough 2904 = 8787496034364 := by decide +kernel

private theorem top2904_eq : top 2904 = 147207465513 := by decide +kernel

private theorem margin2904_left :
    1728000000 < quarterEnvelopeMargin 8787496034364 1422 2888 8434259144941
      147207465513 1 223313323114 93140000000 36480000000 534 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2904_right :
    1728000000 < quarterEnvelopeMargin 8787496034364 1422 2888 8434259144941
      147207465513 1 223313323114 93140000000 36480000000 534 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2908_eq : rough 2908 = 8787661326177 := by decide +kernel

private theorem top2908_eq : top 2908 = 144259757940 := by decide +kernel

private theorem margin2908_left :
    1728000000 < quarterEnvelopeMargin 8787661326177 1422 2888 8434259144941
      144259757940 1 242989815111 93140000000 36480000000 534 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2908_right :
    1728000000 < quarterEnvelopeMargin 8787661326177 1422 2888 8434259144941
      144259757940 1 242989815111 93140000000 36480000000 534 (23:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2912_eq : rough 2912 = 8787823587467 := by decide +kernel

private theorem top2912_eq : top 2912 = 141440423256 := by decide +kernel

private theorem margin2912_left :
    1728000000 < quarterEnvelopeMargin 8787823587467 1422 2888 8434259144941
      141440423256 1 242989815111 93140000000 36480000000 534 (24:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2912_right :
    1728000000 < quarterEnvelopeMargin 8787823587467 1422 2888 8434259144941
      141440423256 1 242989815111 93140000000 36480000000 534 (25:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2888≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2914)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1422*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1422 m)
    (leftMargin : (1728000000:ℝ) < quarterEnvelopeMargin B 1422 2888 8434259144941
      T 1 F 93140000000 36480000000 534 (first-2888:ℕ))
    (rightMargin : (1728000000:ℝ) < quarterEnvelopeMargin B 1422 2888 8434259144941
      T 1 F 93140000000 36480000000 534 (past-1-2888:ℕ)) : HoldsAt n := by
  have last : a<2914 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2888≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2888 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1422) (anchor:=2888)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8434259144941) (late:=T) (squares:=1)
    (refund:=F) (slow:=93140000000) (fast:=36480000000) (rounding:=534) (reserve:=1728000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1728000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1422/scale:ℕ):ℤ) -
      ((8434259144941+(∑ i∈Ico 70 335,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1422) («width»:=28913) (offset:=scoreOffset a) (split:=335)
    (F:=F) (B:=B) (H:=8434259144941) (S:=∑ i∈Ico 70 335,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1422-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2888≤a) (last : a<2914)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2904 : a<2904
  · refine verified_panel (first:=2888) (past:=2904) (B:=8786803491199) (T:=160446514846) (F:=223313323114)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2888_eq top2888_eq ?_ margin2888_left margin2888_right
    intro A large one
    exact refund2888 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2888≤a)).trans lo) (by omega)
  by_cases before2908 : a<2908
  · refine verified_panel (first:=2904) (past:=2908) (B:=8787496034364) (T:=147207465513) (F:=223313323114)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2904_eq top2904_eq ?_ margin2904_left margin2904_right
    intro A large one
    exact refund2888 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2888≤a)).trans lo) (by omega)
  by_cases before2912 : a<2912
  · refine verified_panel (first:=2908) (past:=2912) (B:=8787661326177) (T:=144259757940) (F:=242989815111)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2908_eq top2908_eq ?_ margin2908_left margin2908_right
    intro A large one
    exact refund2908 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2908≤a)).trans lo) (by omega)
  refine verified_panel (first:=2912) (past:=2914) (B:=8787823587467) (T:=141440423256) (F:=242989815111)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2912_eq top2912_eq ?_ margin2912_left margin2912_right
  intro A large one
  exact refund2908 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2908≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2888≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2914) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H722
