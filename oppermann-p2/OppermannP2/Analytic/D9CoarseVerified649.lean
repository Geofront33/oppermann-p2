import OppermannP2.Analytic.D9RunTable649
import OppermannP2.Analytic.D9RunTableDual649
import OppermannP2.Analytic.D9TerminalNumbers649
import OppermannP2.Analytic.D9QuarterPairs649
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H649

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers649
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2607) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2596≤first) (earlier : first≤a)
    (last : a<2607) :
    (∑ i∈Ico 296 317,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1266 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7102) (first:=first) (h:=a)
      (Y:=1266) (split:=296) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2596) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2596≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 296) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1266)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry649.checked Registry649.lookup Registry649.packedPrice
    Registry649.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 296,spatialAt a i:ℕ):ℝ) ≤
      (77860000000:ℝ)*quarterSlowRatio^(a-2596)+(26970000000:ℝ)*quarterFastRatio^(a-2596)+456 := by
  have cap : (∑ i∈Ico 70 296,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤104830000000 := by
    calc
      _ = ∑ i∈Ico 70 296,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry649.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 26970000000 ≤ ∑ i∈Ico 70 296,runFastSpatial i :=
    (by decide : 26970000000 ≤ 26980000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 296) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2596) 104830000000 26970000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2596_eq : rough 2596 = 8759810921099 := by decide +kernel

private theorem top2596_eq : top 2596 = 182849547336 := by decide +kernel

private theorem margin2596_left :
    19000000 < quarterEnvelopeMargin 8759810921099 1266 2596 8081390440967
      182849547336 1 59324026541 77860000000 26970000000 456 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2596_right :
    19000000 < quarterEnvelopeMargin 8759810921099 1266 2596 8081390440967
      182849547336 1 59324026541 77860000000 26970000000 456 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2598_eq : rough 2598 = 8760136453427 := by decide +kernel

private theorem top2598_eq : top 2598 = 181043988298 := by decide +kernel

private theorem margin2598_left :
    19000000 < quarterEnvelopeMargin 8760136453427 1266 2596 8081390440967
      181043988298 1 59324026541 77860000000 26970000000 456 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2598_right :
    19000000 < quarterEnvelopeMargin 8760136453427 1266 2596 8081390440967
      181043988298 1 59324026541 77860000000 26970000000 456 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2602_eq : rough 2602 = 8760779207845 := by decide +kernel

private theorem top2602_eq : top 2602 = 177549700037 := by decide +kernel

private theorem margin2602_left :
    19000000 < quarterEnvelopeMargin 8760779207845 1266 2596 8081390440967
      177549700037 1 59324026541 77860000000 26970000000 456 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2602_right :
    19000000 < quarterEnvelopeMargin 8760779207845 1266 2596 8081390440967
      177549700037 1 59324026541 77860000000 26970000000 456 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2604_eq : rough 2604 = 8761096475322 := by decide +kernel

private theorem top2604_eq : top 2604 = 175859001440 := by decide +kernel

private theorem margin2604_left :
    19000000 < quarterEnvelopeMargin 8761096475322 1266 2596 8081390440967
      175859001440 1 63040446609 77860000000 26970000000 456 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2604_right :
    19000000 < quarterEnvelopeMargin 8761096475322 1266 2596 8081390440967
      175859001440 1 63040446609 77860000000 26970000000 456 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2606_eq : rough 2606 = 8761411032839 := by decide +kernel

private theorem top2606_eq : top 2606 = 174204319950 := by decide +kernel

private theorem margin2606_left :
    19000000 < quarterEnvelopeMargin 8761411032839 1266 2596 8081390440967
      174204319950 1 63040446609 77860000000 26970000000 456 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2606_right :
    19000000 < quarterEnvelopeMargin 8761411032839 1266 2596 8081390440967
      174204319950 1 63040446609 77860000000 26970000000 456 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2596≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2607)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1266*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1266 m)
    (leftMargin : (19000000:ℝ) < quarterEnvelopeMargin B 1266 2596 8081390440967
      T 1 F 77860000000 26970000000 456 (first-2596:ℕ))
    (rightMargin : (19000000:ℝ) < quarterEnvelopeMargin B 1266 2596 8081390440967
      T 1 F 77860000000 26970000000 456 (past-1-2596:ℕ)) : HoldsAt n := by
  have last : a<2607 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2596≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2596 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1266) (anchor:=2596)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8081390440967) (late:=T) (squares:=1)
    (refund:=F) (slow:=77860000000) (fast:=26970000000) (rounding:=456) (reserve:=19000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<19000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1266/scale:ℕ):ℤ) -
      ((8081390440967+(∑ i∈Ico 70 296,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1266) («width»:=28913) (offset:=scoreOffset a) (split:=296)
    (F:=F) (B:=B) (H:=8081390440967) (S:=∑ i∈Ico 70 296,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1266-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2596≤a) (last : a<2607)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2598 : a<2598
  · refine verified_panel (first:=2596) (past:=2598) (B:=8759810921099) (T:=182849547336) (F:=59324026541)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2596_eq top2596_eq ?_ margin2596_left margin2596_right
    intro A large one
    exact refund2596 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2596≤a)).trans lo) (by omega)
  by_cases before2602 : a<2602
  · refine verified_panel (first:=2598) (past:=2602) (B:=8760136453427) (T:=181043988298) (F:=59324026541)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2598_eq top2598_eq ?_ margin2598_left margin2598_right
    intro A large one
    exact refund2596 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2596≤a)).trans lo) (by omega)
  by_cases before2604 : a<2604
  · refine verified_panel (first:=2602) (past:=2604) (B:=8760779207845) (T:=177549700037) (F:=59324026541)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2602_eq top2602_eq ?_ margin2602_left margin2602_right
    intro A large one
    exact refund2596 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2596≤a)).trans lo) (by omega)
  by_cases before2606 : a<2606
  · refine verified_panel (first:=2604) (past:=2606) (B:=8761096475322) (T:=175859001440) (F:=63040446609)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2604_eq top2604_eq ?_ margin2604_left margin2604_right
    intro A large one
    exact refund2604 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2604≤a)).trans lo) (by omega)
  refine verified_panel (first:=2606) (past:=2607) (B:=8761411032839) (T:=174204319950) (F:=63040446609)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2606_eq top2606_eq ?_ margin2606_left margin2606_right
  intro A large one
  exact refund2604 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2604≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2596≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2607) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H649
