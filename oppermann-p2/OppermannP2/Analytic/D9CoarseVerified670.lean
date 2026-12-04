import OppermannP2.Analytic.D9RunTable670
import OppermannP2.Analytic.D9RunTableDual670
import OppermannP2.Analytic.D9TerminalNumbers670
import OppermannP2.Analytic.D9QuarterPairs670
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H670

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers670
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2699) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2680≤first) (earlier : first≤a)
    (last : a<2699) :
    (∑ i∈Ico 308 329,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1314 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7104) (first:=first) (h:=a)
      (Y:=1314) (split:=308) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2680) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2680≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 308) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1314)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry670.checked Registry670.lookup Registry670.packedPrice
    Registry670.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 308,spatialAt a i:ℕ):ℝ) ≤
      (86710000000:ℝ)*quarterSlowRatio^(a-2680)+(31840000000:ℝ)*quarterFastRatio^(a-2680)+480 := by
  have cap : (∑ i∈Ico 70 308,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤118550000000 := by
    calc
      _ = ∑ i∈Ico 70 308,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry670.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 31840000000 ≤ ∑ i∈Ico 70 308,runFastSpatial i :=
    (by decide : 31840000000 ≤ 31840000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 308) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2680) 118550000000 31840000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2680_eq : rough 2680 = 8771333531431 := by decide +kernel

private theorem top2680_eq : top 2680 = 180345269212 := by decide +kernel

private theorem margin2680_left :
    1644000000 < quarterEnvelopeMargin 8771333531431 1314 2680 8205884774558
      180345269212 1 95542650351 86710000000 31840000000 480 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2680_right :
    1644000000 < quarterEnvelopeMargin 8771333531431 1314 2680 8205884774558
      180345269212 1 95542650351 86710000000 31840000000 480 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2690_eq : rough 2690 = 8772446573581 := by decide +kernel

private theorem top2690_eq : top 2690 = 171183030644 := by decide +kernel

private theorem margin2690_left :
    1644000000 < quarterEnvelopeMargin 8772446573581 1314 2680 8205884774558
      171183030644 1 95542650351 86710000000 31840000000 480 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2690_right :
    1644000000 < quarterEnvelopeMargin 8772446573581 1314 2680 8205884774558
      171183030644 1 95542650351 86710000000 31840000000 480 (14:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2695_eq : rough 2695 = 8772878374475 := by decide +kernel

private theorem top2695_eq : top 2695 = 167798041586 := by decide +kernel

private theorem margin2695_left :
    1644000000 < quarterEnvelopeMargin 8772878374475 1314 2680 8205884774558
      167798041586 1 104302812607 86710000000 31840000000 480 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2695_right :
    1644000000 < quarterEnvelopeMargin 8772878374475 1314 2680 8205884774558
      167798041586 1 104302812607 86710000000 31840000000 480 (17:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2698_eq : rough 2698 = 8773302697594 := by decide +kernel

private theorem top2698_eq : top 2698 = 164558918444 := by decide +kernel

private theorem margin2698_left :
    1644000000 < quarterEnvelopeMargin 8773302697594 1314 2680 8205884774558
      164558918444 1 104302812607 86710000000 31840000000 480 (18:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2698_right :
    1644000000 < quarterEnvelopeMargin 8773302697594 1314 2680 8205884774558
      164558918444 1 104302812607 86710000000 31840000000 480 (18:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2680≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2699)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1314*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1314 m)
    (leftMargin : (1644000000:ℝ) < quarterEnvelopeMargin B 1314 2680 8205884774558
      T 1 F 86710000000 31840000000 480 (first-2680:ℕ))
    (rightMargin : (1644000000:ℝ) < quarterEnvelopeMargin B 1314 2680 8205884774558
      T 1 F 86710000000 31840000000 480 (past-1-2680:ℕ)) : HoldsAt n := by
  have last : a<2699 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2680≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2680 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1314) (anchor:=2680)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8205884774558) (late:=T) (squares:=1)
    (refund:=F) (slow:=86710000000) (fast:=31840000000) (rounding:=480) (reserve:=1644000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1644000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1314/scale:ℕ):ℤ) -
      ((8205884774558+(∑ i∈Ico 70 308,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1314) («width»:=28913) (offset:=scoreOffset a) (split:=308)
    (F:=F) (B:=B) (H:=8205884774558) (S:=∑ i∈Ico 70 308,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1314-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2680≤a) (last : a<2699)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2690 : a<2690
  · refine verified_panel (first:=2680) (past:=2690) (B:=8771333531431) (T:=180345269212) (F:=95542650351)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2680_eq top2680_eq ?_ margin2680_left margin2680_right
    intro A large one
    exact refund2680 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2680≤a)).trans lo) (by omega)
  by_cases before2695 : a<2695
  · refine verified_panel (first:=2690) (past:=2695) (B:=8772446573581) (T:=171183030644) (F:=95542650351)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2690_eq top2690_eq ?_ margin2690_left margin2690_right
    intro A large one
    exact refund2680 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2680≤a)).trans lo) (by omega)
  by_cases before2698 : a<2698
  · refine verified_panel (first:=2695) (past:=2698) (B:=8772878374475) (T:=167798041586) (F:=104302812607)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2695_eq top2695_eq ?_ margin2695_left margin2695_right
    intro A large one
    exact refund2695 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2695≤a)).trans lo) (by omega)
  refine verified_panel (first:=2698) (past:=2699) (B:=8773302697594) (T:=164558918444) (F:=104302812607)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2698_eq top2698_eq ?_ margin2698_left margin2698_right
  intro A large one
  exact refund2695 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2695≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2680≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2699) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H670
