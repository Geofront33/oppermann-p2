import OppermannP2.Analytic.D9RunTable726
import OppermannP2.Analytic.D9RunTableDual726
import OppermannP2.Analytic.D9TerminalNumbers726
import OppermannP2.Analytic.D9QuarterPairs726
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H726

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers726
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2930) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2904≤first) (earlier : first≤a)
    (last : a<2930) :
    (∑ i∈Ico 337 358,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1430 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7105) (first:=first) (h:=a)
      (Y:=1430) (split:=337) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2904) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2904≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 337) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1430)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry726.checked Registry726.lookup Registry726.packedPrice
    Registry726.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 337,spatialAt a i:ℕ):ℝ) ≤
      (91730000000:ℝ)*quarterSlowRatio^(a-2904)+(35940000000:ℝ)*quarterFastRatio^(a-2904)+538 := by
  have cap : (∑ i∈Ico 70 337,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤127670000000 := by
    calc
      _ = ∑ i∈Ico 70 337,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry726.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 35940000000 ≤ ∑ i∈Ico 70 337,runFastSpatial i :=
    (by decide : 35940000000 ≤ 35950000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 337) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2904) 127670000000 35940000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2904_eq : rough 2904 = 8787496034364 := by decide +kernel

private theorem top2904_eq : top 2904 = 158623395865 := by decide +kernel

private theorem margin2904_left :
    1330000000 < quarterEnvelopeMargin 8787496034364 1430 2904 8451896827619
      158623395865 1 235229235838 91730000000 35940000000 538 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2904_right :
    1330000000 < quarterEnvelopeMargin 8787496034364 1430 2904 8451896827619
      158623395865 1 235229235838 91730000000 35940000000 538 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2920_eq : rough 2920 = 8788139225755 := by decide +kernel

private theorem top2920_eq : top 2920 = 145534489433 := by decide +kernel

private theorem margin2920_left :
    1330000000 < quarterEnvelopeMargin 8788139225755 1430 2904 8451896827619
      145534489433 1 235229235838 91730000000 35940000000 538 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2920_right :
    1330000000 < quarterEnvelopeMargin 8788139225755 1430 2904 8451896827619
      145534489433 1 235229235838 91730000000 35940000000 538 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2924_eq : rough 2924 = 8788292704351 := by decide +kernel

private theorem top2924_eq : top 2924 = 142620218650 := by decide +kernel

private theorem margin2924_left :
    1330000000 < quarterEnvelopeMargin 8788292704351 1430 2904 8451896827619
      142620218650 1 255447548571 91730000000 35940000000 538 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2924_right :
    1330000000 < quarterEnvelopeMargin 8788292704351 1430 2904 8451896827619
      142620218650 1 255447548571 91730000000 35940000000 538 (23:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2928_eq : rough 2928 = 8788443355685 := by decide +kernel

private theorem top2928_eq : top 2928 = 139832867711 := by decide +kernel

private theorem margin2928_left :
    1330000000 < quarterEnvelopeMargin 8788443355685 1430 2904 8451896827619
      139832867711 1 255447548571 91730000000 35940000000 538 (24:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2928_right :
    1330000000 < quarterEnvelopeMargin 8788443355685 1430 2904 8451896827619
      139832867711 1 255447548571 91730000000 35940000000 538 (25:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2904≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2930)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1430*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1430 m)
    (leftMargin : (1330000000:ℝ) < quarterEnvelopeMargin B 1430 2904 8451896827619
      T 1 F 91730000000 35940000000 538 (first-2904:ℕ))
    (rightMargin : (1330000000:ℝ) < quarterEnvelopeMargin B 1430 2904 8451896827619
      T 1 F 91730000000 35940000000 538 (past-1-2904:ℕ)) : HoldsAt n := by
  have last : a<2930 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2904≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2904 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1430) (anchor:=2904)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8451896827619) (late:=T) (squares:=1)
    (refund:=F) (slow:=91730000000) (fast:=35940000000) (rounding:=538) (reserve:=1330000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1330000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1430/scale:ℕ):ℤ) -
      ((8451896827619+(∑ i∈Ico 70 337,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1430) («width»:=28913) (offset:=scoreOffset a) (split:=337)
    (F:=F) (B:=B) (H:=8451896827619) (S:=∑ i∈Ico 70 337,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1430-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2904≤a) (last : a<2930)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2920 : a<2920
  · refine verified_panel (first:=2904) (past:=2920) (B:=8787496034364) (T:=158623395865) (F:=235229235838)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2904_eq top2904_eq ?_ margin2904_left margin2904_right
    intro A large one
    exact refund2904 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2904≤a)).trans lo) (by omega)
  by_cases before2924 : a<2924
  · refine verified_panel (first:=2920) (past:=2924) (B:=8788139225755) (T:=145534489433) (F:=235229235838)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2920_eq top2920_eq ?_ margin2920_left margin2920_right
    intro A large one
    exact refund2904 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2904≤a)).trans lo) (by omega)
  by_cases before2928 : a<2928
  · refine verified_panel (first:=2924) (past:=2928) (B:=8788292704351) (T:=142620218650) (F:=255447548571)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2924_eq top2924_eq ?_ margin2924_left margin2924_right
    intro A large one
    exact refund2924 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2924≤a)).trans lo) (by omega)
  refine verified_panel (first:=2928) (past:=2930) (B:=8788443355685) (T:=139832867711) (F:=255447548571)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2928_eq top2928_eq ?_ margin2928_left margin2928_right
  intro A large one
  exact refund2924 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2924≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2904≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2930) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H726
