import OppermannP2.Analytic.D9RunTable662
import OppermannP2.Analytic.D9RunTableDual662
import OppermannP2.Analytic.D9TerminalNumbers662
import OppermannP2.Analytic.D9QuarterPairs662
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H662

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers662
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2665) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2648≤first) (earlier : first≤a)
    (last : a<2665) :
    (∑ i∈Ico 303 324,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1296 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7101) (first:=first) (h:=a)
      (Y:=1296) (split:=303) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2648) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2648≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 303) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1296)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry662.checked Registry662.lookup Registry662.packedPrice
    Registry662.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 303,spatialAt a i:ℕ):ℝ) ≤
      (87570000000:ℝ)*quarterSlowRatio^(a-2648)+(31500000000:ℝ)*quarterFastRatio^(a-2648)+470 := by
  have cap : (∑ i∈Ico 70 303,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤119070000000 := by
    calc
      _ = ∑ i∈Ico 70 303,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry662.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 31500000000 ≤ ∑ i∈Ico 70 303,runFastSpatial i :=
    (by decide : 31500000000 ≤ 31500000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 303) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2648) 119070000000 31500000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2648_eq : rough 2648 = 8767428527666 := by decide +kernel

private theorem top2648_eq : top 2648 = 188569099730 := by decide +kernel

private theorem margin2648_left :
    495000000 < quarterEnvelopeMargin 8767428527666 1296 2648 8150633548251
      188569099730 1 80697167622 87570000000 31500000000 470 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2648_right :
    495000000 < quarterEnvelopeMargin 8767428527666 1296 2648 8150633548251
      188569099730 1 80697167622 87570000000 31500000000 470 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2658_eq : rough 2658 = 8768707544513 := by decide +kernel

private theorem top2658_eq : top 2658 = 179312248554 := by decide +kernel

private theorem margin2658_left :
    495000000 < quarterEnvelopeMargin 8768707544513 1296 2648 8150633548251
      179312248554 1 80697167622 87570000000 31500000000 470 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2658_right :
    495000000 < quarterEnvelopeMargin 8768707544513 1296 2648 8150633548251
      179312248554 1 80697167622 87570000000 31500000000 470 (13:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2662_eq : rough 2662 = 8769203838516 := by decide +kernel

private theorem top2662_eq : top 2662 = 175885827275 := by decide +kernel

private theorem margin2662_left :
    495000000 < quarterEnvelopeMargin 8769203838516 1296 2648 8150633548251
      175885827275 1 88541043851 87570000000 31500000000 470 (14:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2662_right :
    495000000 < quarterEnvelopeMargin 8769203838516 1296 2648 8150633548251
      175885827275 1 88541043851 87570000000 31500000000 470 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2648≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2665)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1296*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1296 m)
    (leftMargin : (495000000:ℝ) < quarterEnvelopeMargin B 1296 2648 8150633548251
      T 1 F 87570000000 31500000000 470 (first-2648:ℕ))
    (rightMargin : (495000000:ℝ) < quarterEnvelopeMargin B 1296 2648 8150633548251
      T 1 F 87570000000 31500000000 470 (past-1-2648:ℕ)) : HoldsAt n := by
  have last : a<2665 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2648≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2648 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1296) (anchor:=2648)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8150633548251) (late:=T) (squares:=1)
    (refund:=F) (slow:=87570000000) (fast:=31500000000) (rounding:=470) (reserve:=495000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<495000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1296/scale:ℕ):ℤ) -
      ((8150633548251+(∑ i∈Ico 70 303,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1296) («width»:=28913) (offset:=scoreOffset a) (split:=303)
    (F:=F) (B:=B) (H:=8150633548251) (S:=∑ i∈Ico 70 303,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1296-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2648≤a) (last : a<2665)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2658 : a<2658
  · refine verified_panel (first:=2648) (past:=2658) (B:=8767428527666) (T:=188569099730) (F:=80697167622)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2648_eq top2648_eq ?_ margin2648_left margin2648_right
    intro A large one
    exact refund2648 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2648≤a)).trans lo) (by omega)
  by_cases before2662 : a<2662
  · refine verified_panel (first:=2658) (past:=2662) (B:=8768707544513) (T:=179312248554) (F:=80697167622)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2658_eq top2658_eq ?_ margin2658_left margin2658_right
    intro A large one
    exact refund2648 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2648≤a)).trans lo) (by omega)
  refine verified_panel (first:=2662) (past:=2665) (B:=8769203838516) (T:=175885827275) (F:=88541043851)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2662_eq top2662_eq ?_ margin2662_left margin2662_right
  intro A large one
  exact refund2662 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2662≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2648≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2665) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H662
