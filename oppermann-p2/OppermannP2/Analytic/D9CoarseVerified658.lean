import OppermannP2.Analytic.D9RunTable658
import OppermannP2.Analytic.D9RunTableDual658
import OppermannP2.Analytic.D9TerminalNumbers658
import OppermannP2.Analytic.D9QuarterPairs658
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H658

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers658
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2648) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2632≤first) (earlier : first≤a)
    (last : a<2648) :
    (∑ i∈Ico 301 322,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1288 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7102) (first:=first) (h:=a)
      (Y:=1288) (split:=301) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2632) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2632≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 301) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1288)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry658.checked Registry658.lookup Registry658.packedPrice
    Registry658.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 301,spatialAt a i:ℕ):ℝ) ≤
      (89290000000:ℝ)*quarterSlowRatio^(a-2632)+(32250000000:ℝ)*quarterFastRatio^(a-2632)+466 := by
  have cap : (∑ i∈Ico 70 301,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤121540000000 := by
    calc
      _ = ∑ i∈Ico 70 301,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry658.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 32250000000 ≤ ∑ i∈Ico 70 301,runFastSpatial i :=
    (by decide : 32250000000 ≤ 32250000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 301) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2632) 121540000000 32250000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2634_eq : rough 2634 = 8765542409053 := by decide +kernel

private theorem top2634_eq : top 2634 = 189009385499 := by decide +kernel

private theorem margin2634_left :
    947000000 < quarterEnvelopeMargin 8765542409053 1288 2632 8137992755260
      189009385499 1 74609566706 89290000000 32250000000 466 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2634_right :
    947000000 < quarterEnvelopeMargin 8765542409053 1288 2632 8137992755260
      189009385499 1 74609566706 89290000000 32250000000 466 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2640_eq : rough 2640 = 8766364727537 := by decide +kernel

private theorem top2640_eq : top 2640 = 183387049363 := by decide +kernel

private theorem margin2640_left :
    947000000 < quarterEnvelopeMargin 8766364727537 1288 2632 8137992755260
      183387049363 1 74609566706 89290000000 32250000000 466 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2640_right :
    947000000 < quarterEnvelopeMargin 8766364727537 1288 2632 8137992755260
      183387049363 1 74609566706 89290000000 32250000000 466 (11:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2644_eq : rough 2644 = 8766901224433 := by decide +kernel

private theorem top2644_eq : top 2644 = 179840745886 := by decide +kernel

private theorem margin2644_left :
    947000000 < quarterEnvelopeMargin 8766901224433 1288 2632 8137992755260
      179840745886 1 74609566706 89290000000 32250000000 466 (12:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2644_right :
    947000000 < quarterEnvelopeMargin 8766901224433 1288 2632 8137992755260
      179840745886 1 74609566706 89290000000 32250000000 466 (13:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2646_eq : rough 2646 = 8767166015804 := by decide +kernel

private theorem top2646_eq : top 2646 = 178124644086 := by decide +kernel

private theorem margin2646_left :
    947000000 < quarterEnvelopeMargin 8767166015804 1288 2632 8137992755260
      178124644086 1 81016433550 89290000000 32250000000 466 (14:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2646_right :
    947000000 < quarterEnvelopeMargin 8767166015804 1288 2632 8137992755260
      178124644086 1 81016433550 89290000000 32250000000 466 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2632≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2648)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1288*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1288 m)
    (leftMargin : (947000000:ℝ) < quarterEnvelopeMargin B 1288 2632 8137992755260
      T 1 F 89290000000 32250000000 466 (first-2632:ℕ))
    (rightMargin : (947000000:ℝ) < quarterEnvelopeMargin B 1288 2632 8137992755260
      T 1 F 89290000000 32250000000 466 (past-1-2632:ℕ)) : HoldsAt n := by
  have last : a<2648 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2632≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2632 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1288) (anchor:=2632)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8137992755260) (late:=T) (squares:=1)
    (refund:=F) (slow:=89290000000) (fast:=32250000000) (rounding:=466) (reserve:=947000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<947000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1288/scale:ℕ):ℤ) -
      ((8137992755260+(∑ i∈Ico 70 301,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1288) («width»:=28913) (offset:=scoreOffset a) (split:=301)
    (F:=F) (B:=B) (H:=8137992755260) (S:=∑ i∈Ico 70 301,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1288-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2634≤a) (last : a<2648)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2640 : a<2640
  · refine verified_panel (first:=2634) (past:=2640) (B:=8765542409053) (T:=189009385499) (F:=74609566706)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2634_eq top2634_eq ?_ margin2634_left margin2634_right
    intro A large one
    exact refund2634 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2634≤a)).trans lo) (by omega)
  by_cases before2644 : a<2644
  · refine verified_panel (first:=2640) (past:=2644) (B:=8766364727537) (T:=183387049363) (F:=74609566706)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2640_eq top2640_eq ?_ margin2640_left margin2640_right
    intro A large one
    exact refund2634 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2634≤a)).trans lo) (by omega)
  by_cases before2646 : a<2646
  · refine verified_panel (first:=2644) (past:=2646) (B:=8766901224433) (T:=179840745886) (F:=74609566706)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2644_eq top2644_eq ?_ margin2644_left margin2644_right
    intro A large one
    exact refund2634 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2634≤a)).trans lo) (by omega)
  refine verified_panel (first:=2646) (past:=2648) (B:=8767166015804) (T:=178124644086) (F:=81016433550)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2646_eq top2646_eq ?_ margin2646_left margin2646_right
  intro A large one
  exact refund2646 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2646≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2634≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2648) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H658
