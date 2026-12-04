import OppermannP2.Analytic.D9RunTable648
import OppermannP2.Analytic.D9RunTableDual648
import OppermannP2.Analytic.D9TerminalNumbers648
import OppermannP2.Analytic.D9QuarterPairs648
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H648

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers648
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2599) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2592≤first) (earlier : first≤a)
    (last : a<2599) :
    (∑ i∈Ico 296 317,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1265 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7106) (first:=first) (h:=a)
      (Y:=1265) (split:=296) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2592) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2592≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 296) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1265)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry648.checked Registry648.lookup Registry648.packedPrice
    Registry648.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 296,spatialAt a i:ℕ):ℝ) ≤
      (64850000000:ℝ)*quarterSlowRatio^(a-2592)+(24840000000:ℝ)*quarterFastRatio^(a-2592)+456 := by
  have cap : (∑ i∈Ico 70 296,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤89690000000 := by
    calc
      _ = ∑ i∈Ico 70 296,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry648.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 24840000000 ≤ ∑ i∈Ico 70 296,runFastSpatial i :=
    (by decide : 24840000000 ≤ 24840000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 296) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2592) 89690000000 24840000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2592_eq : rough 2592 = 8759151431441 := by decide +kernel

private theorem top2592_eq : top 2592 = 181438931942 := by decide +kernel

private theorem margin2592_left :
    1153000000 < quarterEnvelopeMargin 8759151431441 1265 2592 8107634755696
      181438931942 1 57647890254 64850000000 24840000000 456 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2592_right :
    1153000000 < quarterEnvelopeMargin 8759151431441 1265 2592 8107634755696
      181438931942 1 57647890254 64850000000 24840000000 456 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2594_eq : rough 2594 = 8759482588151 := by decide +kernel

private theorem top2594_eq : top 2594 = 179615809137 := by decide +kernel

private theorem margin2594_left :
    1153000000 < quarterEnvelopeMargin 8759482588151 1265 2592 8107634755696
      179615809137 1 57647890254 64850000000 24840000000 456 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2594_right :
    1153000000 < quarterEnvelopeMargin 8759482588151 1265 2592 8107634755696
      179615809137 1 57647890254 64850000000 24840000000 456 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2596_eq : rough 2596 = 8759810921099 := by decide +kernel

private theorem top2596_eq : top 2596 = 177832903023 := by decide +kernel

private theorem margin2596_left :
    1153000000 < quarterEnvelopeMargin 8759810921099 1265 2592 8107634755696
      177832903023 1 59456339661 64850000000 24840000000 456 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2596_right :
    1153000000 < quarterEnvelopeMargin 8759810921099 1265 2592 8107634755696
      177832903023 1 59456339661 64850000000 24840000000 456 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2598_eq : rough 2598 = 8760136453427 := by decide +kernel

private theorem top2598_eq : top 2598 = 176088944366 := by decide +kernel

private theorem margin2598_left :
    1153000000 < quarterEnvelopeMargin 8760136453427 1265 2592 8107634755696
      176088944366 1 59456339661 64850000000 24840000000 456 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2598_right :
    1153000000 < quarterEnvelopeMargin 8760136453427 1265 2592 8107634755696
      176088944366 1 59456339661 64850000000 24840000000 456 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2592≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2599)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1265*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1265 m)
    (leftMargin : (1153000000:ℝ) < quarterEnvelopeMargin B 1265 2592 8107634755696
      T 1 F 64850000000 24840000000 456 (first-2592:ℕ))
    (rightMargin : (1153000000:ℝ) < quarterEnvelopeMargin B 1265 2592 8107634755696
      T 1 F 64850000000 24840000000 456 (past-1-2592:ℕ)) : HoldsAt n := by
  have last : a<2599 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2592≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2592 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1265) (anchor:=2592)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8107634755696) (late:=T) (squares:=1)
    (refund:=F) (slow:=64850000000) (fast:=24840000000) (rounding:=456) (reserve:=1153000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1153000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1265/scale:ℕ):ℤ) -
      ((8107634755696+(∑ i∈Ico 70 296,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1265) («width»:=28913) (offset:=scoreOffset a) (split:=296)
    (F:=F) (B:=B) (H:=8107634755696) (S:=∑ i∈Ico 70 296,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1265-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2592≤a) (last : a<2599)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2594 : a<2594
  · refine verified_panel (first:=2592) (past:=2594) (B:=8759151431441) (T:=181438931942) (F:=57647890254)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2592_eq top2592_eq ?_ margin2592_left margin2592_right
    intro A large one
    exact refund2592 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2592≤a)).trans lo) (by omega)
  by_cases before2596 : a<2596
  · refine verified_panel (first:=2594) (past:=2596) (B:=8759482588151) (T:=179615809137) (F:=57647890254)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2594_eq top2594_eq ?_ margin2594_left margin2594_right
    intro A large one
    exact refund2592 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2592≤a)).trans lo) (by omega)
  by_cases before2598 : a<2598
  · refine verified_panel (first:=2596) (past:=2598) (B:=8759810921099) (T:=177832903023) (F:=59456339661)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2596_eq top2596_eq ?_ margin2596_left margin2596_right
    intro A large one
    exact refund2596 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2596≤a)).trans lo) (by omega)
  refine verified_panel (first:=2598) (past:=2599) (B:=8760136453427) (T:=176088944366) (F:=59456339661)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2598_eq top2598_eq ?_ margin2598_left margin2598_right
  intro A large one
  exact refund2596 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2596≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2592≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2599) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H648
