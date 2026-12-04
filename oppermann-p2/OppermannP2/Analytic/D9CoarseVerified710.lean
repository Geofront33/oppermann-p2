import OppermannP2.Analytic.D9RunTable710
import OppermannP2.Analytic.D9RunTableDual710
import OppermannP2.Analytic.D9TerminalNumbers710
import OppermannP2.Analytic.D9QuarterPairs710
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H710

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers710
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2867) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2840≤first) (earlier : first≤a)
    (last : a<2867) :
    (∑ i∈Ico 329 350,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1398 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7104) (first:=first) (h:=a)
      (Y:=1398) (split:=329) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2840) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2840≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 329) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1398)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry710.checked Registry710.lookup Registry710.packedPrice
    Registry710.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 329,spatialAt a i:ℕ):ℝ) ≤
      (98030000000:ℝ)*quarterSlowRatio^(a-2840)+(38090000000:ℝ)*quarterFastRatio^(a-2840)+522 := by
  have cap : (∑ i∈Ico 70 329,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤136120000000 := by
    calc
      _ = ∑ i∈Ico 70 329,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry710.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 38090000000 ≤ ∑ i∈Ico 70 329,runFastSpatial i :=
    (by decide : 38090000000 ≤ 38090000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 329) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2840) 136120000000 38090000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2842_eq : rough 2842 = 8784504604437 := by decide +kernel

private theorem top2842_eq : top 2842 = 164249957877 := by decide +kernel

private theorem margin2842_left :
    234000000 < quarterEnvelopeMargin 8784504604437 1398 2840 8383005669941
      164249957877 1 190957994006 98030000000 38090000000 522 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2842_right :
    234000000 < quarterEnvelopeMargin 8784504604437 1398 2840 8383005669941
      164249957877 1 190957994006 98030000000 38090000000 522 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2856_eq : rough 2856 = 8785256012172 := by decide +kernel

private theorem top2856_eq : top 2856 = 152403246284 := by decide +kernel

private theorem margin2856_left :
    234000000 < quarterEnvelopeMargin 8785256012172 1398 2840 8383005669941
      152403246284 1 190957994006 98030000000 38090000000 522 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2856_right :
    234000000 < quarterEnvelopeMargin 8785256012172 1398 2840 8383005669941
      152403246284 1 190957994006 98030000000 38090000000 522 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2860_eq : rough 2860 = 8785462051429 := by decide +kernel

private theorem top2860_eq : top 2860 = 149351700474 := by decide +kernel

private theorem margin2860_left :
    234000000 < quarterEnvelopeMargin 8785462051429 1398 2840 8383005669941
      149351700474 1 190957994006 98030000000 38090000000 522 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2860_right :
    234000000 < quarterEnvelopeMargin 8785462051429 1398 2840 8383005669941
      149351700474 1 190957994006 98030000000 38090000000 522 (21:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2862_eq : rough 2862 = 8785563670218 := by decide +kernel

private theorem top2862_eq : top 2862 = 147876321161 := by decide +kernel

private theorem margin2862_left :
    234000000 < quarterEnvelopeMargin 8785563670218 1398 2840 8383005669941
      147876321161 1 209086010606 98030000000 38090000000 522 (22:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2862_right :
    234000000 < quarterEnvelopeMargin 8785563670218 1398 2840 8383005669941
      147876321161 1 209086010606 98030000000 38090000000 522 (25:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2866_eq : rough 2866 = 8785764145657 := by decide +kernel

private theorem top2866_eq : top 2866 = 145021075463 := by decide +kernel

private theorem margin2866_left :
    234000000 < quarterEnvelopeMargin 8785764145657 1398 2840 8383005669941
      145021075463 1 209086010606 98030000000 38090000000 522 (26:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2866_right :
    234000000 < quarterEnvelopeMargin 8785764145657 1398 2840 8383005669941
      145021075463 1 209086010606 98030000000 38090000000 522 (26:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2840≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2867)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1398*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1398 m)
    (leftMargin : (234000000:ℝ) < quarterEnvelopeMargin B 1398 2840 8383005669941
      T 1 F 98030000000 38090000000 522 (first-2840:ℕ))
    (rightMargin : (234000000:ℝ) < quarterEnvelopeMargin B 1398 2840 8383005669941
      T 1 F 98030000000 38090000000 522 (past-1-2840:ℕ)) : HoldsAt n := by
  have last : a<2867 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2840≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2840 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1398) (anchor:=2840)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8383005669941) (late:=T) (squares:=1)
    (refund:=F) (slow:=98030000000) (fast:=38090000000) (rounding:=522) (reserve:=234000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<234000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1398/scale:ℕ):ℤ) -
      ((8383005669941+(∑ i∈Ico 70 329,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1398) («width»:=28913) (offset:=scoreOffset a) (split:=329)
    (F:=F) (B:=B) (H:=8383005669941) (S:=∑ i∈Ico 70 329,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1398-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2842≤a) (last : a<2867)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2856 : a<2856
  · refine verified_panel (first:=2842) (past:=2856) (B:=8784504604437) (T:=164249957877) (F:=190957994006)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2842_eq top2842_eq ?_ margin2842_left margin2842_right
    intro A large one
    exact refund2842 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2842≤a)).trans lo) (by omega)
  by_cases before2860 : a<2860
  · refine verified_panel (first:=2856) (past:=2860) (B:=8785256012172) (T:=152403246284) (F:=190957994006)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2856_eq top2856_eq ?_ margin2856_left margin2856_right
    intro A large one
    exact refund2842 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2842≤a)).trans lo) (by omega)
  by_cases before2862 : a<2862
  · refine verified_panel (first:=2860) (past:=2862) (B:=8785462051429) (T:=149351700474) (F:=190957994006)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2860_eq top2860_eq ?_ margin2860_left margin2860_right
    intro A large one
    exact refund2842 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2842≤a)).trans lo) (by omega)
  by_cases before2866 : a<2866
  · refine verified_panel (first:=2862) (past:=2866) (B:=8785563670218) (T:=147876321161) (F:=209086010606)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2862_eq top2862_eq ?_ margin2862_left margin2862_right
    intro A large one
    exact refund2862 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2862≤a)).trans lo) (by omega)
  refine verified_panel (first:=2866) (past:=2867) (B:=8785764145657) (T:=145021075463) (F:=209086010606)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2866_eq top2866_eq ?_ margin2866_left margin2866_right
  intro A large one
  exact refund2862 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2862≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2842≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2867) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H710
