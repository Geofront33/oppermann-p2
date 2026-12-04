import OppermannP2.Analytic.D9RunTable697
import OppermannP2.Analytic.D9RunTableDual697
import OppermannP2.Analytic.D9TerminalNumbers697
import OppermannP2.Analytic.D9QuarterPairs697
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H697

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers697
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2814) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2788≤first) (earlier : first≤a)
    (last : a<2814) :
    (∑ i∈Ico 322 343,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1372 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7103) (first:=first) (h:=a)
      (Y:=1372) (split:=322) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2788) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2788≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 322) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1372)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry697.checked Registry697.lookup Registry697.packedPrice
    Registry697.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 322,spatialAt a i:ℕ):ℝ) ≤
      (103640000000:ℝ)*quarterSlowRatio^(a-2788)+(38470000000:ℝ)*quarterFastRatio^(a-2788)+508 := by
  have cap : (∑ i∈Ico 70 322,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤142110000000 := by
    calc
      _ = ∑ i∈Ico 70 322,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry697.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 38470000000 ≤ ∑ i∈Ico 70 322,runFastSpatial i :=
    (by decide : 38470000000 ≤ 38470000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 322) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2788) 142110000000 38470000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2788_eq : rough 2788 = 8781117022025 := by decide +kernel

private theorem top2788_eq : top 2788 = 179072894004 := by decide +kernel

private theorem margin2788_left :
    215000000 < quarterEnvelopeMargin 8781117022025 1372 2788 8324908194740
      179072894004 1 155138489062 103640000000 38470000000 508 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2788_right :
    215000000 < quarterEnvelopeMargin 8781117022025 1372 2788 8324908194740
      179072894004 1 155138489062 103640000000 38470000000 508 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2804_eq : rough 2804 = 8782207864150 := by decide +kernel

private theorem top2804_eq : top 2804 = 164455936348 := by decide +kernel

private theorem margin2804_left :
    215000000 < quarterEnvelopeMargin 8782207864150 1372 2788 8324908194740
      164455936348 1 155138489062 103640000000 38470000000 508 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2804_right :
    215000000 < quarterEnvelopeMargin 8782207864150 1372 2788 8324908194740
      164455936348 1 155138489062 103640000000 38470000000 508 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2808_eq : rough 2808 = 8782468562192 := by decide +kernel

private theorem top2808_eq : top 2808 = 161197460422 := by decide +kernel

private theorem margin2808_left :
    215000000 < quarterEnvelopeMargin 8782468562192 1372 2788 8324908194740
      161197460422 1 155138489062 103640000000 38470000000 508 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2808_right :
    215000000 < quarterEnvelopeMargin 8782468562192 1372 2788 8324908194740
      161197460422 1 155138489062 103640000000 38470000000 508 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2809_eq : rough 2809 = 8782468562192 := by decide +kernel

private theorem top2809_eq : top 2809 = 161197460422 := by decide +kernel

private theorem margin2809_left :
    215000000 < quarterEnvelopeMargin 8782468562192 1372 2788 8324908194740
      161197460422 1 171571071366 103640000000 38470000000 508 (21:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2809_right :
    215000000 < quarterEnvelopeMargin 8782468562192 1372 2788 8324908194740
      161197460422 1 171571071366 103640000000 38470000000 508 (23:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2812_eq : rough 2812 = 8782724615220 := by decide +kernel

private theorem top2812_eq : top 2812 = 158079432357 := by decide +kernel

private theorem margin2812_left :
    215000000 < quarterEnvelopeMargin 8782724615220 1372 2788 8324908194740
      158079432357 1 171571071366 103640000000 38470000000 508 (24:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2812_right :
    215000000 < quarterEnvelopeMargin 8782724615220 1372 2788 8324908194740
      158079432357 1 171571071366 103640000000 38470000000 508 (25:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2788≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2814)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1372*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1372 m)
    (leftMargin : (215000000:ℝ) < quarterEnvelopeMargin B 1372 2788 8324908194740
      T 1 F 103640000000 38470000000 508 (first-2788:ℕ))
    (rightMargin : (215000000:ℝ) < quarterEnvelopeMargin B 1372 2788 8324908194740
      T 1 F 103640000000 38470000000 508 (past-1-2788:ℕ)) : HoldsAt n := by
  have last : a<2814 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2788≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2788 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1372) (anchor:=2788)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8324908194740) (late:=T) (squares:=1)
    (refund:=F) (slow:=103640000000) (fast:=38470000000) (rounding:=508) (reserve:=215000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<215000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1372/scale:ℕ):ℤ) -
      ((8324908194740+(∑ i∈Ico 70 322,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1372) («width»:=28913) (offset:=scoreOffset a) (split:=322)
    (F:=F) (B:=B) (H:=8324908194740) (S:=∑ i∈Ico 70 322,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1372-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2788≤a) (last : a<2814)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2804 : a<2804
  · refine verified_panel (first:=2788) (past:=2804) (B:=8781117022025) (T:=179072894004) (F:=155138489062)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2788_eq top2788_eq ?_ margin2788_left margin2788_right
    intro A large one
    exact refund2788 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2788≤a)).trans lo) (by omega)
  by_cases before2808 : a<2808
  · refine verified_panel (first:=2804) (past:=2808) (B:=8782207864150) (T:=164455936348) (F:=155138489062)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2804_eq top2804_eq ?_ margin2804_left margin2804_right
    intro A large one
    exact refund2788 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2788≤a)).trans lo) (by omega)
  by_cases before2809 : a<2809
  · refine verified_panel (first:=2808) (past:=2809) (B:=8782468562192) (T:=161197460422) (F:=155138489062)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2808_eq top2808_eq ?_ margin2808_left margin2808_right
    intro A large one
    exact refund2788 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2788≤a)).trans lo) (by omega)
  by_cases before2812 : a<2812
  · refine verified_panel (first:=2809) (past:=2812) (B:=8782468562192) (T:=161197460422) (F:=171571071366)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2809_eq top2809_eq ?_ margin2809_left margin2809_right
    intro A large one
    exact refund2809 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2809≤a)).trans lo) (by omega)
  refine verified_panel (first:=2812) (past:=2814) (B:=8782724615220) (T:=158079432357) (F:=171571071366)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2812_eq top2812_eq ?_ margin2812_left margin2812_right
  intro A large one
  exact refund2809 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2809≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2788≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2814) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H697
