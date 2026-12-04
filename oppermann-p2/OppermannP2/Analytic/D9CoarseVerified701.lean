import OppermannP2.Analytic.D9RunTable701
import OppermannP2.Analytic.D9RunTableDual701
import OppermannP2.Analytic.D9TerminalNumbers701
import OppermannP2.Analytic.D9QuarterPairs701
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H701

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers701
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2830) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2804≤first) (earlier : first≤a)
    (last : a<2830) :
    (∑ i∈Ico 324 345,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1380 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7103) (first:=first) (h:=a)
      (Y:=1380) (split:=324) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2804) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2804≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 324) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1380)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry701.checked Registry701.lookup Registry701.packedPrice
    Registry701.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 324,spatialAt a i:ℕ):ℝ) ≤
      (101910000000:ℝ)*quarterSlowRatio^(a-2804)+(38010000000:ℝ)*quarterFastRatio^(a-2804)+512 := by
  have cap : (∑ i∈Ico 70 324,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤139920000000 := by
    calc
      _ = ∑ i∈Ico 70 324,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry701.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 38010000000 ≤ ∑ i∈Ico 70 324,runFastSpatial i :=
    (by decide : 38010000000 ≤ 38020000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 324) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2804) 139920000000 38010000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2804_eq : rough 2804 = 8782207864150 := by decide +kernel

private theorem top2804_eq : top 2804 = 176962196379 := by decide +kernel

private theorem margin2804_left :
    751000000 < quarterEnvelopeMargin 8782207864150 1380 2804 8340622865999
      176962196379 1 165288482298 101910000000 38010000000 512 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2804_right :
    751000000 < quarterEnvelopeMargin 8782207864150 1380 2804 8340622865999
      176962196379 1 165288482298 101910000000 38010000000 512 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2820_eq : rough 2820 = 8783223096107 := by decide +kernel

private theorem top2820_eq : top 2820 = 162517168484 := by decide +kernel

private theorem margin2820_left :
    751000000 < quarterEnvelopeMargin 8783223096107 1380 2804 8340622865999
      162517168484 1 165288482298 101910000000 38010000000 512 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2820_right :
    751000000 < quarterEnvelopeMargin 8783223096107 1380 2804 8340622865999
      162517168484 1 165288482298 101910000000 38010000000 512 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2824_eq : rough 2824 = 8783465675863 := by decide +kernel

private theorem top2824_eq : top 2824 = 159297028788 := by decide +kernel

private theorem margin2824_left :
    751000000 < quarterEnvelopeMargin 8783465675863 1380 2804 8340622865999
      159297028788 1 182059324931 101910000000 38010000000 512 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2824_right :
    751000000 < quarterEnvelopeMargin 8783465675863 1380 2804 8340622865999
      159297028788 1 182059324931 101910000000 38010000000 512 (23:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2828_eq : rough 2828 = 8783703914348 := by decide +kernel

private theorem top2828_eq : top 2828 = 156215688526 := by decide +kernel

private theorem margin2828_left :
    751000000 < quarterEnvelopeMargin 8783703914348 1380 2804 8340622865999
      156215688526 1 182059324931 101910000000 38010000000 512 (24:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2828_right :
    751000000 < quarterEnvelopeMargin 8783703914348 1380 2804 8340622865999
      156215688526 1 182059324931 101910000000 38010000000 512 (25:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2804≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2830)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1380*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1380 m)
    (leftMargin : (751000000:ℝ) < quarterEnvelopeMargin B 1380 2804 8340622865999
      T 1 F 101910000000 38010000000 512 (first-2804:ℕ))
    (rightMargin : (751000000:ℝ) < quarterEnvelopeMargin B 1380 2804 8340622865999
      T 1 F 101910000000 38010000000 512 (past-1-2804:ℕ)) : HoldsAt n := by
  have last : a<2830 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2804≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2804 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1380) (anchor:=2804)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8340622865999) (late:=T) (squares:=1)
    (refund:=F) (slow:=101910000000) (fast:=38010000000) (rounding:=512) (reserve:=751000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<751000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1380/scale:ℕ):ℤ) -
      ((8340622865999+(∑ i∈Ico 70 324,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1380) («width»:=28913) (offset:=scoreOffset a) (split:=324)
    (F:=F) (B:=B) (H:=8340622865999) (S:=∑ i∈Ico 70 324,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1380-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2804≤a) (last : a<2830)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2820 : a<2820
  · refine verified_panel (first:=2804) (past:=2820) (B:=8782207864150) (T:=176962196379) (F:=165288482298)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2804_eq top2804_eq ?_ margin2804_left margin2804_right
    intro A large one
    exact refund2804 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2804≤a)).trans lo) (by omega)
  by_cases before2824 : a<2824
  · refine verified_panel (first:=2820) (past:=2824) (B:=8783223096107) (T:=162517168484) (F:=165288482298)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2820_eq top2820_eq ?_ margin2820_left margin2820_right
    intro A large one
    exact refund2804 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2804≤a)).trans lo) (by omega)
  by_cases before2828 : a<2828
  · refine verified_panel (first:=2824) (past:=2828) (B:=8783465675863) (T:=159297028788) (F:=182059324931)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2824_eq top2824_eq ?_ margin2824_left margin2824_right
    intro A large one
    exact refund2824 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2824≤a)).trans lo) (by omega)
  refine verified_panel (first:=2828) (past:=2830) (B:=8783703914348) (T:=156215688526) (F:=182059324931)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2828_eq top2828_eq ?_ margin2828_left margin2828_right
  intro A large one
  exact refund2824 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2824≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2804≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2830) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H701
