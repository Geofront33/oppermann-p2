import OppermannP2.Analytic.D9RunTable676
import OppermannP2.Analytic.D9RunTableDual676
import OppermannP2.Analytic.D9TerminalNumbers676
import OppermannP2.Analytic.D9QuarterPairs676
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H676

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers676
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2724) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2704≤first) (earlier : first≤a)
    (last : a<2724) :
    (∑ i∈Ico 311 332,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1326 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7104) (first:=first) (h:=a)
      (Y:=1326) (split:=311) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2704) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2704≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 311) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1326)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry676.checked Registry676.lookup Registry676.packedPrice
    Registry676.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 311,spatialAt a i:ℕ):ℝ) ≤
      (84250000000:ℝ)*quarterSlowRatio^(a-2704)+(31220000000:ℝ)*quarterFastRatio^(a-2704)+486 := by
  have cap : (∑ i∈Ico 70 311,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤115470000000 := by
    calc
      _ = ∑ i∈Ico 70 311,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry676.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 31220000000 ≤ ∑ i∈Ico 70 311,runFastSpatial i :=
    (by decide : 31220000000 ≤ 31230000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 311) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2704) 115470000000 31220000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2704_eq : rough 2704 = 8773925429680 := by decide +kernel

private theorem top2704_eq : top 2704 = 177030888347 := by decide +kernel

private theorem margin2704_left :
    1459000000 < quarterEnvelopeMargin 8773925429680 1326 2704 8226072955779
      177030888347 1 107811315120 84250000000 31220000000 486 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2704_right :
    1459000000 < quarterEnvelopeMargin 8773925429680 1326 2704 8226072955779
      177030888347 1 107811315120 84250000000 31220000000 486 (11:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2716_eq : rough 2716 = 8775122863382 := by decide +kernel

private theorem top2716_eq : top 2716 = 166356807729 := by decide +kernel

private theorem margin2716_left :
    1459000000 < quarterEnvelopeMargin 8775122863382 1326 2704 8226072955779
      166356807729 1 107811315120 84250000000 31220000000 486 (12:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2716_right :
    1459000000 < quarterEnvelopeMargin 8775122863382 1326 2704 8226072955779
      166356807729 1 107811315120 84250000000 31220000000 486 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2720_eq : rough 2720 = 8775508203469 := by decide +kernel

private theorem top2720_eq : top 2720 = 163106504854 := by decide +kernel

private theorem margin2720_left :
    1459000000 < quarterEnvelopeMargin 8775508203469 1326 2704 8226072955779
      163106504854 1 118387393283 84250000000 31220000000 486 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2720_right :
    1459000000 < quarterEnvelopeMargin 8775508203469 1326 2704 8226072955779
      163106504854 1 118387393283 84250000000 31220000000 486 (17:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2722_eq : rough 2722 = 8775698349128 := by decide +kernel

private theorem top2722_eq : top 2722 = 161534087636 := by decide +kernel

private theorem margin2722_left :
    1459000000 < quarterEnvelopeMargin 8775698349128 1326 2704 8226072955779
      161534087636 1 118387393283 84250000000 31220000000 486 (18:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2722_right :
    1459000000 < quarterEnvelopeMargin 8775698349128 1326 2704 8226072955779
      161534087636 1 118387393283 84250000000 31220000000 486 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2704≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2724)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1326*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1326 m)
    (leftMargin : (1459000000:ℝ) < quarterEnvelopeMargin B 1326 2704 8226072955779
      T 1 F 84250000000 31220000000 486 (first-2704:ℕ))
    (rightMargin : (1459000000:ℝ) < quarterEnvelopeMargin B 1326 2704 8226072955779
      T 1 F 84250000000 31220000000 486 (past-1-2704:ℕ)) : HoldsAt n := by
  have last : a<2724 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2704≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2704 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1326) (anchor:=2704)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8226072955779) (late:=T) (squares:=1)
    (refund:=F) (slow:=84250000000) (fast:=31220000000) (rounding:=486) (reserve:=1459000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1459000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1326/scale:ℕ):ℤ) -
      ((8226072955779+(∑ i∈Ico 70 311,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1326) («width»:=28913) (offset:=scoreOffset a) (split:=311)
    (F:=F) (B:=B) (H:=8226072955779) (S:=∑ i∈Ico 70 311,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1326-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2704≤a) (last : a<2724)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2716 : a<2716
  · refine verified_panel (first:=2704) (past:=2716) (B:=8773925429680) (T:=177030888347) (F:=107811315120)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2704_eq top2704_eq ?_ margin2704_left margin2704_right
    intro A large one
    exact refund2704 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2704≤a)).trans lo) (by omega)
  by_cases before2720 : a<2720
  · refine verified_panel (first:=2716) (past:=2720) (B:=8775122863382) (T:=166356807729) (F:=107811315120)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2716_eq top2716_eq ?_ margin2716_left margin2716_right
    intro A large one
    exact refund2704 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2704≤a)).trans lo) (by omega)
  by_cases before2722 : a<2722
  · refine verified_panel (first:=2720) (past:=2722) (B:=8775508203469) (T:=163106504854) (F:=118387393283)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2720_eq top2720_eq ?_ margin2720_left margin2720_right
    intro A large one
    exact refund2720 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2720≤a)).trans lo) (by omega)
  refine verified_panel (first:=2722) (past:=2724) (B:=8775698349128) (T:=161534087636) (F:=118387393283)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2722_eq top2722_eq ?_ margin2722_left margin2722_right
  intro A large one
  exact refund2720 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2720≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2704≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2724) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

theorem verified {n : ℕ} (lo : 2^676≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^681) : HoldsAt n := by
  apply verified_score ((quarter_score_le_iff _ 676).mpr lo)
  rw [show 2724=(681:ℕ)*4 by decide,pow_mul]
  exact Nat.pow_lt_pow_left hi (by decide)

#print axioms verified

end OppermannP2.D9Terminal.H676
