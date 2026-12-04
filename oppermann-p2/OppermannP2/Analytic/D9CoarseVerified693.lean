import OppermannP2.Analytic.D9RunTable693
import OppermannP2.Analytic.D9RunTableDual693
import OppermannP2.Analytic.D9TerminalNumbers693
import OppermannP2.Analytic.D9QuarterPairs693
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H693

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers693
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2797) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2772≤first) (earlier : first≤a)
    (last : a<2797) :
    (∑ i∈Ico 320 341,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1364 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7103) (first:=first) (h:=a)
      (Y:=1364) (split:=320) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2772) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2772≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 320) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1364)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry693.checked Registry693.lookup Registry693.packedPrice
    Registry693.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 320,spatialAt a i:ℕ):ℝ) ≤
      (105610000000:ℝ)*quarterSlowRatio^(a-2772)+(38940000000:ℝ)*quarterFastRatio^(a-2772)+504 := by
  have cap : (∑ i∈Ico 70 320,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤144550000000 := by
    calc
      _ = ∑ i∈Ico 70 320,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry693.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 38940000000 ≤ ∑ i∈Ico 70 320,runFastSpatial i :=
    (by decide : 38940000000 ≤ 38950000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 320) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2772) 144550000000 38940000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2772_eq : rough 2772 = 8779945302333 := by decide +kernel

private theorem top2772_eq : top 2772 = 181221592739 := by decide +kernel

private theorem margin2772_left :
    366000000 < quarterEnvelopeMargin 8779945302333 1364 2772 8309435063258
      181221592739 1 145289255944 105610000000 38940000000 504 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2772_right :
    366000000 < quarterEnvelopeMargin 8779945302333 1364 2772 8309435063258
      181221592739 1 145289255944 105610000000 38940000000 504 (13:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2786_eq : rough 2786 = 8780975091799 := by decide +kernel

private theorem top2786_eq : top 2786 = 168134751382 := by decide +kernel

private theorem margin2786_left :
    366000000 < quarterEnvelopeMargin 8780975091799 1364 2772 8309435063258
      168134751382 1 145289255944 105610000000 38940000000 504 (14:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2786_right :
    366000000 < quarterEnvelopeMargin 8780975091799 1364 2772 8309435063258
      168134751382 1 145289255944 105610000000 38940000000 504 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2792_eq : rough 2792 = 8781397103299 := by decide +kernel

private theorem top2792_eq : top 2792 = 163132115286 := by decide +kernel

private theorem margin2792_left :
    366000000 < quarterEnvelopeMargin 8781397103299 1364 2772 8309435063258
      163132115286 1 160931090815 105610000000 38940000000 504 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2792_right :
    366000000 < quarterEnvelopeMargin 8781397103299 1364 2772 8309435063258
      163132115286 1 160931090815 105610000000 38940000000 504 (24:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2772≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2797)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1364*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1364 m)
    (leftMargin : (366000000:ℝ) < quarterEnvelopeMargin B 1364 2772 8309435063258
      T 1 F 105610000000 38940000000 504 (first-2772:ℕ))
    (rightMargin : (366000000:ℝ) < quarterEnvelopeMargin B 1364 2772 8309435063258
      T 1 F 105610000000 38940000000 504 (past-1-2772:ℕ)) : HoldsAt n := by
  have last : a<2797 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2772≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2772 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1364) (anchor:=2772)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8309435063258) (late:=T) (squares:=1)
    (refund:=F) (slow:=105610000000) (fast:=38940000000) (rounding:=504) (reserve:=366000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<366000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1364/scale:ℕ):ℤ) -
      ((8309435063258+(∑ i∈Ico 70 320,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1364) («width»:=28913) (offset:=scoreOffset a) (split:=320)
    (F:=F) (B:=B) (H:=8309435063258) (S:=∑ i∈Ico 70 320,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1364-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2772≤a) (last : a<2797)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2786 : a<2786
  · refine verified_panel (first:=2772) (past:=2786) (B:=8779945302333) (T:=181221592739) (F:=145289255944)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2772_eq top2772_eq ?_ margin2772_left margin2772_right
    intro A large one
    exact refund2772 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2772≤a)).trans lo) (by omega)
  by_cases before2792 : a<2792
  · refine verified_panel (first:=2786) (past:=2792) (B:=8780975091799) (T:=168134751382) (F:=145289255944)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2786_eq top2786_eq ?_ margin2786_left margin2786_right
    intro A large one
    exact refund2772 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2772≤a)).trans lo) (by omega)
  refine verified_panel (first:=2792) (past:=2797) (B:=8781397103299) (T:=163132115286) (F:=160931090815)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2792_eq top2792_eq ?_ margin2792_left margin2792_right
  intro A large one
  exact refund2792 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2792≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2772≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2797) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H693
