import OppermannP2.Analytic.D9RunTable734
import OppermannP2.Analytic.D9RunTableDual734
import OppermannP2.Analytic.D9TerminalNumbers734
import OppermannP2.Analytic.D9QuarterPairs734
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H734

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers734
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2962) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2936≤first) (earlier : first≤a)
    (last : a<2962) :
    (∑ i∈Ico 341 362,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1446 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7105) (first:=first) (h:=a)
      (Y:=1446) (split:=341) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2936) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2936≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 341) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1446)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry734.checked Registry734.lookup Registry734.packedPrice
    Registry734.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 341,spatialAt a i:ℕ):ℝ) ≤
      (89080000000:ℝ)*quarterSlowRatio^(a-2936)+(35260000000:ℝ)*quarterFastRatio^(a-2936)+546 := by
  have cap : (∑ i∈Ico 70 341,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤124340000000 := by
    calc
      _ = ∑ i∈Ico 70 341,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry734.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 35260000000 ≤ ∑ i∈Ico 70 341,runFastSpatial i :=
    (by decide : 35260000000 ≤ 35270000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 341) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2936) 124340000000 35260000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2936_eq : rough 2936 = 8788736370701 := by decide +kernel

private theorem top2936_eq : top 2936 = 155069173801 := by decide +kernel

private theorem margin2936_left :
    773000000 < quarterEnvelopeMargin 8788736370701 1446 2936 8487808058438
      155069173801 1 259846652496 89080000000 35260000000 546 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2936_right :
    773000000 < quarterEnvelopeMargin 8788736370701 1446 2936 8487808058438
      155069173801 1 259846652496 89080000000 35260000000 546 (13:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2950_eq : rough 2950 = 8789223540688 := by decide +kernel

private theorem top2950_eq : top 2950 = 143746804439 := by decide +kernel

private theorem margin2950_left :
    773000000 < quarterEnvelopeMargin 8789223540688 1446 2936 8487808058438
      143746804439 1 259846652496 89080000000 35260000000 546 (14:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2950_right :
    773000000 < quarterEnvelopeMargin 8789223540688 1446 2936 8487808058438
      143746804439 1 259846652496 89080000000 35260000000 546 (17:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2954_eq : rough 2954 = 8789356969207 := by decide +kernel

private theorem top2954_eq : top 2954 = 140832305581 := by decide +kernel

private theorem margin2954_left :
    773000000 < quarterEnvelopeMargin 8789356969207 1446 2936 8487808058438
      140832305581 1 259846652496 89080000000 35260000000 546 (18:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2954_right :
    773000000 < quarterEnvelopeMargin 8789356969207 1446 2936 8487808058438
      140832305581 1 259846652496 89080000000 35260000000 546 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2956_eq : rough 2956 = 8789422750727 := by decide +kernel

private theorem top2956_eq : top 2956 = 139423907691 := by decide +kernel

private theorem margin2956_left :
    773000000 < quarterEnvelopeMargin 8789422750727 1446 2936 8487808058438
      139423907691 1 281135835702 89080000000 35260000000 546 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2956_right :
    773000000 < quarterEnvelopeMargin 8789422750727 1446 2936 8487808058438
      139423907691 1 281135835702 89080000000 35260000000 546 (23:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2960_eq : rough 2960 = 8789552475455 := by decide +kernel

private theorem top2960_eq : top 2960 = 136698912608 := by decide +kernel

private theorem margin2960_left :
    773000000 < quarterEnvelopeMargin 8789552475455 1446 2936 8487808058438
      136698912608 1 281135835702 89080000000 35260000000 546 (24:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2960_right :
    773000000 < quarterEnvelopeMargin 8789552475455 1446 2936 8487808058438
      136698912608 1 281135835702 89080000000 35260000000 546 (25:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2936≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2962)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1446*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1446 m)
    (leftMargin : (773000000:ℝ) < quarterEnvelopeMargin B 1446 2936 8487808058438
      T 1 F 89080000000 35260000000 546 (first-2936:ℕ))
    (rightMargin : (773000000:ℝ) < quarterEnvelopeMargin B 1446 2936 8487808058438
      T 1 F 89080000000 35260000000 546 (past-1-2936:ℕ)) : HoldsAt n := by
  have last : a<2962 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2936≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2936 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1446) (anchor:=2936)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8487808058438) (late:=T) (squares:=1)
    (refund:=F) (slow:=89080000000) (fast:=35260000000) (rounding:=546) (reserve:=773000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<773000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1446/scale:ℕ):ℤ) -
      ((8487808058438+(∑ i∈Ico 70 341,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1446) («width»:=28913) (offset:=scoreOffset a) (split:=341)
    (F:=F) (B:=B) (H:=8487808058438) (S:=∑ i∈Ico 70 341,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1446-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2936≤a) (last : a<2962)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2950 : a<2950
  · refine verified_panel (first:=2936) (past:=2950) (B:=8788736370701) (T:=155069173801) (F:=259846652496)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2936_eq top2936_eq ?_ margin2936_left margin2936_right
    intro A large one
    exact refund2936 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2936≤a)).trans lo) (by omega)
  by_cases before2954 : a<2954
  · refine verified_panel (first:=2950) (past:=2954) (B:=8789223540688) (T:=143746804439) (F:=259846652496)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2950_eq top2950_eq ?_ margin2950_left margin2950_right
    intro A large one
    exact refund2936 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2936≤a)).trans lo) (by omega)
  by_cases before2956 : a<2956
  · refine verified_panel (first:=2954) (past:=2956) (B:=8789356969207) (T:=140832305581) (F:=259846652496)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2954_eq top2954_eq ?_ margin2954_left margin2954_right
    intro A large one
    exact refund2936 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2936≤a)).trans lo) (by omega)
  by_cases before2960 : a<2960
  · refine verified_panel (first:=2956) (past:=2960) (B:=8789422750727) (T:=139423907691) (F:=281135835702)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2956_eq top2956_eq ?_ margin2956_left margin2956_right
    intro A large one
    exact refund2956 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2956≤a)).trans lo) (by omega)
  refine verified_panel (first:=2960) (past:=2962) (B:=8789552475455) (T:=136698912608) (F:=281135835702)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2960_eq top2960_eq ?_ margin2960_left margin2960_right
  intro A large one
  exact refund2956 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2956≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2936≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2962) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H734
