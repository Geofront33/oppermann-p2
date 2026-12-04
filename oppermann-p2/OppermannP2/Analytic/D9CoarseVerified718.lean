import OppermannP2.Analytic.D9RunTable718
import OppermannP2.Analytic.D9RunTableDual718
import OppermannP2.Analytic.D9TerminalNumbers718
import OppermannP2.Analytic.D9QuarterPairs718
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H718

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers718
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2898) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2872≤first) (earlier : first≤a)
    (last : a<2898) :
    (∑ i∈Ico 333 354,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1414 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7105) (first:=first) (h:=a)
      (Y:=1414) (split:=333) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2872) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2872≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 333) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1414)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry718.checked Registry718.lookup Registry718.packedPrice
    Registry718.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 333,spatialAt a i:ℕ):ℝ) ≤
      (95300000000:ℝ)*quarterSlowRatio^(a-2872)+(37150000000:ℝ)*quarterFastRatio^(a-2872)+530 := by
  have cap : (∑ i∈Ico 70 333,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤132450000000 := by
    calc
      _ = ∑ i∈Ico 70 333,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry718.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 37150000000 ≤ ∑ i∈Ico 70 333,runFastSpatial i :=
    (by decide : 37150000000 ≤ 37150000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 333) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2872) 132450000000 37150000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2872_eq : rough 2872 = 8786058070561 := by decide +kernel

private theorem top2872_eq : top 2872 = 162301255488 := by decide +kernel

private theorem margin2872_left :
    2043000000 < quarterEnvelopeMargin 8786058070561 1414 2872 8416563000648
      162301255488 1 211666349314 95300000000 37150000000 530 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2872_right :
    2043000000 < quarterEnvelopeMargin 8786058070561 1414 2872 8416563000648
      162301255488 1 211666349314 95300000000 37150000000 530 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2888_eq : rough 2888 = 8786803491199 := by decide +kernel

private theorem top2888_eq : top 2888 = 148909464371 := by decide +kernel

private theorem margin2888_left :
    2043000000 < quarterEnvelopeMargin 8786803491199 1414 2872 8416563000648
      148909464371 1 211666349314 95300000000 37150000000 530 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2888_right :
    2043000000 < quarterEnvelopeMargin 8786803491199 1414 2872 8416563000648
      148909464371 1 211666349314 95300000000 37150000000 530 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2892_eq : rough 2892 = 8786981442642 := by decide +kernel

private theorem top2892_eq : top 2892 = 145927741027 := by decide +kernel

private theorem margin2892_left :
    2043000000 < quarterEnvelopeMargin 8786981442642 1414 2872 8416563000648
      145927741027 1 230796999397 95300000000 37150000000 530 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2892_right :
    2043000000 < quarterEnvelopeMargin 8786981442642 1414 2872 8416563000648
      145927741027 1 230796999397 95300000000 37150000000 530 (23:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2896_eq : rough 2896 = 8787156146818 := by decide +kernel

private theorem top2896_eq : top 2896 = 143075868773 := by decide +kernel

private theorem margin2896_left :
    2043000000 < quarterEnvelopeMargin 8787156146818 1414 2872 8416563000648
      143075868773 1 230796999397 95300000000 37150000000 530 (24:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2896_right :
    2043000000 < quarterEnvelopeMargin 8787156146818 1414 2872 8416563000648
      143075868773 1 230796999397 95300000000 37150000000 530 (25:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2872≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2898)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1414*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1414 m)
    (leftMargin : (2043000000:ℝ) < quarterEnvelopeMargin B 1414 2872 8416563000648
      T 1 F 95300000000 37150000000 530 (first-2872:ℕ))
    (rightMargin : (2043000000:ℝ) < quarterEnvelopeMargin B 1414 2872 8416563000648
      T 1 F 95300000000 37150000000 530 (past-1-2872:ℕ)) : HoldsAt n := by
  have last : a<2898 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2872≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2872 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1414) (anchor:=2872)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8416563000648) (late:=T) (squares:=1)
    (refund:=F) (slow:=95300000000) (fast:=37150000000) (rounding:=530) (reserve:=2043000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<2043000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1414/scale:ℕ):ℤ) -
      ((8416563000648+(∑ i∈Ico 70 333,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1414) («width»:=28913) (offset:=scoreOffset a) (split:=333)
    (F:=F) (B:=B) (H:=8416563000648) (S:=∑ i∈Ico 70 333,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1414-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2872≤a) (last : a<2898)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2888 : a<2888
  · refine verified_panel (first:=2872) (past:=2888) (B:=8786058070561) (T:=162301255488) (F:=211666349314)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2872_eq top2872_eq ?_ margin2872_left margin2872_right
    intro A large one
    exact refund2872 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2872≤a)).trans lo) (by omega)
  by_cases before2892 : a<2892
  · refine verified_panel (first:=2888) (past:=2892) (B:=8786803491199) (T:=148909464371) (F:=211666349314)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2888_eq top2888_eq ?_ margin2888_left margin2888_right
    intro A large one
    exact refund2872 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2872≤a)).trans lo) (by omega)
  by_cases before2896 : a<2896
  · refine verified_panel (first:=2892) (past:=2896) (B:=8786981442642) (T:=145927741027) (F:=230796999397)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2892_eq top2892_eq ?_ margin2892_left margin2892_right
    intro A large one
    exact refund2892 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2892≤a)).trans lo) (by omega)
  refine verified_panel (first:=2896) (past:=2898) (B:=8787156146818) (T:=143075868773) (F:=230796999397)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2896_eq top2896_eq ?_ margin2896_left margin2896_right
  intro A large one
  exact refund2892 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2892≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2872≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2898) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H718
