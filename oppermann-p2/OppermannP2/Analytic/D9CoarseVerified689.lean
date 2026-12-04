import OppermannP2.Analytic.D9RunTable689
import OppermannP2.Analytic.D9RunTableDual689
import OppermannP2.Analytic.D9TerminalNumbers689
import OppermannP2.Analytic.D9QuarterPairs689
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H689

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers689
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2781) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2756≤first) (earlier : first≤a)
    (last : a<2781) :
    (∑ i∈Ico 317 338,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1352 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7099) (first:=first) (h:=a)
      (Y:=1352) (split:=317) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2756) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2756≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 317) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1352)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry689.checked Registry689.lookup Registry689.packedPrice
    Registry689.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 317,spatialAt a i:ℕ):ℝ) ≤
      (105650000000:ℝ)*quarterSlowRatio^(a-2756)+(37860000000:ℝ)*quarterFastRatio^(a-2756)+498 := by
  have cap : (∑ i∈Ico 70 317,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤143510000000 := by
    calc
      _ = ∑ i∈Ico 70 317,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry689.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 37860000000 ≤ ∑ i∈Ico 70 317,runFastSpatial i :=
    (by decide : 37860000000 ≤ 37860000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 317) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2756) 143510000000 37860000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2756_eq : rough 2756 = 8778687088826 := by decide +kernel

private theorem top2756_eq : top 2756 = 176640602493 := by decide +kernel

private theorem margin2756_left :
    1275000000 < quarterEnvelopeMargin 8778687088826 1352 2756 8248791886511
      176640602493 1 136887869642 105650000000 37860000000 498 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2756_right :
    1275000000 < quarterEnvelopeMargin 8778687088826 1352 2756 8248791886511
      176640602493 1 136887869642 105650000000 37860000000 498 (15:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2772_eq : rough 2772 = 8779945302333 := by decide +kernel

private theorem top2772_eq : top 2772 = 162887413605 := by decide +kernel

private theorem margin2772_left :
    1275000000 < quarterEnvelopeMargin 8779945302333 1352 2756 8248791886511
      162887413605 1 136887869642 105650000000 37860000000 498 (16:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2772_right :
    1275000000 < quarterEnvelopeMargin 8779945302333 1352 2756 8248791886511
      162887413605 1 136887869642 105650000000 37860000000 498 (19:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2776_eq : rough 2776 = 8780246115510 := by decide +kernel

private theorem top2776_eq : top 2776 = 159811240702 := by decide +kernel

private theorem margin2776_left :
    1275000000 < quarterEnvelopeMargin 8780246115510 1352 2756 8248791886511
      159811240702 1 152070874602 105650000000 37860000000 498 (20:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2776_right :
    1275000000 < quarterEnvelopeMargin 8780246115510 1352 2756 8248791886511
      159811240702 1 152070874602 105650000000 37860000000 498 (23:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2780_eq : rough 2780 = 8780541614466 := by decide +kernel

private theorem top2780_eq : top 2780 = 156862930451 := by decide +kernel

private theorem margin2780_left :
    1275000000 < quarterEnvelopeMargin 8780541614466 1352 2756 8248791886511
      156862930451 1 152070874602 105650000000 37860000000 498 (24:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2780_right :
    1275000000 < quarterEnvelopeMargin 8780541614466 1352 2756 8248791886511
      156862930451 1 152070874602 105650000000 37860000000 498 (24:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2756≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2781)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1352*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1352 m)
    (leftMargin : (1275000000:ℝ) < quarterEnvelopeMargin B 1352 2756 8248791886511
      T 1 F 105650000000 37860000000 498 (first-2756:ℕ))
    (rightMargin : (1275000000:ℝ) < quarterEnvelopeMargin B 1352 2756 8248791886511
      T 1 F 105650000000 37860000000 498 (past-1-2756:ℕ)) : HoldsAt n := by
  have last : a<2781 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2756≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2756 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1352) (anchor:=2756)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8248791886511) (late:=T) (squares:=1)
    (refund:=F) (slow:=105650000000) (fast:=37860000000) (rounding:=498) (reserve:=1275000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1275000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1352/scale:ℕ):ℤ) -
      ((8248791886511+(∑ i∈Ico 70 317,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1352) («width»:=28913) (offset:=scoreOffset a) (split:=317)
    (F:=F) (B:=B) (H:=8248791886511) (S:=∑ i∈Ico 70 317,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1352-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2756≤a) (last : a<2781)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2772 : a<2772
  · refine verified_panel (first:=2756) (past:=2772) (B:=8778687088826) (T:=176640602493) (F:=136887869642)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2756_eq top2756_eq ?_ margin2756_left margin2756_right
    intro A large one
    exact refund2756 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2756≤a)).trans lo) (by omega)
  by_cases before2776 : a<2776
  · refine verified_panel (first:=2772) (past:=2776) (B:=8779945302333) (T:=162887413605) (F:=136887869642)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2772_eq top2772_eq ?_ margin2772_left margin2772_right
    intro A large one
    exact refund2756 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2756≤a)).trans lo) (by omega)
  by_cases before2780 : a<2780
  · refine verified_panel (first:=2776) (past:=2780) (B:=8780246115510) (T:=159811240702) (F:=152070874602)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2776_eq top2776_eq ?_ margin2776_left margin2776_right
    intro A large one
    exact refund2776 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2776≤a)).trans lo) (by omega)
  refine verified_panel (first:=2780) (past:=2781) (B:=8780541614466) (T:=156862930451) (F:=152070874602)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2780_eq top2780_eq ?_ margin2780_left margin2780_right
  intro A large one
  exact refund2776 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2776≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2756≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2781) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

end OppermannP2.D9Terminal.H689
