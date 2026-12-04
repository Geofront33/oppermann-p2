import OppermannP2.Analytic.D9RunTable738
import OppermannP2.Analytic.D9RunTableDual738
import OppermannP2.Analytic.D9TerminalNumbers738
import OppermannP2.Analytic.D9QuarterPairs738
import OppermannP2.Analytic.D9RunDualQuarterReceipts
import OppermannP2.HalfTableHighD3Monotone

/-! Quarter-score endpoint panels using one spatial ledger and the Z282 unit bank. -/

namespace OppermannP2.D9Terminal.H738

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff282 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers738
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=194) (runQuarter4_join 7229 88 192 2 _ _ _
    HalfTable.Packed.MiddleQuarter280.seed_checked replay_checked)

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2976) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2952≤first) (earlier : first≤a)
    (last : a<2976) :
    (∑ i∈Ico 342 363,markedBitWords (expandQuarter physical) (scoreOffset a) 282 1450 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7102) (first:=first) (h:=a)
      (Y:=1450) (split:=342) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private def spatialAt (a i : ℕ) : ℕ :=
  quarterSpatialWord (a-2952) (runSpatial i-runFastSpatial i) (runFastSpatial i)

private theorem spatialAt_sound {n A i a : ℕ} (hn : 1999≤n)
    (side : A=n^2 ∨ A=n*(n+1)) (later : 2952≤a)
    (score : (2:ℕ)^a≤(n^2+2*n)^4) (hi : i∈Ico 70 342) :
    |halfTentRectangle n A (upperModuli 282 (level i)) (primesInBit anchor i) sieveSign (weight 1450)| ≤
      value (spatialAt a i)*halfTableVolume n 282 := by
  have accepted := runChecked_of_mem hi
  have theta := CompactThetaCount.theta4
  apply RunReceipt.spatialWord_sound_dual_quarter Registry738.checked Registry738.lookup Registry738.packedPrice
    Registry738.packedPrice_eq physicalProfile
    accepted.2 theta (by decide) (show i∈anchor.bits from hi) accepted.1 hn side later score
  intro r hr
  have levelLarge : 9≤level i := accepted.1
  have live : r<(level i+3)/4-2 := by unfold lastBit at hr; omega
  exact modulus_count anchor (by decide)
    live (by omega : level i≤4*((level i+3)/4)) physicalProfile
    (fun _ low high => physical_support theta low high (profile_level_fit i))

private theorem spatialAt_total (a : ℕ) :
    ((∑ i∈Ico 70 342,spatialAt a i:ℕ):ℝ) ≤
      (90620000000:ℝ)*quarterSlowRatio^(a-2952)+(35210000000:ℝ)*quarterFastRatio^(a-2952)+548 := by
  have cap : (∑ i∈Ico 70 342,((runSpatial i-runFastSpatial i)+runFastSpatial i:ℕ))≤125830000000 := by
    calc
      _ = ∑ i∈Ico 70 342,runSpatial i := by
        apply sum_congr rfl
        intro i _
        exact Nat.sub_add_cancel (RunReceipt.fastSpatialWord_le Registry738.packedPrice anchor i (runReceipts i))
      _ ≤ _ := runSpatial_total.le.trans (by decide)
  have paid : 35210000000 ≤ ∑ i∈Ico 70 342,runFastSpatial i :=
    (by decide : 35210000000 ≤ 35210000000).trans runFastSpatial_total
  have charge := sum_quarterSpatialWord_le (Ico 70 342) (fun i => runSpatial i-runFastSpatial i)
    runFastSpatial (a-2952) 125830000000 35210000000 cap paid
  norm_num [Nat.card_Ico] at charge
  rw [Nat.cast_sum]
  exact charge.trans (add_le_add le_rfl (by norm_num))

private theorem rough2952_eq : rough 2952 = 8789290567659 := by decide +kernel

private theorem top2952_eq : top 2952 = 147540775057 := by decide +kernel

private theorem margin2952_left :
    1069000000 < quarterEnvelopeMargin 8789290567659 1450 2952 8462355569101
      147540775057 1 274661481448 90620000000 35210000000 548 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2952_right :
    1069000000 < quarterEnvelopeMargin 8789290567659 1450 2952 8462355569101
      147540775057 1 274661481448 90620000000 35210000000 548 (13:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2966_eq : rough 2966 = 8789742546766 := by decide +kernel

private theorem top2966_eq : top 2966 = 137271855936 := by decide +kernel

private theorem margin2966_left :
    1069000000 < quarterEnvelopeMargin 8789742546766 1450 2952 8462355569101
      137271855936 1 274661481448 90620000000 35210000000 548 (14:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2966_right :
    1069000000 < quarterEnvelopeMargin 8789742546766 1450 2952 8462355569101
      137271855936 1 274661481448 90620000000 35210000000 548 (17:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2970_eq : rough 2970 = 8789866311685 := by decide +kernel

private theorem top2970_eq : top 2970 = 134621008545 := by decide +kernel

private theorem margin2970_left :
    1069000000 < quarterEnvelopeMargin 8789866311685 1450 2952 8462355569101
      134621008545 1 292146998310 90620000000 35210000000 548 (18:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2970_right :
    1069000000 < quarterEnvelopeMargin 8789866311685 1450 2952 8462355569101
      134621008545 1 292146998310 90620000000 35210000000 548 (23:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2952≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2976)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1450*halfTableVolume n 282 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 282),
          halfTent n A m*refund (a+1:ℕ) 1450 m)
    (leftMargin : (1069000000:ℝ) < quarterEnvelopeMargin B 1450 2952 8462355569101
      T 1 F 90620000000 35210000000 548 (first-2952:ℕ))
    (rightMargin : (1069000000:ℝ) < quarterEnvelopeMargin B 1450 2952 8462355569101
      T 1 F 90620000000 35210000000 548 (past-1-2952:ℕ)) : HoldsAt n := by
  have last : a<2976 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2952≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2952 282 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1450) (anchor:=2952)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8462355569101) (late:=T) (squares:=1)
    (refund:=F) (slow:=90620000000) (fast:=35210000000) (rounding:=548) (reserve:=1069000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal (spatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1069000000).trans margin
  have square_cast : (dyadicSquareDebit a 282 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1450/scale:ℕ):ℤ) -
      ((8462355569101+(∑ i∈Ico 70 342,spatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 282 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=282) (Y:=1450) («width»:=28913) (offset:=scoreOffset a) (split:=342)
    (F:=F) (B:=B) (H:=8462355569101) (S:=∑ i∈Ico 70 342,spatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (spatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (282/4) ((1450-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2952≤a) (last : a<2976)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2966 : a<2966
  · refine verified_panel (first:=2952) (past:=2966) (B:=8789290567659) (T:=147540775057) (F:=274661481448)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2952_eq top2952_eq ?_ margin2952_left margin2952_right
    intro A large one
    exact refund2952 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2952≤a)).trans lo) (by omega)
  by_cases before2970 : a<2970
  · refine verified_panel (first:=2966) (past:=2970) (B:=8789742546766) (T:=137271855936) (F:=274661481448)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2966_eq top2966_eq ?_ margin2966_left margin2966_right
    intro A large one
    exact refund2952 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2952≤a)).trans lo) (by omega)
  refine verified_panel (first:=2970) (past:=2976) (B:=8789866311685) (T:=134621008545) (F:=292146998310)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2970_eq top2970_eq ?_ margin2970_left margin2970_right
  intro A large one
  exact refund2968 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2968≤a)).trans lo) (by omega)

theorem verified_score {n : ℕ} (lo : 2^2952≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2976) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms verified_score

theorem verified {n : ℕ} (lo : 2^738≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^744) : HoldsAt n := by
  apply verified_score ((quarter_score_le_iff _ 738).mpr lo)
  rw [show 2976=(744:ℕ)*4 by decide,pow_mul]
  exact Nat.pow_lt_pow_left hi (by decide)

#print axioms verified

end OppermannP2.D9Terminal.H738
