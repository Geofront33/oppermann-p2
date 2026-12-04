import OppermannP2.Analytic.D9WeightedLedgerHeight641Sharp
import OppermannP2.Analytic.D9WeightedPairs641Sharp
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H641Sharp

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff264 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers641Sharp
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=176) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2577) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2565≤first) (earlier : first≤a)
    (last : a<2577) :
    (∑ i∈Ico 293 314,markedBitWords (expandQuarter physical) (scoreOffset a) 264 1254 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7105) (first:=first) (h:=a)
      (Y:=1254) (split:=293) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2565_eq : rough 2565 = 8777503765089 := by decide +kernel
private theorem top2565_eq : top 2565 = 181800795932 := by decide +kernel

private theorem margin2565_left :
    74000000 < quarterEnvelopeMargin 8777503765089 1254 2565 8211509034245
      181800795932 1 129681641425 105669603511 0 454 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2565_right :
    74000000 < quarterEnvelopeMargin 8777503765089 1254 2565 8211509034245
      181800795932 1 129681641425 105669603511 0 454 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2568_eq : rough 2568 = 8777870669488 := by decide +kernel
private theorem top2568_eq : top 2568 = 178071641036 := by decide +kernel

private theorem margin2568_left :
    74000000 < quarterEnvelopeMargin 8777870669488 1254 2565 8211509034245
      178071641036 1 132565599419 105669603511 0 454 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2568_right :
    74000000 < quarterEnvelopeMargin 8777870669488 1254 2565 8211509034245
      178071641036 1 132565599419 105669603511 0 454 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2572_eq : rough 2572 = 8778230708975 := by decide +kernel
private theorem top2572_eq : top 2572 = 174507759527 := by decide +kernel

private theorem margin2572_left :
    74000000 < quarterEnvelopeMargin 8778230708975 1254 2565 8211509034245
      174507759527 1 135682120191 105669603511 0 454 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2572_right :
    74000000 < quarterEnvelopeMargin 8778230708975 1254 2565 8211509034245
      174507759527 1 135682120191 105669603511 0 454 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2574_eq : rough 2574 = 8778408192326 := by decide +kernel
private theorem top2574_eq : top 2574 = 172784642792 := by decide +kernel

private theorem margin2574_left :
    74000000 < quarterEnvelopeMargin 8778408192326 1254 2565 8211509034245
      172784642792 1 137257211877 105669603511 0 454 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2574_right :
    74000000 < quarterEnvelopeMargin 8778408192326 1254 2565 8211509034245
      172784642792 1 137257211877 105669603511 0 454 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2576_eq : rough 2576 = 8778584004787 := by decide +kernel
private theorem top2576_eq : top 2576 = 171098993385 := by decide +kernel

private theorem margin2576_left :
    74000000 < quarterEnvelopeMargin 8778584004787 1254 2565 8211509034245
      171098993385 1 138843594309 105669603511 0 454 (11:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2576_right :
    74000000 < quarterEnvelopeMargin 8778584004787 1254 2565 8211509034245
      171098993385 1 138843594309 105669603511 0 454 (11:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2565≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2577)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1254*halfTableVolume n 264 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 264),
          halfTent n A m*refund (a+1:ℕ) 1254 m)
    (leftMargin : (74000000:ℝ) < quarterEnvelopeMargin B 1254 2565 8211509034245
      T 1 F 105669603511 0 454 (first-2565:ℕ))
    (rightMargin : (74000000:ℝ) < quarterEnvelopeMargin B 1254 2565 8211509034245
      T 1 F 105669603511 0 454 (past-1-2565:ℕ)) : HoldsAt n := by
  have last : a<2577 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2565≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2565 264 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1254) (anchor:=2565)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8211509034245) (late:=T) (squares:=1)
    (refund:=F) (slow:=105669603511) (fast:=0) (rounding:=454) (reserve:=74000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<74000000).trans margin
  have square_cast : (dyadicSquareDebit a 264 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1254/scale:ℕ):ℤ) -
      ((8211509034245+(∑ i∈Ico 66 293,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 264 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=264) (Y:=1254) («width»:=28913) (offset:=scoreOffset a) (split:=293)
    (F:=F) (B:=B) (H:=8211509034245) (S:=∑ i∈Ico 66 293,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (264/4) ((1254-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (weightedSpatialAt_sound hn side (anchorUsed.trans loHeight) lower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact credit A large left

private theorem verified_score_cell {n a : ℕ} (first : 2565≤a) (last : a<2577)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2568 : a<2568
  · refine verified_panel (first:=2565) (past:=2568) (B:=8777503765089) (T:=181800795932) (F:=129681641425)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2565_eq top2565_eq ?_ margin2565_left margin2565_right
    intro A large one
    exact refund2565 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2565≤a)).trans lo) (by omega)
  by_cases before2572 : a<2572
  · refine verified_panel (first:=2568) (past:=2572) (B:=8777870669488) (T:=178071641036) (F:=132565599419)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2568_eq top2568_eq ?_ margin2568_left margin2568_right
    intro A large one
    exact refund2568 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2568≤a)).trans lo) (by omega)
  by_cases before2574 : a<2574
  · refine verified_panel (first:=2572) (past:=2574) (B:=8778230708975) (T:=174507759527) (F:=135682120191)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2572_eq top2572_eq ?_ margin2572_left margin2572_right
    intro A large one
    exact refund2572 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2572≤a)).trans lo) (by omega)
  by_cases before2576 : a<2576
  · refine verified_panel (first:=2574) (past:=2576) (B:=8778408192326) (T:=172784642792) (F:=137257211877)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2574_eq top2574_eq ?_ margin2574_left margin2574_right
    intro A large one
    exact refund2574 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2574≤a)).trans lo) (by omega)
  refine verified_panel (first:=2576) (past:=2577) (B:=8778584004787) (T:=171098993385) (F:=138843594309)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2576_eq top2576_eq ?_ margin2576_left margin2576_right
  intro A large one
  exact refund2576 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2576≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2565≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2577) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H641Sharp
