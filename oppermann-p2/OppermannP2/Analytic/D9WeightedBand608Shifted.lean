import OppermannP2.Analytic.D9WeightedLedgerHeight608Shifted
import OppermannP2.Analytic.D9WeightedPairs608Shifted
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H608Shifted

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff256 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers608Shifted
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=168) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2440) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2432≤first) (earlier : first≤a)
    (last : a<2440) :
    (∑ i∈Ico 277 298,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1189 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7110) (first:=first) (h:=a)
      (Y:=1189) (split:=277) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2432_eq : rough 2432 = 8771746926359 := by decide +kernel
private theorem top2432_eq : top 2432 = 194839793423 := by decide +kernel

private theorem margin2432_left :
    544000000 < quarterEnvelopeMargin 8771746926359 1189 2432 8156467927235
      194839793423 1 97832261298 111612130585 0 426 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2432_right :
    544000000 < quarterEnvelopeMargin 8771746926359 1189 2432 8156467927235
      194839793423 1 97832261298 111612130585 0 426 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2434_eq : rough 2434 = 8771992294962 := by decide +kernel
private theorem top2434_eq : top 2434 = 192783780647 := by decide +kernel

private theorem margin2434_left :
    544000000 < quarterEnvelopeMargin 8771992294962 1189 2432 8156467927235
      192783780647 1 99178523092 111612130585 0 426 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2434_right :
    544000000 < quarterEnvelopeMargin 8771992294962 1189 2432 8156467927235
      192783780647 1 99178523092 111612130585 0 426 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2436_eq : rough 2436 = 8772235319378 := by decide +kernel
private theorem top2436_eq : top 2436 = 190773757688 := by decide +kernel

private theorem margin2436_left :
    544000000 < quarterEnvelopeMargin 8772235319378 1189 2432 8156467927235
      190773757688 1 100536323868 111612130585 0 426 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2436_right :
    544000000 < quarterEnvelopeMargin 8772235319378 1189 2432 8156467927235
      190773757688 1 100536323868 111612130585 0 426 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2438_eq : rough 2438 = 8772476020900 := by decide +kernel
private theorem top2438_eq : top 2438 = 188808754778 := by decide +kernel

private theorem margin2438_left :
    544000000 < quarterEnvelopeMargin 8772476020900 1189 2432 8156467927235
      188808754778 1 101905666283 111612130585 0 426 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2438_right :
    544000000 < quarterEnvelopeMargin 8772476020900 1189 2432 8156467927235
      188808754778 1 101905666283 111612130585 0 426 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2432≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2440)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1189*halfTableVolume n 256 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 256),
          halfTent n A m*refund (a+1:ℕ) 1189 m)
    (leftMargin : (544000000:ℝ) < quarterEnvelopeMargin B 1189 2432 8156467927235
      T 1 F 111612130585 0 426 (first-2432:ℕ))
    (rightMargin : (544000000:ℝ) < quarterEnvelopeMargin B 1189 2432 8156467927235
      T 1 F 111612130585 0 426 (past-1-2432:ℕ)) : HoldsAt n := by
  have last : a<2440 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2432≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2432 256 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1189) (anchor:=2432)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8156467927235) (late:=T) (squares:=1)
    (refund:=F) (slow:=111612130585) (fast:=0) (rounding:=426) (reserve:=544000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<544000000).trans margin
  have square_cast : (dyadicSquareDebit a 256 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1189/scale:ℕ):ℤ) -
      ((8156467927235+(∑ i∈Ico 64 277,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 256 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=256) (Y:=1189) («width»:=28913) (offset:=scoreOffset a) (split:=277)
    (F:=F) (B:=B) (H:=8156467927235) (S:=∑ i∈Ico 64 277,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (256/4) ((1189-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2432≤a) (last : a<2440)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2434 : a<2434
  · refine verified_panel (first:=2432) (past:=2434) (B:=8771746926359) (T:=194839793423) (F:=97832261298)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2432_eq top2432_eq ?_ margin2432_left margin2432_right
    intro A large one
    exact refund2432 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2432≤a)).trans lo) (by omega)
  by_cases before2436 : a<2436
  · refine verified_panel (first:=2434) (past:=2436) (B:=8771992294962) (T:=192783780647) (F:=99178523092)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2434_eq top2434_eq ?_ margin2434_left margin2434_right
    intro A large one
    exact refund2434 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2434≤a)).trans lo) (by omega)
  by_cases before2438 : a<2438
  · refine verified_panel (first:=2436) (past:=2438) (B:=8772235319378) (T:=190773757688) (F:=100536323868)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2436_eq top2436_eq ?_ margin2436_left margin2436_right
    intro A large one
    exact refund2436 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2436≤a)).trans lo) (by omega)
  refine verified_panel (first:=2438) (past:=2440) (B:=8772476020900) (T:=188808754778) (F:=101905666283)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2438_eq top2438_eq ?_ margin2438_left margin2438_right
  intro A large one
  exact refund2438 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2438≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2432≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2440) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H608Shifted
