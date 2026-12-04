import OppermannP2.Analytic.D9WeightedPairs620Wide
import OppermannP2.Analytic.D9WeightedLedgerHeight622Sharp
import OppermannP2.Analytic.D9WeightedPairs622Sharp
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H622Sharp

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff256 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers622Sharp
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=168) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2501) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2491≤first) (earlier : first≤a)
    (last : a<2501) :
    (∑ i∈Ico 282 303,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1212 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7099) (first:=first) (h:=a)
      (Y:=1212) (split:=282) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2491_eq : rough 2491 = 8777984321477 := by decide +kernel
private theorem top2491_eq : top 2491 = 186622234539 := by decide +kernel

private theorem margin2491_left :
    2384000000 < quarterEnvelopeMargin 8777984321477 1212 2491 8129794280075
      186622234539 1 134420293240 96008536134 0 436 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2491_right :
    2384000000 < quarterEnvelopeMargin 8777984321477 1212 2491 8129794280075
      186622234539 1 134420293240 96008536134 0 436 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2495_eq : rough 2495 = 8778353271268 := by decide +kernel
private theorem top2495_eq : top 2495 = 183057171491 := by decide +kernel

private theorem margin2495_left :
    2384000000 < quarterEnvelopeMargin 8778353271268 1212 2491 8129794280075
      183057171491 1 137871442053 96008536134 0 436 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2495_right :
    2384000000 < quarterEnvelopeMargin 8778353271268 1212 2491 8129794280075
      183057171491 1 137871442053 96008536134 0 436 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2498_eq : rough 2498 = 8778715095147 := by decide +kernel
private theorem top2498_eq : top 2498 = 179642183070 := by decide +kernel

private theorem margin2498_left :
    2384000000 < quarterEnvelopeMargin 8778715095147 1212 2491 8129794280075
      179642183070 1 140965442578 96008536134 0 436 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2498_right :
    2384000000 < quarterEnvelopeMargin 8778715095147 1212 2491 8129794280075
      179642183070 1 140965442578 96008536134 0 436 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2500_eq : rough 2500 = 8778893375532 := by decide +kernel
private theorem top2500_eq : top 2500 = 177987670820 := by decide +kernel

private theorem margin2500_left :
    2384000000 < quarterEnvelopeMargin 8778893375532 1212 2491 8129794280075
      177987670820 1 142631949550 96008536134 0 436 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2500_right :
    2384000000 < quarterEnvelopeMargin 8778893375532 1212 2491 8129794280075
      177987670820 1 142631949550 96008536134 0 436 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2491≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2501)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1212*halfTableVolume n 256 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 256),
          halfTent n A m*refund (a+1:ℕ) 1212 m)
    (leftMargin : (2384000000:ℝ) < quarterEnvelopeMargin B 1212 2491 8129794280075
      T 1 F 96008536134 0 436 (first-2491:ℕ))
    (rightMargin : (2384000000:ℝ) < quarterEnvelopeMargin B 1212 2491 8129794280075
      T 1 F 96008536134 0 436 (past-1-2491:ℕ)) : HoldsAt n := by
  have last : a<2501 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2491≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2491 256 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1212) (anchor:=2491)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8129794280075) (late:=T) (squares:=1)
    (refund:=F) (slow:=96008536134) (fast:=0) (rounding:=436) (reserve:=2384000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<2384000000).trans margin
  have square_cast : (dyadicSquareDebit a 256 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1212/scale:ℕ):ℤ) -
      ((8129794280075+(∑ i∈Ico 64 282,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 256 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=256) (Y:=1212) («width»:=28913) (offset:=scoreOffset a) (split:=282)
    (F:=F) (B:=B) (H:=8129794280075) (S:=∑ i∈Ico 64 282,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (256/4) ((1212-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2491≤a) (last : a<2501)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2495 : a<2495
  · refine verified_panel (first:=2491) (past:=2495) (B:=8777984321477) (T:=186622234539) (F:=134420293240)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2491_eq top2491_eq ?_ margin2491_left margin2491_right
    intro A large one
    exact OppermannP2.D9Terminal.H620Wide.refund2490 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2490≤a)).trans lo) (by omega)
  by_cases before2498 : a<2498
  · refine verified_panel (first:=2495) (past:=2498) (B:=8778353271268) (T:=183057171491) (F:=137871442053)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2495_eq top2495_eq ?_ margin2495_left margin2495_right
    intro A large one
    exact refund2495 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2495≤a)).trans lo) (by omega)
  by_cases before2500 : a<2500
  · refine verified_panel (first:=2498) (past:=2500) (B:=8778715095147) (T:=179642183070) (F:=140965442578)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2498_eq top2498_eq ?_ margin2498_left margin2498_right
    intro A large one
    exact refund2498 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2498≤a)).trans lo) (by omega)
  refine verified_panel (first:=2500) (past:=2501) (B:=8778893375532) (T:=177987670820) (F:=142631949550)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2500_eq top2500_eq ?_ margin2500_left margin2500_right
  intro A large one
  exact refund2500 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2500≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2491≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2501) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H622Sharp
