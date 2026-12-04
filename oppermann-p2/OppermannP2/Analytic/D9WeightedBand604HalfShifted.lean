import OppermannP2.Analytic.D9WeightedLedgerHeight604HalfShifted
import OppermannP2.Analytic.D9WeightedPairs604HalfShifted
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H604HalfShifted

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff256 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers604HalfShifted
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=168) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2422) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2418≤first) (earlier : first≤a)
    (last : a<2422) :
    (∑ i∈Ico 275 296,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1181 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7111) (first:=first) (h:=a)
      (Y:=1181) (split:=275) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2418_eq : rough 2418 = 8769961881609 := by decide +kernel
private theorem top2418_eq : top 2418 = 195463605528 := by decide +kernel

private theorem margin2418_left :
    1048000000 < quarterEnvelopeMargin 8769961881609 1181 2418 8143462035977
      195463605528 1 90446193031 95339218114 0 422 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2418_right :
    1048000000 < quarterEnvelopeMargin 8769961881609 1181 2418 8143462035977
      195463605528 1 90446193031 95339218114 0 422 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2420_eq : rough 2420 = 8770224271320 := by decide +kernel
private theorem top2420_eq : top 2420 = 193425707698 := by decide +kernel

private theorem margin2420_left :
    1048000000 < quarterEnvelopeMargin 8770224271320 1181 2418 8143462035977
      193425707698 1 91734183935 95339218114 0 422 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2420_right :
    1048000000 < quarterEnvelopeMargin 8770224271320 1181 2418 8143462035977
      193425707698 1 91734183935 95339218114 0 422 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2418≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2422)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1181*halfTableVolume n 256 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 256),
          halfTent n A m*refund (a+1:ℕ) 1181 m)
    (leftMargin : (1048000000:ℝ) < quarterEnvelopeMargin B 1181 2418 8143462035977
      T 1 F 95339218114 0 422 (first-2418:ℕ))
    (rightMargin : (1048000000:ℝ) < quarterEnvelopeMargin B 1181 2418 8143462035977
      T 1 F 95339218114 0 422 (past-1-2418:ℕ)) : HoldsAt n := by
  have last : a<2422 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2418≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2418 256 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1181) (anchor:=2418)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8143462035977) (late:=T) (squares:=1)
    (refund:=F) (slow:=95339218114) (fast:=0) (rounding:=422) (reserve:=1048000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1048000000).trans margin
  have square_cast : (dyadicSquareDebit a 256 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1181/scale:ℕ):ℤ) -
      ((8143462035977+(∑ i∈Ico 64 275,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 256 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=256) (Y:=1181) («width»:=28913) (offset:=scoreOffset a) (split:=275)
    (F:=F) (B:=B) (H:=8143462035977) (S:=∑ i∈Ico 64 275,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (256/4) ((1181-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2418≤a) (last : a<2422)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2420 : a<2420
  · refine verified_panel (first:=2418) (past:=2420) (B:=8769961881609) (T:=195463605528) (F:=90446193031)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2418_eq top2418_eq ?_ margin2418_left margin2418_right
    intro A large one
    exact refund2418 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2418≤a)).trans lo) (by omega)
  refine verified_panel (first:=2420) (past:=2422) (B:=8770224271320) (T:=193425707698) (F:=91734183935)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2420_eq top2420_eq ?_ margin2420_left margin2420_right
  intro A large one
  exact refund2420 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2420≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2418≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2422) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H604HalfShifted
