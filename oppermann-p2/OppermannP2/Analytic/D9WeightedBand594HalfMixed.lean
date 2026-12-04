import OppermannP2.Analytic.D9WeightedLedgerHeight594HalfMixed
import OppermannP2.Analytic.D9WeightedPairs594HalfMixed
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H594HalfMixed

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff256 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers594HalfMixed
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=168) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2385) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2378≤first) (earlier : first≤a)
    (last : a<2385) :
    (∑ i∈Ico 270 291,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1162 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7109) (first:=first) (h:=a)
      (Y:=1162) (split:=270) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2378_eq : rough 2378 = 8764152681245 := by decide +kernel
private theorem top2378_eq : top 2378 = 208174566562 := by decide +kernel

private theorem margin2378_left :
    1397000000 < quarterEnvelopeMargin 8764152681245 1162 2378 8124590477225
      208174566562 1 85919403704 93224089908 0 412 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2378_right :
    1397000000 < quarterEnvelopeMargin 8764152681245 1162 2378 8124590477225
      208174566562 1 85919403704 93224089908 0 412 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2382_eq : rough 2382 = 8764784564513 := by decide +kernel
private theorem top2382_eq : top 2382 = 203854577623 := by decide +kernel

private theorem margin2382_left :
    1397000000 < quarterEnvelopeMargin 8764784564513 1162 2378 8124590477225
      203854577623 1 85919403704 93224089908 0 412 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2382_right :
    1397000000 < quarterEnvelopeMargin 8764784564513 1162 2378 8124590477225
      203854577623 1 85919403704 93224089908 0 412 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2384_eq : rough 2384 = 8765096038619 := by decide +kernel
private theorem top2384_eq : top 2384 = 201766496070 := by decide +kernel

private theorem margin2384_left :
    1397000000 < quarterEnvelopeMargin 8765096038619 1162 2378 8124590477225
      201766496070 1 85919403704 93224089908 0 412 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2384_right :
    1397000000 < quarterEnvelopeMargin 8765096038619 1162 2378 8124590477225
      201766496070 1 85919403704 93224089908 0 412 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2378≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2385)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A → (A=n^2 ∨ A=n*(n+1)) →
      (F:ℝ)*1162*halfTableVolume n 256 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 256),
          halfTent n A m*refund (a+1:ℕ) 1162 m)
    (leftMargin : (1397000000:ℝ) < quarterEnvelopeMargin B 1162 2378 8124590477225
      T 1 F 93224089908 0 412 (first-2378:ℕ))
    (rightMargin : (1397000000:ℝ) < quarterEnvelopeMargin B 1162 2378 8124590477225
      T 1 F 93224089908 0 412 (past-1-2378:ℕ)) : HoldsAt n := by
  have last : a<2385 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2378≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2378 256 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1162) (anchor:=2378)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8124590477225) (late:=T) (squares:=1)
    (refund:=F) (slow:=93224089908) (fast:=0) (rounding:=412) (reserve:=1397000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<1397000000).trans margin
  have square_cast : (dyadicSquareDebit a 256 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1162/scale:ℕ):ℤ) -
      ((8124590477225+(∑ i∈Ico 64 270,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 256 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=256) (Y:=1162) («width»:=28913) (offset:=scoreOffset a) (split:=270)
    (F:=F) (B:=B) (H:=8124590477225) (S:=∑ i∈Ico 64 270,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (256/4) ((1162-1)/4) := by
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
    exact credit A large left side

private theorem verified_score_cell {n a : ℕ} (first : 2378≤a) (last : a<2385)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2382 : a<2382
  · refine verified_panel (first:=2378) (past:=2382) (B:=8764152681245) (T:=208174566562) (F:=85919403704)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2378_eq top2378_eq ?_ margin2378_left margin2378_right
    intro A large one side
    exact refund2378 large one side ((Nat.pow_le_pow_right (by decide) (by omega : 2378≤a)).trans lo) (by omega)
  by_cases before2384 : a<2384
  · refine verified_panel (first:=2382) (past:=2384) (B:=8764784564513) (T:=203854577623) (F:=85919403704)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2382_eq top2382_eq ?_ margin2382_left margin2382_right
    intro A large one side
    exact refund2378 large one side ((Nat.pow_le_pow_right (by decide) (by omega : 2378≤a)).trans lo) (by omega)
  refine verified_panel (first:=2384) (past:=2385) (B:=8765096038619) (T:=201766496070) (F:=85919403704)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2384_eq top2384_eq ?_ margin2384_left margin2384_right
  intro A large one side
  exact refund2378 large one side ((Nat.pow_le_pow_right (by decide) (by omega : 2378≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2378≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2385) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H594HalfMixed
