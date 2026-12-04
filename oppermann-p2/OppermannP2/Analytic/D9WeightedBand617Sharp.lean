import OppermannP2.Analytic.D9WeightedLedgerHeight617Sharp
import OppermannP2.Analytic.D9WeightedPairs617Sharp
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H617Sharp

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff256 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers617Sharp
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=168) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2480) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2468≤first) (earlier : first≤a)
    (last : a<2480) :
    (∑ i∈Ico 281 302,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1208 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7106) (first:=first) (h:=a)
      (Y:=1208) (split:=281) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2468_eq : rough 2468 = 8775821695094 := by decide +kernel
private theorem top2468_eq : top 2468 = 201776973692 := by decide +kernel

private theorem margin2468_left :
    186000000 < quarterEnvelopeMargin 8775821695094 1208 2468 8186290959496
      201776973692 1 118509993355 120608023674 0 434 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2468_right :
    186000000 < quarterEnvelopeMargin 8775821695094 1208 2468 8186290959496
      201776973692 1 118509993355 120608023674 0 434 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2472_eq : rough 2472 = 8776232264406 := by decide +kernel
private theorem top2472_eq : top 2472 = 197584917058 := by decide +kernel

private theorem margin2472_left :
    186000000 < quarterEnvelopeMargin 8776232264406 1208 2468 8186290959496
      197584917058 1 121521885040 120608023674 0 434 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2472_right :
    186000000 < quarterEnvelopeMargin 8776232264406 1208 2468 8186290959496
      197584917058 1 121521885040 120608023674 0 434 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2476_eq : rough 2476 = 8776634950977 := by decide +kernel
private theorem top2476_eq : top 2476 = 193575904830 := by decide +kernel

private theorem margin2476_left :
    186000000 < quarterEnvelopeMargin 8776634950977 1208 2468 8186290959496
      193575904830 1 124581089118 120608023674 0 434 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2476_right :
    186000000 < quarterEnvelopeMargin 8776634950977 1208 2468 8186290959496
      193575904830 1 124581089118 120608023674 0 434 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2478_eq : rough 2478 = 8776833383062 := by decide +kernel
private theorem top2478_eq : top 2478 = 191637790738 := by decide +kernel

private theorem margin2478_left :
    186000000 < quarterEnvelopeMargin 8776833383062 1208 2468 8186290959496
      191637790738 1 126128426195 120608023674 0 434 (10:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2478_right :
    186000000 < quarterEnvelopeMargin 8776833383062 1208 2468 8186290959496
      191637790738 1 126128426195 120608023674 0 434 (11:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2468≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2480)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1208*halfTableVolume n 256 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 256),
          halfTent n A m*refund (a+1:ℕ) 1208 m)
    (leftMargin : (186000000:ℝ) < quarterEnvelopeMargin B 1208 2468 8186290959496
      T 1 F 120608023674 0 434 (first-2468:ℕ))
    (rightMargin : (186000000:ℝ) < quarterEnvelopeMargin B 1208 2468 8186290959496
      T 1 F 120608023674 0 434 (past-1-2468:ℕ)) : HoldsAt n := by
  have last : a<2480 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2468≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2468 256 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1208) (anchor:=2468)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8186290959496) (late:=T) (squares:=1)
    (refund:=F) (slow:=120608023674) (fast:=0) (rounding:=434) (reserve:=186000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<186000000).trans margin
  have square_cast : (dyadicSquareDebit a 256 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1208/scale:ℕ):ℤ) -
      ((8186290959496+(∑ i∈Ico 64 281,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 256 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=256) (Y:=1208) («width»:=28913) (offset:=scoreOffset a) (split:=281)
    (F:=F) (B:=B) (H:=8186290959496) (S:=∑ i∈Ico 64 281,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (256/4) ((1208-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2468≤a) (last : a<2480)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2472 : a<2472
  · refine verified_panel (first:=2468) (past:=2472) (B:=8775821695094) (T:=201776973692) (F:=118509993355)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2468_eq top2468_eq ?_ margin2468_left margin2468_right
    intro A large one
    exact refund2468 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2468≤a)).trans lo) (by omega)
  by_cases before2476 : a<2476
  · refine verified_panel (first:=2472) (past:=2476) (B:=8776232264406) (T:=197584917058) (F:=121521885040)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2472_eq top2472_eq ?_ margin2472_left margin2472_right
    intro A large one
    exact refund2472 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2472≤a)).trans lo) (by omega)
  by_cases before2478 : a<2478
  · refine verified_panel (first:=2476) (past:=2478) (B:=8776634950977) (T:=193575904830) (F:=124581089118)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2476_eq top2476_eq ?_ margin2476_left margin2476_right
    intro A large one
    exact refund2476 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2476≤a)).trans lo) (by omega)
  refine verified_panel (first:=2478) (past:=2480) (B:=8776833383062) (T:=191637790738) (F:=126128426195)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2478_eq top2478_eq ?_ margin2478_left margin2478_right
  intro A large one
  exact refund2478 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2478≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2468≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2480) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H617Sharp
