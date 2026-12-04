import OppermannP2.Analytic.D9WeightedLedgerHeight638Sharp
import OppermannP2.Analytic.D9WeightedPairs638Sharp
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H638Sharp

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff264 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers638Sharp
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=176) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2565) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2555≤first) (earlier : first≤a)
    (last : a<2565) :
    (∑ i∈Ico 291 312,markedBitWords (expandQuarter physical) (scoreOffset a) 264 1248 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7103) (first:=first) (h:=a)
      (Y:=1248) (split:=291) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2555_eq : rough 2555 = 8776555655193 := by decide +kernel
private theorem top2555_eq : top 2555 = 188691085137 := by decide +kernel

private theorem margin2555_left :
    740000000 < quarterEnvelopeMargin 8776555655193 1248 2555 8183621526573
      188691085137 1 123854579754 104864998819 0 450 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2555_right :
    740000000 < quarterEnvelopeMargin 8776555655193 1248 2555 8183621526573
      188691085137 1 123854579754 104864998819 0 450 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2557_eq : rough 2557 = 8776748865911 := by decide +kernel
private theorem top2557_eq : top 2557 = 186778247816 := by decide +kernel

private theorem margin2557_left :
    740000000 < quarterEnvelopeMargin 8776748865911 1248 2555 8183621526573
      186778247816 1 125348584716 104864998819 0 450 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2557_right :
    740000000 < quarterEnvelopeMargin 8776748865911 1248 2555 8183621526573
      186778247816 1 125348584716 104864998819 0 450 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2560_eq : rough 2560 = 8777129872371 := by decide +kernel
private theorem top2560_eq : top 2560 = 183079021920 := by decide +kernel

private theorem margin2560_left :
    740000000 < quarterEnvelopeMargin 8777129872371 1248 2555 8183621526573
      183079021920 1 128185004293 104864998819 0 450 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2560_right :
    740000000 < quarterEnvelopeMargin 8777129872371 1248 2555 8183621526573
      183079021920 1 128185004293 104864998819 0 450 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2562_eq : rough 2562 = 8777317700094 := by decide +kernel
private theorem top2562_eq : top 2562 = 181289821405 := by decide +kernel

private theorem margin2562_left :
    740000000 < quarterEnvelopeMargin 8777317700094 1248 2555 8183621526573
      181289821405 1 129710805404 104864998819 0 450 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2562_right :
    740000000 < quarterEnvelopeMargin 8777317700094 1248 2555 8183621526573
      181289821405 1 129710805404 104864998819 0 450 (8:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2564_eq : rough 2564 = 8777503765089 := by decide +kernel
private theorem top2564_eq : top 2564 = 179539165108 := by decide +kernel

private theorem margin2564_left :
    740000000 < quarterEnvelopeMargin 8777503765089 1248 2555 8183621526573
      179539165108 1 131247831881 104864998819 0 450 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2564_right :
    740000000 < quarterEnvelopeMargin 8777503765089 1248 2555 8183621526573
      179539165108 1 131247831881 104864998819 0 450 (9:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2555≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2565)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1248*halfTableVolume n 264 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 264),
          halfTent n A m*refund (a+1:ℕ) 1248 m)
    (leftMargin : (740000000:ℝ) < quarterEnvelopeMargin B 1248 2555 8183621526573
      T 1 F 104864998819 0 450 (first-2555:ℕ))
    (rightMargin : (740000000:ℝ) < quarterEnvelopeMargin B 1248 2555 8183621526573
      T 1 F 104864998819 0 450 (past-1-2555:ℕ)) : HoldsAt n := by
  have last : a<2565 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2555≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2555 264 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1248) (anchor:=2555)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8183621526573) (late:=T) (squares:=1)
    (refund:=F) (slow:=104864998819) (fast:=0) (rounding:=450) (reserve:=740000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<740000000).trans margin
  have square_cast : (dyadicSquareDebit a 264 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1248/scale:ℕ):ℤ) -
      ((8183621526573+(∑ i∈Ico 66 291,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 264 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=264) (Y:=1248) («width»:=28913) (offset:=scoreOffset a) (split:=291)
    (F:=F) (B:=B) (H:=8183621526573) (S:=∑ i∈Ico 66 291,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (264/4) ((1248-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2555≤a) (last : a<2565)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2557 : a<2557
  · refine verified_panel (first:=2555) (past:=2557) (B:=8776555655193) (T:=188691085137) (F:=123854579754)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2555_eq top2555_eq ?_ margin2555_left margin2555_right
    intro A large one
    exact refund2555 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2555≤a)).trans lo) (by omega)
  by_cases before2560 : a<2560
  · refine verified_panel (first:=2557) (past:=2560) (B:=8776748865911) (T:=186778247816) (F:=125348584716)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2557_eq top2557_eq ?_ margin2557_left margin2557_right
    intro A large one
    exact refund2557 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2557≤a)).trans lo) (by omega)
  by_cases before2562 : a<2562
  · refine verified_panel (first:=2560) (past:=2562) (B:=8777129872371) (T:=183079021920) (F:=128185004293)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2560_eq top2560_eq ?_ margin2560_left margin2560_right
    intro A large one
    exact refund2560 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2560≤a)).trans lo) (by omega)
  by_cases before2564 : a<2564
  · refine verified_panel (first:=2562) (past:=2564) (B:=8777317700094) (T:=181289821405) (F:=129710805404)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2562_eq top2562_eq ?_ margin2562_left margin2562_right
    intro A large one
    exact refund2562 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2562≤a)).trans lo) (by omega)
  refine verified_panel (first:=2564) (past:=2565) (B:=8777503765089) (T:=179539165108) (F:=131247831881)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2564_eq top2564_eq ?_ margin2564_left margin2564_right
  intro A large one
  exact refund2564 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2564≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2555≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2565) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H638Sharp
