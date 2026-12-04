import OppermannP2.Analytic.D9WeightedLedgerHeight620Wide
import OppermannP2.Analytic.D9WeightedPairs620Wide
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H620Wide

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff256 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers620Wide
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=168) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2491) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2483≤first) (earlier : first≤a)
    (last : a<2491) :
    (∑ i∈Ico 282 303,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1212 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7104) (first:=first) (h:=a)
      (Y:=1212) (split:=282) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2483_eq : rough 2483 = 8777224513154 := by decide +kernel
private theorem top2483_eq : top 2483 = 194240122059 := by decide +kernel

private theorem margin2483_left :
    2336000000 < quarterEnvelopeMargin 8777224513154 1212 2483 8193184374492
      194240122059 1 128258380672 70926253364 0 436 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2483_right :
    2336000000 < quarterEnvelopeMargin 8777224513154 1212 2483 8193184374492
      194240122059 1 128258380672 70926253364 0 436 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2484_eq : rough 2484 = 8777417245993 := by decide +kernel
private theorem top2484_eq : top 2484 = 192271309327 := by decide +kernel

private theorem margin2484_left :
    2336000000 < quarterEnvelopeMargin 8777417245993 1212 2483 8193184374492
      192271309327 1 129637506152 70926253364 0 436 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2484_right :
    2336000000 < quarterEnvelopeMargin 8777417245993 1212 2483 8193184374492
      192271309327 1 129637506152 70926253364 0 436 (4:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2488_eq : rough 2488 = 8777797133170 := by decide +kernel
private theorem top2488_eq : top 2488 = 188463812188 := by decide +kernel

private theorem margin2488_left :
    2336000000 < quarterEnvelopeMargin 8777797133170 1212 2483 8193184374492
      188463812188 1 132814040446 70926253364 0 436 (5:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2488_right :
    2336000000 < quarterEnvelopeMargin 8777797133170 1212 2483 8193184374492
      188463812188 1 132814040446 70926253364 0 436 (6:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2490_eq : rough 2490 = 8777984321477 := by decide +kernel
private theorem top2490_eq : top 2490 = 186622234539 := by decide +kernel

private theorem margin2490_left :
    2336000000 < quarterEnvelopeMargin 8777984321477 1212 2483 8193184374492
      186622234539 1 134420293240 70926253364 0 436 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2490_right :
    2336000000 < quarterEnvelopeMargin 8777984321477 1212 2483 8193184374492
      186622234539 1 134420293240 70926253364 0 436 (7:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2483≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2491)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1212*halfTableVolume n 256 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 256),
          halfTent n A m*refund (a+1:ℕ) 1212 m)
    (leftMargin : (2336000000:ℝ) < quarterEnvelopeMargin B 1212 2483 8193184374492
      T 1 F 70926253364 0 436 (first-2483:ℕ))
    (rightMargin : (2336000000:ℝ) < quarterEnvelopeMargin B 1212 2483 8193184374492
      T 1 F 70926253364 0 436 (past-1-2483:ℕ)) : HoldsAt n := by
  have last : a<2491 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2483≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2483 256 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1212) (anchor:=2483)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8193184374492) (late:=T) (squares:=1)
    (refund:=F) (slow:=70926253364) (fast:=0) (rounding:=436) (reserve:=2336000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<2336000000).trans margin
  have square_cast : (dyadicSquareDebit a 256 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1212/scale:ℕ):ℤ) -
      ((8193184374492+(∑ i∈Ico 64 282,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 256 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=256) (Y:=1212) («width»:=28913) (offset:=scoreOffset a) (split:=282)
    (F:=F) (B:=B) (H:=8193184374492) (S:=∑ i∈Ico 64 282,weightedSpatialAt a i) (T:=T)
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

private theorem verified_score_cell {n a : ℕ} (first : 2483≤a) (last : a<2491)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2484 : a<2484
  · refine verified_panel (first:=2483) (past:=2484) (B:=8777224513154) (T:=194240122059) (F:=128258380672)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2483_eq top2483_eq ?_ margin2483_left margin2483_right
    intro A large one
    exact refund2483 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2483≤a)).trans lo) (by omega)
  by_cases before2488 : a<2488
  · refine verified_panel (first:=2484) (past:=2488) (B:=8777417245993) (T:=192271309327) (F:=129637506152)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2484_eq top2484_eq ?_ margin2484_left margin2484_right
    intro A large one
    exact refund2484 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2484≤a)).trans lo) (by omega)
  by_cases before2490 : a<2490
  · refine verified_panel (first:=2488) (past:=2490) (B:=8777797133170) (T:=188463812188) (F:=132814040446)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2488_eq top2488_eq ?_ margin2488_left margin2488_right
    intro A large one
    exact refund2488 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2488≤a)).trans lo) (by omega)
  refine verified_panel (first:=2490) (past:=2491) (B:=8777984321477) (T:=186622234539) (F:=134420293240)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2490_eq top2490_eq ?_ margin2490_left margin2490_right
  intro A large one
  exact refund2490 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2490≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2483≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2491) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H620Wide
