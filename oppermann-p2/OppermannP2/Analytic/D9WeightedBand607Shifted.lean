import OppermannP2.Analytic.D9WeightedLedgerHeight607Shifted
import OppermannP2.Analytic.D9WeightedPairs607Shifted
import OppermannP2.HalfTableHighD3Monotone

/-! The same weighted ledger on physical endpoint panels. -/

namespace OppermannP2.D9Terminal.H607Shifted

open Finset BrunBudget D9CoarseProfile FineD9 SievePointwise
open HalfTable (scale halfTableVolume AddressMonotone)
open HalfTable.Packed (expandQuarter runQuarter4_join high_quarter_mono_from88)
open HalfTable.Packed.TerminalCutoff256 (replay_checked table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers607Shifted
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 18000
attribute [local irreducible] weightedSpatialAt

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (words:=physical) (count:=168) replay_checked

private theorem rough_bound {first a : ℕ} (earlier : first≤a) (last : a<2432) :
    rough first ≤ scale-expandQuarter physical false (scoreOffset a) := by
  rw [←rough_checked (earlier.trans_lt last)]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (QuarterReadouts.scoreOffset_antitone earlier) (by unfold scoreOffset; omega)) _

private theorem marked_bound {first a : ℕ} (known : 2428≤first) (earlier : first≤a)
    (last : a<2432) :
    (∑ i∈Ico 276 297,markedBitWords (expandQuarter physical) (scoreOffset a) 256 1186 i) ≤ top first := by
  exact (top_checked last).trans
    (QuarterReadouts.topRead_le_at_left (words:=physical) (tail:=topLane) (start:=7110) (first:=first) (h:=a)
      (Y:=1186) (split:=276) ordered_table (by rfl) earlier (by unfold scoreOffset; omega)
      (by unfold scoreOffset; omega))

private theorem rough2428_eq : rough 2428 = 8771249070517 := by decide +kernel
private theorem top2428_eq : top 2428 = 197552461086 := by decide +kernel

private theorem margin2428_left :
    858000000 < quarterEnvelopeMargin 8771249070517 1186 2428 8138705440143
      197552461086 1 95856477611 107822711857 0 424 (0:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2428_right :
    858000000 < quarterEnvelopeMargin 8771249070517 1186 2428 8138705440143
      197552461086 1 95856477611 107822711857 0 424 (1:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem rough2430_eq : rough 2430 = 8771499192080 := by decide +kernel
private theorem top2430_eq : top 2430 = 195504006580 := by decide +kernel

private theorem margin2430_left :
    858000000 < quarterEnvelopeMargin 8771499192080 1186 2428 8138705440143
      195504006580 1 97188044142 107822711857 0 424 (2:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem margin2430_right :
    858000000 < quarterEnvelopeMargin 8771499192080 1186 2428 8138705440143
      195504006580 1 97188044142 107822711857 0 424 (3:ℕ) := by
  norm_num [quarterEnvelopeMargin,quarterSlowRatio,quarterFastRatio,Real.rpow_natCast]

private theorem verified_panel {n a first past B T F : ℕ}
    (anchorUsed : 2428≤first) (loHeight : first≤a) (endHeight : a<past) (pastValid : past≤2432)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1))
    (rough_eq : rough first = B) (top_eq : top first = T)
    (credit : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*1186*halfTableVolume n 256 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (LegendreP2.DyadicPrimeMass.boundary 256),
          halfTent n A m*refund (a+1:ℕ) 1186 m)
    (leftMargin : (858000000:ℝ) < quarterEnvelopeMargin B 1186 2428 8138705440143
      T 1 F 107822711857 0 424 (first-2428:ℕ))
    (rightMargin : (858000000:ℝ) < quarterEnvelopeMargin B 1186 2428 8138705440143
      T 1 F 107822711857 0 424 (past-1-2428:ℕ)) : HoldsAt n := by
  have last : a<2432 := endHeight.trans_le pastValid
  have raw96 : 2^(4*96)≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 4*96≤a)).trans lo
  have lower96 := (quarter_score_le_iff ((n+1)^2-1) 96).mp raw96
  have large : (2:ℕ)^48≤n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 96).mp lower96))
    rw [←pow_mul]
  have hn : 1999≤n := (by decide : 1999≤2^48).trans large
  have lower : 2^a≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤2^(a+1) := by rw [←window_x]; exact hi.le
  have square := square_debit_le_at_left (show 2428≤a by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 2428 256 scale≤1)
  have rough_word := rough_eq.symm.trans_le (rough_bound loHeight last)
  have top_word := (marked_bound anchorUsed loHeight last).trans_eq top_eq
  have base_normal : B ≤ scale := rough_word.trans (Nat.sub_le _ _)
  have margin := integer_margin_of_quarter_endpoints (B:=B) (Y:=1186) (anchor:=2428)
    (l:=first) (h:=a) (u:=past-1) (harmonic:=8138705440143) (late:=T) (squares:=1)
    (refund:=F) (slow:=107822711857) (fast:=0) (rounding:=424) (reserve:=858000000) anchorUsed
    loHeight (by omega) (by decide) (by omega) base_normal
    (by simpa only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,add_zero] using weightedSpatialAt_total a) leftMargin rightMargin
  have positive := (by decide : (0:ℤ)<858000000).trans margin
  have square_cast : (dyadicSquareDebit a 256 scale:ℤ) ≤ (1:ℕ) := by exact_mod_cast square
  have debit_margin : (0:ℤ) < ((B*initialWord (a+1) 1186/scale:ℕ):ℤ) -
      ((8138705440143+(∑ i∈Ico 64 276,weightedSpatialAt a i)+T:ℕ):ℤ) - dyadicSquareDebit a 256 scale+F :=
    positive.trans_le (add_le_add (sub_le_sub_left square_cast _) le_rfl)
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=a)
    (J:=a+1) (z:=256) (Y:=1186) («width»:=28913) (offset:=scoreOffset a) (split:=276)
    (F:=F) (B:=B) (H:=8138705440143) (S:=∑ i∈Ico 64 276,weightedSpatialAt a i) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold scoreOffset; omega) (by decide) (by decide) harmonic (weightedSpatialAt a)
    (fun A _ => table_sound (a:=a) large (by omega) lo) ?_ ?_
    rough_word harmonic_exact.le le_rfl top_word debit_margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (256/4) ((1186-1)/4) := by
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

private theorem verified_score_cell {n a : ℕ} (first : 2428≤a) (last : a<2432)
    (lo : 2^a≤((n+1)^2-1)^4) (hi : ((n+1)^2-1)^4<2^(a+1)) : HoldsAt n := by
  by_cases before2430 : a<2430
  · refine verified_panel (first:=2428) (past:=2430) (B:=8771249070517) (T:=197552461086) (F:=95856477611)
      (by decide) (by omega) (by omega) (by decide) lo hi
      rough2428_eq top2428_eq ?_ margin2428_left margin2428_right
    intro A large one
    exact refund2428 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2428≤a)).trans lo) (by omega)
  refine verified_panel (first:=2430) (past:=2432) (B:=8771499192080) (T:=195504006580) (F:=97188044142)
    (by decide) (by omega) (by omega) (by decide) lo hi
    rough2430_eq top2430_eq ?_ margin2430_left margin2430_right
  intro A large one
  exact refund2430 large one ((Nat.pow_le_pow_right (by decide) (by omega : 2430≤a)).trans lo) (by omega)

theorem weighted_verified_band {n : ℕ} (lo : 2^2428≤((n+1)^2-1)^4)
    (hi : ((n+1)^2-1)^4<2^2432) : HoldsAt n :=
  QuarterReadouts.of_quarter_height_cells (fun _ => verified_score_cell) lo hi

#print axioms weighted_verified_band

end OppermannP2.D9Terminal.H607Shifted
