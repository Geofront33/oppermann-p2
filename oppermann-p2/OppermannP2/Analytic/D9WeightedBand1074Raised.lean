import OppermannP2.Analytic.D9CoarseBudget1074
import OppermannP2.Analytic.D9HeightEnvelope
import OppermannP2.Analytic.D9TerminalPairs1074Raised
import OppermannP2.HalfTableHighD3Monotone

/-! The band at height 1074 using two shared cofactor cutoffs. -/

namespace OppermannP2.D9Terminal.H1074.Raised

open Finset FineD9 SievePointwise
open HalfTable (AddressMonotone halfTableVolume scale)
open HalfTable.Packed (expandQuarter high_quarter_mono_from88 runQuarter4_join)
open HalfTable.Packed.TerminalCutoff434 (replay_checked table_sound)
open LegendreP2.DyadicPrimeMass (boundary)
open private topLane from OppermannP2.Analytic.D9TerminalNumbers1074
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 18000

private theorem ordered_table : AddressMonotone 28913 (expandQuarter physical) :=
  high_quarter_mono_from88 (count:=346) (runQuarter4_join 7229 88 320 26 _ _ _
    HalfTable.Packed.MiddleQuarter408.seed_checked replay_checked)

private theorem rough_at_left {h : ℕ} (first : 1074≤h) (last : h<1083) : rough 1074 ≤ rough h := by
  rw [←rough_checked (h:=1074) (by decide),←rough_checked last]
  exact Nat.sub_le_sub_left
    (ordered_table false _ _ (offset_antitone first) (by decide)) _

private theorem top_at_left {h : ℕ} (first : 1074≤h) (last : h<1083) : top h ≤ top 1074 := by
  simpa only [top] using topRead_le_at_left (words:=physical) (tail:=topLane)
    (start:=7089) (Y:=2116) (split:=508) ordered_table (by rfl) first (by decide)
    (by unfold offset; omega)

private theorem early_margin {h : ℕ} (first : 1074≤h) (last : h<1081) :
    (0:ℤ) < ((rough 1074*initialWord (4*(h+1)) 2116/scale:ℕ):ℤ) -
      ((8305102903029+spatialLimit h+top 1074:ℕ):ℤ) - dyadicSquareDebit (4*h) 434 scale+103621389437 := by
  have endpoint : (0:ℤ) < ((rough 1074*initialWord (4*1081) 2116/scale:ℕ):ℤ) -
      ((8305102903029+spatialLimit 1074+top 1074:ℕ):ℤ) - 1+103621389437 := by decide +kernel
  have words : initialWord (4*1081) 2116 ≤ initialWord (4*(h+1)) 2116 := by
    unfold initialWord
    exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (by omega) _))
  have gross : ((rough 1074*initialWord (4*1081) 2116/scale:ℕ):ℤ) ≤
      ((rough 1074*initialWord (4*(h+1)) 2116/scale:ℕ):ℤ) := by
    exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left (rough 1074) words)
  have square := square_debit_le_at_left (show 4296≤4*h by omega) (by decide)
    (by decide +kernel : dyadicSquareDebit 4296 434 scale≤1)
  have square_int : (dyadicSquareDebit (4*h) 434 scale:ℤ)≤1 := by exact_mod_cast square
  rw [show spatialLimit h = spatialLimit 1074 by rfl]
  linarith only [endpoint,gross,square_int]

private theorem late_margin {h : ℕ} (first : 1081≤h) (last : h<1083) :
    (0:ℤ) < ((rough h*initialWord (4*(h+1)) 2116/scale:ℕ):ℤ) -
      ((8305102903029+spatialLimit h+top h:ℕ):ℤ) - dyadicSquareDebit (4*h) 434 scale+119282186150 := by
  interval_cases h <;> decide +kernel

private theorem verify_cell {n h F B T : ℕ} (first : 1074≤h) (last : h<1083)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (pairs : ∀ A, 2^48≤n → 1≤A →
      (F:ℝ)*2116*halfTableVolume n 434 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 434),halfTent n A m*refund (4*(h+1):ℕ) 2116 m)
    (rough_bound : B≤rough h) (top_bound : top h≤T)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 2116/scale:ℕ):ℤ) -
      ((8305102903029+spatialLimit h+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 434 scale+F) : HoldsAt n := by
  have large : (2:ℕ)^48≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999≤ n := (by decide : 1999≤ 2^48).trans large
  have raw : 2^(4*h)≤((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have lower : 2^(4*h)≤(n^2+2*n)^4 := by rwa [←window_x]
  have markLower : 2^4296≤(n^2+2*n)^4 :=
    (Nat.pow_le_pow_right (by decide) (show 4296≤4*h by omega)).trans lower
  have upper : (n^2+2*n)^4≤2^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=434) (Y:=2116) («width»:=28913) (offset:=offset h) (split:=508)
    (F:=F) (B:=B) (H:=8305102903029) (S:=spatialLimit h) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic spatial
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    (rough_bound.trans (rough_checked last).ge) harmonic_exact.le spatial_total
    ((top_checked last).trans top_bound) margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (434/4) ((2116-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (spatial_sound theta hn side markLower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤ A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact pairs A large left

private theorem verify_height {n h : ℕ} (first : 1074≤h) (last : h<1083)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  have raw := (quarter_score_le_iff _ h).mpr lo
  by_cases early : h<1081
  · refine verify_cell first last lo hi (F:=103621389437) ?_ (rough_at_left first last)
      (top_at_left first last) (early_margin first early)
    intro A large left
    exact refund_early large left
      ((Nat.pow_le_pow_right (by decide) (show 4296≤4*h by omega)).trans raw) (by omega)
  · have late : 1081≤h := by omega
    refine verify_cell first last lo hi (F:=119282186150) ?_ le_rfl le_rfl (late_margin late last)
    intro A large left
    exact refund_late large left
      ((Nat.pow_le_pow_right (by decide) (show 4324≤4*h by omega)).trans raw) (by omega)

theorem verified {n : ℕ} (lo : 2^1074≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1083) : HoldsAt n :=
  of_binary_height_cells (fun _ => verify_height) lo hi

#print axioms verified

end OppermannP2.D9Terminal.H1074.Raised
