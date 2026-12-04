import OppermannP2.Analytic.D9CoarseBudget829
import OppermannP2.Analytic.D9TerminalPairs829

/-! Both Oppermann half windows throughout the band starting at binary height 829. -/

namespace OppermannP2.D9Terminal.H829

open Finset FineD9
open HalfTable (scale halfTableVolume)
open BrunBudget (value)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open LegendreP2.DyadicPrimeMass (boundary)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.TerminalCutoff336 (table_sound)
open SievePointwise (dyadicSquareDebit halfSupport refund)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 18000



theorem verified_height_of_books {n h B T S F : ℕ} (first : 829≤h) (last : h<836)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 386 407,markedBitWords (expandQuarter physical) (offset h) 336 1628 i) ≤ T)
    (space : ℕ→ℕ) (space_total : (∑ i∈Ico 84 386,space i) ≤ S)
    (space_sound : ∀ A i, 1999≤n → (A=n^2 ∨ A=n*(n+1)) → i∈Ico 84 386 →
      (2:ℕ)^(4*h) ≤ (n^2+2*n)^4 →
      |halfTentRectangle n A (upperModuli 336 (level i)) (primesInBit anchor i) sieveSign (weight 1628)| ≤
        value (space i)*halfTableVolume n 336)
    (credit : ∀ A, 2^48≤n → 1≤A → (2:ℕ)^(4*h)≤((n+1)^2-1)^4 →
      (F:ℝ)*1628*halfTableVolume n 336 ≤ (scale:ℝ)*
        ∑ m∈halfSupport n A (boundary 336),halfTent n A m*refund (4*(h+1):ℕ) 1628 m)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1628/scale:ℕ):ℤ) -
      ((8310965716090+S+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 336 scale+F) :
    HoldsAt n := by
  have large : (2:ℕ)^48≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999≤ n := (by decide : 1999≤ 2^48).trans large
  have raw : 2^(4*h)≤((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have lower : 2^(4*h)≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤ 2^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=336) (Y:=1628) («width»:=28913) (offset:=offset h) (split:=386)
    (F:=F) (B:=B) (H:=8310965716090) (S:=S) (T:=T)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    rough_bound harmonic_exact.le space_total top_bound margin
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (336/4) ((1628-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (space_sound A i hn side inside lower)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤ A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact credit A large left raw

theorem verified_height_of_readouts {n h B T : ℕ} (first : 829≤h) (last : h<833)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1))
    (rough_bound : B ≤ scale-expandQuarter physical false (offset h))
    (top_bound : (∑ i∈Ico 386 407,markedBitWords (expandQuarter physical) (offset h) 336 1628 i) ≤ T)
    (margin : (0:ℤ) < ((B*initialWord (4*(h+1)) 1628/scale:ℕ):ℤ) -
      ((8310965716090+spatialLimit h+T:ℕ):ℤ) - dyadicSquareDebit (4*h) 336 scale+132917665224) :
    HoldsAt n := by
  apply verified_height_of_books first (last.trans (by decide)) lo hi rough_bound top_bound spatial spatial_total
    ?_ ?_ margin
  · intro A i hn side inside lower
    have at_anchor := (Nat.pow_le_pow_right (by decide) (show 3316≤4*h by omega)).trans lower
    exact spatial_sound CompactThetaCount.theta4 hn side at_anchor inside
  · intro A large left raw
    have at_anchor := (Nat.pow_le_pow_right (by decide) (show 3316≤4*h by omega)).trans raw
    exact refund_read large left at_anchor (by omega)

theorem verified_height {n h : ℕ} (first : 829≤h) (last : h<830)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n :=
  verified_height_of_readouts first (last.trans (by decide)) lo hi
    (rough_checked last).ge (top_checked last) (positive_height first last)

theorem verified {n : ℕ} (lo : 2^829≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^830) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms verified

end OppermannP2.D9Terminal.H829
