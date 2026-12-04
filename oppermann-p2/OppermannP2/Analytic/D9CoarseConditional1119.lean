import OppermannP2.Analytic.D9CoarseBudgetCore1119
import OppermannP2.Analytic.D9CoarseEnvelope1119
import OppermannP2.Analytic.D9TerminalPairs1119

/-! Reduce both half windows throughout the band to a single spatial budget. -/

namespace OppermannP2.D9Terminal.H1119

open Finset FineD9 BrunBudget
open BrunMarkedAdapter (sieveSign)
open HalfTable (halfTableVolume)
open HighMarkedRosser (upperModuli weight)
open LegendreP2.DyadicPrimeMass (Theta4)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.TerminalCutoff452 (table_sound)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 18000



theorem verified_height_of_spatial_price (price : ℕ → ℕ)
    (spatialBound : ∀ {n A i : ℕ}, Theta4 → 1999≤n → (A=n^2 ∨ A=n*(n+1)) →
      (2:ℕ)^4476≤(n^2+2*n)^4 → i∈Ico 113 531 →
      |halfTentRectangle n A (upperModuli 452 (level i)) (primesInBit anchor i) sieveSign (weight 2206)| ≤
        value (price i)*halfTableVolume n 452)
    (budget : (∑ i∈Ico 113 531,price i) ≤ 102266061952) {n h : ℕ} (first : 1119≤h) (last : h<1129)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n := by
  have large : (2:ℕ)^48≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n h).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 1999≤ n := (by decide : 1999≤ 2^48).trans large
  have raw : 2^(4*h)≤((n+1)^2-1)^4 := (quarter_score_le_iff _ h).mpr lo
  have anchored : 2^4476≤((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (show 4476≤4*h by omega)).trans raw
  have lower : 2^(4*h)≤(n^2+2*n)^4 := by rwa [←window_x]
  have markLower : 2^4476≤(n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4≤ 2^(4*(h+1)) := by
    rw [←window_x,Nat.mul_comm 4 (h+1),pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=4*h)
    (J:=4*(h+1)) (z:=452) (Y:=2206) («width»:=28913) (offset:=offset h) (split:=531)
    (F:=130534479801) (B:=rough h) (H:=8315470663278) (S:=102266061952) (T:=top h)
    theta hn (by decide) (by decide) lower upper (by omega) (by omega) (by omega)
    (by unfold offset; omega) (by decide) (by decide) harmonic price
    (fun A _ => table_sound (a:=4*h) large (by omega) raw) ?_ ?_
    (rough_checked last).ge harmonic_exact.le budget (top_checked last) ?_
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (452/4) ((2206-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (spatialBound theta hn side markLower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1≤ A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact refund_read large left anchored (by omega)
  · have reserve := uniform_margin_at_ends first last
    simp only [spatialLimit, Nat.cast_add, Nat.cast_ofNat] at reserve ⊢
    linarith only [reserve]

theorem verified_height_of_spatial_budget
    (budget : (∑ i∈Ico 113 531,spatial i) ≤ 87583473600) {n h : ℕ} (first : 1119≤h) (last : h<1129)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n :=
  verified_height_of_spatial_price spatial spatial_sound (budget.trans (by decide)) first last lo hi

theorem verified_of_spatial_budget
    (budget : (∑ i∈Ico 113 531,spatial i) ≤ 87583473600) {n : ℕ} (lo : 2^1119≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1129) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height_of_spatial_budget budget) lo hi

#print axioms verified_of_spatial_budget
#print axioms verified_height_of_spatial_price

end OppermannP2.D9Terminal.H1119
