import OppermannP2.Analytic.D9CoarseScaled972Wide
import OppermannP2.Analytic.D9FineRefund986

/-! The last cell keeps the H972 geometry and the same physical bank. -/

namespace OppermannP2.D9Terminal.H986Edge

open Finset FineD9
open SievePointwise (dyadicSquareDebit)
open BrunBudget D9CoarseProfile
open HalfTable (scale halfTableVolume)
open HalfTable.Packed (expandQuarter)
open HalfTable.Packed.HighReadout
open HalfTable.Packed.TerminalCutoff374 (table_sound)
open HighMarkedRosser (upperModuli weight)
open BrunMarkedAdapter (sieveSign)
open LegendreP2.DyadicPrimeMass (boundary)
open H972Wide (anchor level harmonic harmonic_exact physical snapshot_checked level_fit)
open private window_x from OppermannP2.DyadicBandNoPairs

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 18000

private noncomputable def space (i : ℕ) : ℕ := H972Wide.runSpatialAt 986 i

private theorem space_total : (∑ i∈Finset.Ico 93 459,space i) ≤ 4881151452 :=
  (H972Wide.runSpatialAt_total 986).trans (by decide +kernel)

private theorem space_sound {n A i : ℕ} (hn : 1999 ≤ n) (side : A=n^2 ∨ A=n*(n+1))
    (score : (2:ℕ)^3944 ≤ (n^2+2*n)^4) (hi : i∈Finset.Ico 93 459) :
    |halfTentRectangle n A (upperModuli 374 (level i)) (primesInBit anchor i) sieveSign (weight 1918)| ≤
      value (space i)*halfTableVolume n 374 :=
  H972Wide.runSpatialAt_sound hn side (by decide) score hi

private def roughTape : ℕ := packedLowerTail% physical,5248
private def markedTape : ℕ := packedUpperTail% physical,7085
private def rough : ℕ := roughRead roughTape 5248 986
private def marked : ℕ := topRead markedTape 7085 986 1918 459

private theorem rough_checked : scale-expandQuarter physical false (offset 986)=rough :=
  rough_eq (by rfl) (by decide)

private theorem marked_checked :
    (∑ i∈Finset.Ico 459 480,markedBitWords (expandQuarter physical) (offset 986) 374 1918 i) ≤ marked :=
  top_le (h:=986) (z:=374) (Y:=1918) (split:=459) (start:=7085) (by rfl) (by decide) (by decide)

theorem margin_exact :
    (((rough*initialWord 3948 1918/scale:ℕ):ℤ) -
      ((8463171470535+4881151452+marked:ℕ):ℤ)-((1:ℕ):ℤ)+((278962214070:ℕ):ℤ))=1553731120 := by
  decide +kernel

theorem verified {n : ℕ} (lo : 2^986 ≤ (n+1)^2-1) (hi : (n+1)^2-1<2^987) : HoldsAt n := by
  have large : (2:ℕ)^48 ≤ n := by
    apply ((Nat.le_sqrt'.mpr ?_).trans ((binary_height_start_iff n 986).mp lo))
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  have hn : 1999 ≤ n := (by decide : 1999 ≤ 2^48).trans large
  have raw : (2:ℕ)^3944 ≤ ((n+1)^2-1)^4 := (quarter_score_le_iff _ 986).mpr lo
  have lower : 2^3944 ≤ (n^2+2*n)^4 := by rwa [←window_x]
  have upper : (n^2+2*n)^4 ≤ 2^3948 := by
    rw [←window_x,show (3948:ℕ)=987*4 by decide,pow_mul]
    exact Nat.pow_le_pow_left hi.le 4
  have theta := CompactThetaCount.theta4
  refine D9Terminal.holdsAt_of_readouts (t:=expandQuarter physical) (a:=3944)
    (J:=3948) (z:=374) (Y:=1918) («width»:=28913) (offset:=offset 986) (split:=459)
    (F:=278962214070) (B:=rough) (H:=8463171470535) (S:=4881151452) (T:=marked)
    theta hn (by decide) (by decide) lower upper (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) harmonic space
    (fun A _ => table_sound (a:=3944) large (by decide) raw) ?_ ?_
    rough_checked.ge harmonic_exact.le space_total marked_checked ?_
  · intro A hA i inside
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have inAll : i∈Icc (374/4) ((1918-1)/4) := by
      obtain ⟨l,r⟩ := mem_Ico.mp inside
      exact mem_Icc.mpr ⟨l,by omega⟩
    exact D9Terminal.one_mark theta (by decide) (by decide) (by decide) inAll (level_fit i)
      snapshot_checked (space_sound hn side lower inside)
  · intro A hA
    have side : A=n^2 ∨ A=n*(n+1) := by simpa only [mem_insert,mem_singleton] using hA
    have npos : 0<n := by omega
    have left : 1 ≤ A := by
      rcases side with rfl|rfl
      · exact show 0<n^2 by positivity
      · exact show 0<n*(n+1) by positivity
    exact refund_read large left raw
  · have square : dyadicSquareDebit 3944 374 scale ≤ 1 := by decide +kernel
    have positive : (0:ℤ) <
        ((rough*initialWord 3948 1918/scale:ℕ):ℤ) -
          ((8463171470535+4881151452+marked:ℕ):ℤ)-((1:ℕ):ℤ)+((278962214070:ℕ):ℤ) := by
      rw [margin_exact]
      decide
    omega

theorem verified_972_through987 {n : ℕ} (lo : 2^972 ≤ (n+1)^2-1)
    (hi : (n+1)^2-1<2^987) : HoldsAt n := by
  by_cases earlier : (n+1)^2-1<2^986
  · exact H972Wide.verified_through986 lo earlier
  · exact verified (le_of_not_gt earlier) hi

#print axioms margin_exact
#print axioms verified
#print axioms verified_972_through987

end OppermannP2.D9Terminal.H986Edge
