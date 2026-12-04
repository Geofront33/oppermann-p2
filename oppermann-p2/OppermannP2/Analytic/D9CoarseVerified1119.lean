import OppermannP2.Analytic.D9CoarseConditional1119
import OppermannP2.Analytic.D9RunTable1119

/-! Both Oppermann half windows throughout the band starting at binary height 1119. -/

namespace OppermannP2.D9Terminal.H1119

open Finset
open HalfTable (scale)
open FineD9 (initialWord)
open SievePointwise (dyadicSquareDebit)

theorem grouped_margin {h : ℕ} (first : 1119 ≤ h) (last : h<1129) :
    (13539208576:ℤ) ≤ ((rough h*initialWord (4*(h+1)) 2206/scale:ℕ):ℤ) -
      ((8315470663278+88726853377+top h:ℕ):ℤ) -
      dyadicSquareDebit (4*h) 452 scale+130534479801 := by
  have reserve := uniform_margin_at_ends first last
  simp only [spatialLimit, Nat.cast_add, Nat.cast_ofNat] at reserve ⊢
  omega

private theorem space : (∑ i∈Ico 113 531,runSpatial i) ≤ 102266061952 := by
  rw [runSpatial_total]
  decide

theorem verified_height {n h : ℕ} (first : 1119≤h) (last : h<1129)
    (lo : 2^h≤(n+1)^2-1) (hi : (n+1)^2-1<2^(h+1)) : HoldsAt n :=
  verified_height_of_spatial_price runSpatial runSpatial_sound space first last lo hi

theorem verified {n : ℕ} (lo : 2^1119≤(n+1)^2-1)
    (hi : (n+1)^2-1<2^1129) : HoldsAt n :=
  of_binary_height_cells (fun _ => verified_height) lo hi

#print axioms verified
#print axioms grouped_margin

end OppermannP2.D9Terminal.H1119
