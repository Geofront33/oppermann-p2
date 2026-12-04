import OppermannP2.HalfTableFirstD9PairRows
import OppermannP2.HalfTablePackedShiftGeneral

/-! Reindex the certified physical pair rows toward larger quarter scores. -/

namespace OppermannP2.HalfTable.Packed

open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open private stepWide_view from OppermannP2.HalfTablePackedShiftGeneral

set_option Elab.async false
set_option exponentiation.threshold 10000

theorem WideRows.tail_sound {K start lead n A : ℕ} {seed : Rows} {rows : List Rows}
    (chain : WideRows K start seed rows) (theta : Theta4) (root : ThetaRoot)
    (fromWide : 88 ≤ start) (initial : TailBounds lead n A K (quarterPrefix start) (read seed))
    {i : ℕ} (inside : i < rows.length) :
    TailBounds lead n A K (quarterPrefix (start+(i+1))) (read (rows[i]?.getD (0,0))) := by
  induction chain generalizing i with
  | nil => simp at inside
  | @cons a w next tail step rest ih =>
    have before := stepWide_view theta root fromWide initial step
    cases i with
    | zero => exact before
    | succ i =>
      have tailFit : i < tail.length := by simpa using inside
      have h := ih (by omega) before tailFit
      simpa only [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_left_comm 1 i] using h

namespace FirstD9Pairs

noncomputable def lifted (k cutoff : ℕ) : Table := tailView (2*k) (table cutoff) (table cutoff)

theorem lifted_sound (theta : Theta4) (root : ThetaRoot) {n A k cutoff : ℕ} (fit : 2*k ≤ 3945)
    (hn : 2^48 ≤ n) (height : 2^(1956+k) ≤ ((n+1)^2-1)^4)
    (lo : 191 ≤ cutoff) (hi : cutoff ≤ 252) :
    Bounds 0 n A (2*k+3945) (quarterPrefix cutoff) (lifted k cutoff) := by
  have before : 2^1956 ≤ ((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)).trans height
  have old := table_sound (left:=A) theta root hn before lo hi
  have seed : TailBounds (2*k) n A 3945 (quarterPrefix 190) (read FirstD9.output) :=
    replay_view_sound theta root (a:=1956+k) (master:=7344) (K:=3945) (steps:=102) (first:=10792)
      hn (by omega) height (by decide) (by omega) FirstD9.replay_checked
  have new := verified.tail_sound theta root (by decide : 88 ≤ 190) seed (i:=cutoff-191)
    (by rw [rows_length]; omega)
  have dq : 190+(cutoff-191+1) = cutoff := by omega
  rw [dq] at new
  exact reindexed_view_bounds fit old new

end FirstD9Pairs
end OppermannP2.HalfTable.Packed
