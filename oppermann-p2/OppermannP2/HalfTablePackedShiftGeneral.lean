import OppermannP2.HalfTablePackedShift

/-! Re-address a packed row by any finite leading interval. In the
theoretical transition, a single finite maximum covers the added prefix.
The stored suffix still uses exactly the original replay. -/

namespace OppermannP2.HalfTable.Packed

open Finset Real LegendreP2
open BlockSieve (V)
open DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (ThetaRoot)
open private seed_tail_sound from OppermannP2.HalfTablePackedShift

set_option Elab.async false
set_option maxRecDepth 8192

def tailView (lead : ℕ) (head t : Table) : Table :=
  fun b s => if s < lead then head b s else t b (s-lead)

private theorem tailView_at (lead : ℕ) (head t : Table) (b : Bool) (s : ℕ) :
    tailView lead head t b (lead+s) = t b s := by
  simp [tailView]

private theorem tailView_bounds {lead n left K : ℕ} {P : Finset ℕ} {t head : Table}
    (head_bound : ∀ d s, 0 < d → d^16 ≤ 2^s → s < lead →
      -((head false s:ℝ)/scale) ≤ HalfBlock.T n left d P / V P - 1 ∧
      HalfBlock.T n left d P / V P - 1 ≤ (head true s:ℝ)/scale)
    (tail : TailBounds lead n left K P t) :
    Bounds 0 n left (lead+K) P (tailView lead head t) := by
  intro d s hd encoded live
  have hs : d^16 ≤ 2^s := by simpa only [pow_zero,mul_one] using encoded
  by_cases before : s < lead
  · simpa only [tailView,ite_eq_left before] using head_bound d s hd hs before
  · have atTail : lead+(s-lead) = s := Nat.add_sub_of_le (Nat.le_of_not_gt before)
    have score : d^16 ≤ 2^(lead+(s-lead)) := by rw [atTail]; exact hs
    simpa only [tailView,ite_eq_right before] using tail d (s-lead) hd score (by omega)

private theorem next_view (lead K v mass : ℕ) (cap : Option ℕ) (head : Table)
    (t : Table) (b : Bool) (s : ℕ) :
    next (lead+K) v mass cap (tailView lead head t) b (lead+s) = next K v mass cap t b s := by
  have part (j : ℕ) :
      partialWord (tailView lead head t) mass cap (lead+s) v b j =
        partialWord t mass cap s v b j := by
    induction j with
    | zero => simpa only [partialWord.eq_1] using tailView_at lead head t b s
    | succ j ih =>
      simp only [partialWord.eq_2,ih,Nat.add_assoc,tailView_at]
  have cand (j : ℕ) :
      candidate (tailView lead head t) mass cap (lead+s) v b j =
        candidate t mass cap s v b j := by simp only [candidate,part]
  have bst (j : ℕ) :
      best (tailView lead head t) mass cap (lead+s) v b j = best t mass cap s v b j := by
    induction j with
    | zero => simp only [best.eq_1,cand]
    | succ j ih => simp only [best.eq_2,ih,cand]
  have order : lastOrder (lead+K) (lead+s) v cap = lastOrder K s v cap := by
    unfold lastOrder
    rw [show lead+K-1-(lead+s) = K-1-s by omega]
  rw [next_eq_best,next_eq_best,order,bst]

private theorem stage_view_sound {lead n left K v mass : ℕ} {P P' : Finset ℕ}
    {cap : Option ℕ} {w r : Rows} (hv : 0 < v)
    (old : TailBounds lead n left K P (read w)) (run : stage K v mass cap w = some r)
    (advance : ∀ t, Bounds 0 n left (lead+K) P t →
      Bounds 0 n left (lead+K) P' (next (lead+K) v mass cap t)) :
    TailBounds lead n left K P' (read r) := by
  let x (d : ℕ) := HalfBlock.T n left d P / V P - 1
  let b (d : ℕ) := ⌈|x d| * (scale:ℝ)⌉₊
  let head : Table := fun _ _ => (Icc 1 (2^lead)).sup b
  have head_bound d s (hd : 0 < d) (hdp : d^16 ≤ 2^s) (hs : s < lead) :
      -((head false s:ℝ)/scale) ≤ x d ∧ x d ≤ (head true s:ℝ)/scale := by
    have dd : d ≤ d^16 := le_self_pow (by omega) (by decide)
    have hb : d ∈ Icc 1 (2^lead) := mem_Icc.mpr ⟨by omega,
      (dd.trans hdp).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hs.le)⟩
    have leSup : b d ≤ head true s := le_sup (f := b) hb
    have realBound : |x d| * (scale:ℝ) ≤ (head true s:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr leSup)
    apply abs_le.mp
    exact (le_div_iff₀ (by norm_num [scale])).mpr realBound
  have padded := tailView_bounds (head := head) head_bound old
  intro d s hd hs live
  have useful := advance _ padded d (lead+s) hd
    (by simpa only [pow_zero,mul_one] using hs) (Nat.add_lt_add_left live _)
  rw [next_view,next_view,←stage_digits hv run false live,←stage_digits hv run true live] at useful
  exact useful

private theorem stepSmall_view {lead n left K top v : ℕ} {w r : Rows}
    (ht : top ≤ CompletePrimes.limit) (hv : 0 < v)
    (old : TailBounds lead n left K (smallPrefix top (v-1)) (read w))
    (step : stepSmall K top v w = some r) :
    TailBounds lead n left K (smallPrefix top v) (read r) := by
  by_cases empty : (smallBlock top v).card = 0
  · obtain rfl : w = r := by simpa [stepSmall,empty] using step
    have same : smallPrefix top (v-1) = smallPrefix top v := by
      simpa only [card_eq_zero.mp empty,union_empty] using smallBlock_join (v := v) ht
    rwa [same] at old
  · by_cases fits : smallMass (smallBlock top v) < scale
    · have he : stage K v (smallMass (smallBlock top v)) (some (smallBlock top v).card) w = some r := by
        simpa [stepSmall,empty,fits] using step
      exact stage_view_sound hv old he (fun t prior => nextSmall_sound ht hv fits prior)
    · simp [stepSmall,empty,fits] at step

private theorem stepWide_view (theta : Theta4) (root : ThetaRoot) {lead n left K a : ℕ}
    {w r : Rows} (ha : 88 ≤ a)
    (old : TailBounds lead n left K (quarterPrefix a) (read w))
    (step : stepWide K a w = some r) :
    TailBounds lead n left K (quarterPrefix (a+1)) (read r) := by
  by_cases fits : wideMass a < scale
  · have he : stage K (4*(a+1)) (wideMass a) none w = some r := by
      simpa [stepWide,fits] using step
    exact stage_view_sound (by omega) old he (fun t prior => nextWide_sound theta root ha fits prior)
  · simp [stepWide,fits] at step

private theorem runSmall_view {lead n left K top start steps : ℕ} {w r : Rows}
    (ht : top ≤ CompletePrimes.limit)
    (old : TailBounds lead n left K (smallPrefix top start) (read w))
    (run : runSmall K top start steps w = some r) :
    TailBounds lead n left K (smallPrefix top (start+steps)) (read r) := by
  induction steps generalizing r with
  | zero =>
    obtain rfl : w = r := by simpa [runSmall] using run
    exact old
  | succ k ih =>
    rw [runSmall,Option.bind_eq_some_iff] at run
    obtain ⟨t,prev,step⟩ := run
    have before := ih prev
    have idx : start+(k+1)-1 = start+k := by omega
    exact stepSmall_view ht (by omega) (by simpa only [idx] using before) step

private theorem runWide_view (theta : Theta4) (root : ThetaRoot)
    {lead n left K start steps : ℕ} {w r : Rows} 
    (hs : 88 ≤ start) (old : TailBounds lead n left K (quarterPrefix start) (read w))
    (run : runWide K start steps w = some r) :
    TailBounds lead n left K (quarterPrefix (start+steps)) (read r) := by
  induction steps generalizing r with
  | zero =>
    obtain rfl : w = r := by simpa [runWide] using run
    exact old
  | succ k ih =>
    rw [runWide,Option.bind_eq_some_iff] at run
    obtain ⟨t,prev,step⟩ := run
    simpa only [Nat.add_assoc] using stepWide_view theta root
      (show 88 ≤ start+k by omega) (ih prev) step

/-- Existing packed output controls the same suffix at a higher physical
height, with no replay of any packed stage. -/
theorem replay_view_sound (theta : Theta4) (root : ThetaRoot)
    {lead n left a master K steps first : ℕ} {r : Rows} 
    (hn : 2^48 ≤ n) (hm : a ≤ master) (height : 2^a ≤ ((n+1)^2-1)^4)
    (hK : first+K ≤ 2*master+49) (hFirst : first = 2*(master-a)+16+lead)
    (run : replay K master steps first = some r) :
    TailBounds lead n left K (quarterPrefix (88+steps)) (read r) := by
  simp only [replay,Option.bind_eq_some_iff] at run
  obtain ⟨mid,⟨w,init,small⟩,wide⟩ := run
  have seeded := seed_tail_sound (left := left) hn hm height hK hFirst init
  rw [←smallPrefix_seed le_rfl (by decide : 12 ≤ CompletePrimes.limit)] at seeded
  have base := runSmall_view le_rfl seeded small
  rw [show 56+296=352 by decide,smallWide_join] at base
  exact runWide_view theta root le_rfl base wide

/-- At the physical addresses of the prefix, use the earlier table.
This retains its proved rough word at address zero. -/
theorem reindexed_view_bounds {lead n left K : ℕ} {P : Finset ℕ} {t : Table} (width : lead ≤ K)
    (baseline : Bounds 0 n left K P t) (tail : TailBounds lead n left K P t) :
    Bounds 0 n left (lead+K) P (tailView lead t t) := by
  apply tailView_bounds _ tail
  intro d s hd hs before
  exact baseline d s hd (by simpa only [pow_zero,mul_one] using hs) (before.trans_le width)

end OppermannP2.HalfTable.Packed
