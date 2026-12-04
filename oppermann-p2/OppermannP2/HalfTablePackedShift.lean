import OppermannP2.HalfTableFirstD9
import OppermannP2.FineD9

/-! A packed cofactors replay can start beyond the address of modulus
one. Its signed bounds are then those of the suffix of a wider table. -/

namespace OppermannP2.HalfTable.Packed

open Finset Real LegendreP2
open BlockSieve (V)
open DyadicPrimeMass (Theta4 boundary)
open ExplicitPrimeEstimates (ThetaRoot)

def TailBounds (lead n left K : ℕ) (P : Finset ℕ) (t : Table) : Prop :=
  ∀ d s, 0 < d → d^16 ≤ 2^(lead+s) → s < K →
    -((t false s:ℝ)/scale) ≤ HalfBlock.T n left d P / V P - 1 ∧
    HalfBlock.T n left d P / V P - 1 ≤ (t true s:ℝ)/scale

def tailTable (lead : ℕ) (head : Bool → ℕ) (t : Table) : Table :=
  fun b s => if s < lead then head b else t b (s-lead)

private theorem tailTable_at (lead : ℕ) (head : Bool → ℕ) (t : Table) (b : Bool) (s : ℕ) :
    tailTable lead head t b (lead+s) = t b s := by
  simp [tailTable]

private theorem small_address {d s lead : ℕ} (hd : 0 < d) (hs : d^16 ≤ 2^s)
    (before : s < lead) (cap : lead ≤ 16) : d = 1 := by
  by_contra ne
  have lower : (2:ℕ)^16 ≤ d^16 := Nat.pow_le_pow_left (by omega) 16
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide) (by omega : s < 16))) (lower.trans hs)

private theorem tailTable_bounds {lead n left K : ℕ} {P : Finset ℕ} {t : Table} {head : Bool → ℕ}
    (cap : lead ≤ 16)
    (atOne : -((head false:ℝ)/scale) ≤ HalfBlock.T n left 1 P / V P - 1 ∧
      HalfBlock.T n left 1 P / V P - 1 ≤ (head true:ℝ)/scale)
    (tail : TailBounds lead n left K P t) :
    Bounds 0 n left (lead+K) P (tailTable lead head t) := by
  intro d s hd encoded live
  have hs : d^16 ≤ 2^s := by simpa only [pow_zero,mul_one] using encoded
  by_cases before : s < lead
  · obtain rfl := small_address hd hs before cap
    simpa only [tailTable,ite_eq_left before] using atOne
  · have atTail : lead+(s-lead) = s := Nat.add_sub_of_le (Nat.le_of_not_gt before)
    have score : d^16 ≤ 2^(lead+(s-lead)) := by rw [atTail]; exact hs
    have physical := tail d (s-lead) hd score (by omega)
    simpa only [tailTable,ite_eq_right before] using physical

private theorem next_tail (lead K v mass : ℕ) (cap : Option ℕ) (head : Bool → ℕ)
    (t : Table) (b : Bool) (s : ℕ) :
    next (lead+K) v mass cap (tailTable lead head t) b (lead+s) = next K v mass cap t b s := by
  have part (j : ℕ) :
      partialWord (tailTable lead head t) mass cap (lead+s) v b j =
        partialWord t mass cap s v b j := by
    induction j with
    | zero => simpa only [partialWord.eq_1] using tailTable_at lead head t b s
    | succ j ih =>
      simp only [partialWord.eq_2,ih,Nat.add_assoc,tailTable_at]
  have cand (j : ℕ) :
      candidate (tailTable lead head t) mass cap (lead+s) v b j =
        candidate t mass cap s v b j := by simp only [candidate,part]
  have bst (j : ℕ) :
      best (tailTable lead head t) mass cap (lead+s) v b j = best t mass cap s v b j := by
    induction j with
    | zero => simp only [best.eq_1,cand]
    | succ j ih => simp only [best.eq_2,ih,cand]
  have order : lastOrder (lead+K) (lead+s) v cap = lastOrder K s v cap := by
    unfold lastOrder
    rw [show lead+K-1-(lead+s) = K-1-s by omega]
  rw [next_eq_best,next_eq_best,order,bst]

private theorem stage_tail_sound {lead n left K v mass : ℕ} {P P' : Finset ℕ}
    {cap : Option ℕ} {w r : Rows} (leadCap : lead ≤ 16) (hv : 0 < v)
    (old : TailBounds lead n left K P (read w)) (run : stage K v mass cap w = some r)
    (advance : ∀ t, Bounds 0 n left (lead+K) P t →
      Bounds 0 n left (lead+K) P' (next (lead+K) v mass cap t)) :
    TailBounds lead n left K P' (read r) := by
  let x := HalfBlock.T n left 1 P / V P - 1
  let head := fun _ : Bool => ⌈|x| * (scale:ℝ)⌉₊
  have atOne : -((head false:ℝ)/scale) ≤ x ∧ x ≤ (head true:ℝ)/scale := by
    apply abs_le.mp
    exact (le_div_iff₀ (by norm_num [scale])).mpr (Nat.le_ceil _)
  have padded := tailTable_bounds (head := head) leadCap atOne old
  intro d s hd hs live
  have useful := advance _ padded d (lead+s) hd
    (by simpa only [pow_zero,mul_one] using hs) (Nat.add_lt_add_left live _)
  rw [next_tail,next_tail,←stage_digits hv run false live,←stage_digits hv run true live] at useful
  exact useful

private theorem seed_tail_sound {lead K master first a n left : ℕ} {w : Rows}
    (hn : 2^48 ≤ n) (hm : a ≤ master) (height : 2^a ≤ ((n+1)^2-1)^4)
    (hK : first+K ≤ 2*master+49) (hFirst : first = 2*(master-a)+16+lead)
    (run : seed K master first = some w) :
    TailBounds lead n left K (Nat.primesBelow 12) (read w) := by
  simp only [seed,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨lo,hlo,hi,hhi,rfl⟩ := run
  intro d s hd hs live
  have dn := pack_digit hlo live
  have up := pack_digit hhi live
  have encoded : d^16 * 2^(2*(master-a)+16) ≤ 2^(first+s) := by
    rw [hFirst,Nat.add_assoc,pow_add (2:ℕ) (2*(master-a)+16) (lead+s),mul_comm (d^16)]
    exact Nat.mul_le_mul_left _ hs
  have bound := HalfWheelShortcut.seed_actual (left := left) hn hd hm height (by omega) encoded
  rw [show (scale:ℝ) = (Grid.Q:ℝ) by norm_num [scale,Grid.Q]]
  simpa only [read,lane,Bool.false_eq_true,Bool.true_eq,ite_false,ite_true,zero_add,dn,up] using bound

private theorem stepSmall_tail {lead n left K top v : ℕ} {w r : Rows}
    (cap : lead ≤ 16) (ht : top ≤ CompletePrimes.limit) (hv : 0 < v)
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
      exact stage_tail_sound cap hv old he (fun t prior => nextSmall_sound ht hv fits prior)
    · simp [stepSmall,empty,fits] at step

private theorem stepWide_tail (theta : Theta4) (root : ThetaRoot) {lead n left K a : ℕ}
    {w r : Rows} (cap : lead ≤ 16) (ha : 88 ≤ a)
    (old : TailBounds lead n left K (quarterPrefix a) (read w))
    (step : stepWide K a w = some r) :
    TailBounds lead n left K (quarterPrefix (a+1)) (read r) := by
  by_cases fits : wideMass a < scale
  · have he : stage K (4*(a+1)) (wideMass a) none w = some r := by
      simpa [stepWide,fits] using step
    exact stage_tail_sound cap (by omega) old he (fun t prior => nextWide_sound theta root ha fits prior)
  · simp [stepWide,fits] at step

private theorem runSmall_tail {lead n left K top start steps : ℕ} {w r : Rows}
    (cap : lead ≤ 16) (ht : top ≤ CompletePrimes.limit)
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
    exact stepSmall_tail cap ht (by omega) (by simpa only [idx] using before) step

private theorem runWide_tail (theta : Theta4) (root : ThetaRoot)
    {lead n left K start steps : ℕ} {w r : Rows} (cap : lead ≤ 16)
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
    simpa only [Nat.add_assoc] using stepWide_tail theta root cap
      (show 88 ≤ start+k by omega) (ih prev) step

/-- Existing packed output controls the same suffix at a higher physical
height, with no replay of any packed stage. -/
theorem replay_tail_sound (theta : Theta4) (root : ThetaRoot)
    {lead n left a master K steps first : ℕ} {r : Rows} (cap : lead ≤ 16)
    (hn : 2^48 ≤ n) (hm : a ≤ master) (height : 2^a ≤ ((n+1)^2-1)^4)
    (hK : first+K ≤ 2*master+49) (hFirst : first = 2*(master-a)+16+lead)
    (run : replay K master steps first = some r) :
    TailBounds lead n left K (quarterPrefix (88+steps)) (read r) := by
  simp only [replay,Option.bind_eq_some_iff] at run
  obtain ⟨mid,⟨w,init,small⟩,wide⟩ := run
  have seeded := seed_tail_sound (left := left) hn hm height hK hFirst init
  rw [←smallPrefix_seed le_rfl (by decide : 12 ≤ CompletePrimes.limit)] at seeded
  have base := runSmall_tail cap le_rfl seeded small
  rw [show 56+296=352 by decide,smallWide_join] at base
  exact runWide_tail theta root cap le_rfl base wide

/-- Fill the two otherwise unavailable addresses with the previous
admissible bound at modulus one. -/
theorem reindexed_bounds {lead n left K : ℕ} {P : Finset ℕ} {t : Table} (cap : lead ≤ 16)
    (width : 0 < K) (baseline : Bounds 0 n left K P t) (tail : TailBounds lead n left K P t) :
    Bounds 0 n left (lead+K) P (tailTable lead (fun b => t b 0) t) :=
  tailTable_bounds cap (baseline 1 0 (by decide) (by decide) width) tail

namespace FirstD9

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

attribute [local irreducible] output

/-- Use the original error word at modulus one and the two-step tighter
addresses for all ordinary marked or pair-score readouts. -/
noncomputable def shifted1957 : Table := tailTable 2 (fun b => read output b 0) (read output)

set_option exponentiation.threshold 10000 in
theorem shifted1957_sound (theta : Theta4) (root : ThetaRoot) {n left : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1957 ≤ ((n+1)^2-1)^4) :
    Bounds 0 n left 3947 (quarterPrefix 190) shifted1957 := by
  have before : 2^1956 ≤ ((n+1)^2-1)^4 :=
    (Nat.pow_le_pow_right (by decide) (by decide)).trans height
  have old : Bounds 0 n left 3945 (quarterPrefix 190) (read output) :=
    replay_sound theta root hn (a := 1956) (master := 7344) (K := 3945) (steps := 102)
      (first := 10792) (by decide) before (by decide) (by decide) replay_checked
  have shifted : TailBounds 2 n left 3945 (quarterPrefix 190) (read output) :=
    replay_tail_sound theta root (a := 1957) (master := 7344) (K := 3945) (steps := 102)
      (first := 10792) (by decide) hn (by decide) height (by decide) (by decide) replay_checked
  exact reindexed_bounds (by decide) (by decide) old shifted

noncomputable def shiftedMarkWord (i : ℕ) : ℕ := FineD9.markedBitWords shifted1957 0 190 956 i

set_option exponentiation.threshold 10000 in
/-- Read a reweighted physical marker without recomputing the sieve. -/
theorem shifted_mark_sound (theta : Theta4) (root : ThetaRoot) {n left i : ℕ}
    (hn : 2^48 ≤ n) (height : 2^1957 ≤ ((n+1)^2-1)^4) (hi : i ∈ Icc 47 238) :
    (scale:ℝ)*(∑ p ∈ FinePrimeMass.block (FineD9.markedBitLo 190 i) (FineD9.markedBitHi 956 i),
      max 0 ((956:ℝ)-SievePointwise.score p)*SieveMass.cofactorMass n left p (boundary 190)) ≤
      (shiftedMarkWord i:ℝ)*956*halfTableVolume n 190 :=
  FineD9.markedBitWords_sound (Y := 956) theta
    ((by decide : 2 ≤ (2:ℕ)^48).trans hn) (by decide) (by decide) hi (by decide)
    (shifted1957_sound theta root hn height)

end FirstD9

end OppermannP2.HalfTable.Packed
