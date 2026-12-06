import OppermannP2.HalfTerminalSharedPackedBudget
import OppermannP2.HalfTerminalSharedPacked

/-! A run of shifted marked reads has constant signed multipliers. Select
the same translated source in each lane of the packed numerator check. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.ShiftRuns

open LegendreP2 LegendreP2.FiniteSieve LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (bias view)
open LegendreP2.Joint.Terminal.Machine (constantHard)
open Packed (Frame)
open PackedBudget (Layer)
open private constantHard_get from LegendreP2.JointTerminalFastExpr
open private translated from OppermannP2.HalfTerminalSharedSelected
open private layerNumerator dividend correctionGap inclusionPrice_eq from
  OppermannP2.HalfTerminalSharedRoundingBudget OppermannP2.HalfTerminalSharedWitness
open private sumLayers from OppermannP2.HalfTerminalSharedSelected

def slice (start K w : ℕ) : ℕ := mix K (drop w start) 0

theorem slice_digit {K i : ℕ} (live : i<K) (start w : ℕ) :
    digit (slice start K w) i = digit w (start+i) := by
  rw [slice,mix_get,ite_eq_left live,digit_drop,Nat.add_comm]

private theorem slice_view {K i : ℕ} (live : i<K) (start w : ℕ) :
    view (slice start K w) i = view w (start+i) := by
  simp only [view,slice_digit live]

private def shifted (K start trim target lane : ℕ) (old : Frame) (up : Bool) : Option ℕ := do
  let drift := 2*(trim:ℤ)*((target:ℤ)-lane)
  let moved ← constantHard K (if up then drift else -drift)
    (slice start K old.upper) (slice start K old.lower)
  LegendreP2.Joint.Packed.add K (slice start K (old.marked lane up)) moved

private theorem shifted_at {K start trim target lane i w : ℕ} {old : Frame} {up : Bool}
    (live : i<K) (ok : shifted K start trim target lane old up = some w) :
    view w i = alignedOffer trim (start+i) target lane old.words up := by
  simp only [shifted,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨moved,checked,result⟩ := ok
  rw [LegendreP2.Joint.Packed.add_get result live,slice_view live,constantHard_get live checked]
  simp only [alignedOffer,Frame.words,Frame.hard,slice_digit live]

private def layers (K begin trim m : ℕ) (old : Frame) (up : Bool) (g : Group) (lanes : ℕ → ℕ) :
    ℕ → Option (List Layer)
  | 0 => some []
  | j+1 => do
    let prior ← layers K begin trim m old up g lanes j
    let value ← shifted K (begin+(j+1)*g.score) trim (m+j+1) (lanes (j+1)) old (flip up (j+1))
    return prior ++ [⟨value,g.low (j+1),g.high (j+1),false⟩]

private theorem layers_at {K begin trim m k i : ℕ} {old : Frame} {up : Bool} {g : Group}
    {lanes : ℕ → ℕ} {charges : List Layer} (live : i<K)
    (done : layers K begin trim m old up g lanes k = some charges) :
    (charges.map (fun q => q.value i)).sum =
    layerNumerator g (fun j => alignedOffer trim (begin+i+j*g.score) (m+j) (lanes j) old.words (flip up j)) k := by
  induction k generalizing charges with
  | zero =>
    simp only [layers,Option.some.injEq] at done
    simp [←done,layerNumerator]
  | succ j ih =>
    simp only [layers,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨oldCharges,previous,w,checked,rfl⟩ := done
    rw [List.map_append,List.sum_append,ih previous,layerNumerator]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      Layer.value,Bool.false_eq_true,ite_false,shifted_at live checked,dividend]
    rw [show begin+(j+1)*g.score+i=begin+i+(j+1)*g.score by omega, Nat.add_assoc m j 1]

def check (K begin trim Q m j : ℕ) (old next : Frame) (up : Bool) (g : Group)
    (lanes : ℕ → ℕ) : Bool :=
  match layers K begin trim m old up g lanes j with
  | none => false
  | some charges => PackedBudget.check K
      (⟨slice begin K (old.marked m up),Q,Q,false⟩ ::
        ⟨slice begin K (next.marked m up),Q,Q,true⟩ :: charges)
      (j*(Q-1)) (Q-1)

/-- Synthesize the mark for a run having no correction, from its chosen
translations in the old frame. No word from the next frame is required. -/
def rounded (K begin trim shift m j : ℕ) (old : Frame) (up : Bool) (g : Group)
    (lanes : ℕ → ℕ) : Option ℕ := do
  let q := 2^shift
  let charges ← layers K begin trim m old up g lanes j
  PackedBudget.roundWord K shift (⟨slice begin K (old.marked m up),q,q,false⟩ :: charges)
    (q*bias+j*(q-1))

theorem rounded_at {K begin trim shift m j i w : ℕ} {old : Frame} {up : Bool}
    {g : Group} {lanes : ℕ → ℕ} (live : i<K)
    (checked : rounded K begin trim shift m j old up g lanes = some w) :
    view w i = view (old.marked m up) (begin+i) +
      (layerNumerator g (fun k =>
        alignedOffer trim (begin+i+k*g.score) (m+k) (lanes k) old.words (flip up k)) j +
          (j*((2^shift:ℕ)-1):ℕ))/(2^shift : ℤ) := by
  simp only [rounded,bind,Option.bind_eq_some_iff] at checked
  obtain ⟨terms,made,result⟩ := checked
  rw [PackedBudget.roundWord_view live result,List.map_cons,List.sum_cons,layers_at live made]
  simp only [Layer.value,ite_self,Bool.false_eq_true,ite_false,slice_view live,Nat.cast_pow,Nat.cast_ofNat]
  let carry := view (old.marked m up) (begin+i)
  let price := layerNumerator g (fun k =>
    alignedOffer trim (begin+i+k*g.score) (m+k) (lanes k) old.words (flip up k)) j
  let extra := (j*((2^shift:ℕ)-1):ℕ)
  change (carry * 2^shift + price + (extra:ℤ))/2^shift = carry + (price+extra)/2^shift
  rw [show carry * 2^shift + price + (extra:ℤ) = (price+extra) + 2^shift * carry by ring,
    Int.add_mul_ediv_left _ _ (pow_ne_zero _ (by decide)),add_comm]

private theorem picked_of_budget {begin trim Q level cap M m j i : ℕ} {old next : Frame}
    {base : Table} {up : Bool} {g : Group} {lanes : ℕ → ℕ}
    (positive : 0<Q) (score : 2*trim≤g.score)
    (degree : j≤depth g (begin+i)) (legal : admits trim g (begin+i) m j up)
    (noCorrection : correctionGap trim (begin+i) m j g=0)
    (canRead : ∀ k, 0<k → k≤j → lanes k < liveCount level (begin+i+k*g.score))
    (paid : layerNumerator g (fun k =>
        alignedOffer trim (begin+i+k*g.score) (m+k) (lanes k) old.words (flip up k)) j +
          (j*(Q-1):ℕ) < (Q:ℤ)*
        (next.words.marks m (begin+i) up-old.words.marks m (begin+i) up+1)) :
    (MarkOffer.inclusion j).picked trim Q level cap M (begin+i) m old.words next.words base false up g
      (fun k => .shift (lanes k)) := by
    let s := begin+i
    let picks (k : ℕ) := ReadChoice.shift (lanes k)
    have aligned (k : ℕ) (pos : 0<k) (used : k≤j) :
        readPicked trim old.words base false level cap (s+k*g.score)
          (Rebate.residual trim s m-(k:ℤ)*(g.score-2*trim:ℕ)) (flip up k) (picks k) =
          alignedOffer trim (s+k*g.score) (m+k) (lanes k) old.words (flip up k) := by
      rw [←residual_after_shift score]
      have good : lanes k < liveCount level (s+k*g.score) := canRead k pos used
      simp only [picks,readPicked,Bool.false_eq_true,ite_false,ite_eq_left good,translated,alignedOffer]
      have drift : Rebate.residual trim (s+k*g.score) (m+k) -
          Rebate.residual trim (s+k*g.score) (lanes k) =
          2*(trim:ℤ)*(((m+k:ℕ):ℤ)-lanes k) := by
        unfold Rebate.residual
        ring
      rw [drift]
    have prices :
        layerNumerator g (fun k => readPicked trim old.words base false level cap (s+k*g.score)
          (Rebate.residual trim s m-(k:ℤ)*(g.score-2*trim:ℕ)) (flip up k) (picks k)) j =
        layerNumerator g (fun k => alignedOffer trim (s+k*g.score) (m+k) (lanes k) old.words (flip up k)) j := by
      have aux (k : ℕ) (bound : k≤j) :
          layerNumerator g (fun l => readPicked trim old.words base false level cap (s+l*g.score)
            (Rebate.residual trim s m-(l:ℤ)*(g.score-2*trim:ℕ)) (flip up l) (picks l)) k =
          layerNumerator g (fun l => alignedOffer trim (s+l*g.score) (m+l) (lanes l) old.words (flip up l)) k := by
        induction k with
        | zero => rfl
        | succ k ih => rw [layerNumerator,layerNumerator,ih (by omega),aligned (k+1) (by omega) bound]
      exact aux j le_rfl
    have direct : checkNumerator trim Q level cap s m j old.words base false up g picks (next.words.marks m s up)=true := by
      unfold checkNumerator
      rw [noCorrection]
      simp only [Nat.cast_zero,zero_mul,add_zero]
      apply decide_eq_true
      rw [prices]
      simpa only [s,Nat.cast_mul,Int.natCast_sub (by omega : 1≤Q),Nat.cast_one] using paid
    exact ⟨degree,legal,checkNumerator_sound positive direct⟩

theorem check_picked_at {K begin trim Q level cap M m j i : ℕ} {old next : Frame}
    {base : Table} {up : Bool} {g : Group} {lanes : ℕ → ℕ}
    (positive : 0<Q) (score : 2*trim≤g.score) (live : i<K)
    (degree : j≤depth g (begin+i)) (legal : admits trim g (begin+i) m j up)
    (noCorrection : correctionGap trim (begin+i) m j g=0)
    (canRead : ∀ k, 0<k → k≤j → lanes k < liveCount level (begin+i+k*g.score))
    (passed : check K begin trim Q m j old next up g lanes=true) :
    (MarkOffer.inclusion j).picked trim Q level cap M (begin+i) m old.words next.words base false up g
      (fun k => .shift (lanes k)) := by
  unfold check at passed
  split at passed
  next => contradiction
  next charges checked =>
    have all := PackedBudget.check_at live passed
    simp only [List.map_cons,List.sum_cons] at all
    rw [layers_at live checked] at all
    simp only [Layer.value,ite_self,Bool.false_eq_true,ite_true,ite_false,slice_view live] at all
    have cast : ((Q-1:ℕ):ℤ)=(Q:ℤ)-1 := Int.natCast_sub (by omega)
    apply picked_of_budget positive score degree legal noCorrection canRead
    change _ < (Q:ℤ)*(view (next.marked m up) (begin+i)-view (old.marked m up) (begin+i)+1)
    push_cast [cast] at all ⊢
    linarith only [all]

theorem rounded_picked_at {K begin trim shift level cap M m j i w : ℕ} {old next : Frame}
    {base : Table} {up : Bool} {g : Group} {lanes : ℕ → ℕ}
    (score : 2*trim≤g.score) (live : i<K)
    (degree : j≤depth g (begin+i)) (legal : admits trim g (begin+i) m j up)
    (noCorrection : correctionGap trim (begin+i) m j g=0)
    (canRead : ∀ k, 0<k → k≤j → lanes k < liveCount level (begin+i+k*g.score))
    (result : rounded K begin trim shift m j old up g lanes = some w)
    (capAt : view w i ≤ next.words.marks m (begin+i) up) :
    (MarkOffer.inclusion j).picked trim (2^shift) level cap M (begin+i) m
      old.words next.words base false up g (fun k => .shift (lanes k)) := by
  apply picked_of_budget (by positivity) score degree legal noCorrection canRead
  have cap := rounded_at live result
  simp only [Frame.words,Nat.cast_pow,Nat.cast_ofNat] at ⊢ capAt cap
  rw [mul_comm (2^shift:ℤ),←Int.ediv_lt_iff_lt_mul (by positivity)]
  linarith only [cap,capAt]

theorem check_inclusion_at {K begin trim Q level cap M m j i : ℕ} {old next : Frame}
    {base : Table} {up : Bool} {g : Group} {lanes : ℕ → ℕ}
    (trimPos : 0<trim) (positive : 0<Q) (score : 2*trim≤g.score) (live : i<K)
    (degree : j≤depth g (begin+i)) (legal : admits trim g (begin+i) m j up)
    (noCorrection : correctionGap trim (begin+i) m j g=0)
    (canRead : ∀ k, 0<k → k≤j → lanes k < liveCount level (begin+i+k*g.score))
    (passed : check K begin trim Q m j old next up g lanes=true) :
    (MarkOffer.inclusion j).checked trim Q level cap M (begin+i) m old.words next.words base false up g :=
  MarkOffer.checked_of_picked trimPos positive
    (check_picked_at positive score live degree legal noCorrection canRead passed)

/-- The budget depends on the carry and the chosen lane in each layer.
All other entries may still be supplied by the hard-sieve fallback. -/
theorem check_completed_at {K begin trim Q level cap M m j i : ℕ} {old next : Frame}
    {base : Table} {up : Bool} {g prior : Group} {lanes : ℕ → ℕ}
    {older newer : ℕ → ℕ → Bool → Bool}
    (trimPos : 0<trim) (positive : 0<Q) (score : 2*trim≤g.score) (live : i<K)
    (degree : j≤depth g (begin+i)) (legal : admits trim g (begin+i) m j up)
    (noCorrection : correctionGap trim (begin+i) m j g=0)
    (canRead : ∀ k, 0<k → k≤j → lanes k < liveCount level (begin+i+k*g.score))
    (carry : older m (begin+i) up = true)
    (available : ∀ k, 0<k → k≤j → older (lanes k) (begin+i+k*g.score) (flip up k)=true)
    (expected : newer m (begin+i) up = true)
    (passed : check K begin trim Q m j old next up g lanes=true) :
    (MarkOffer.inclusion j).checked trim Q level cap M (begin+i) m
      (completeMarks trim prior base old.words older) (completeMarks trim g base next.words newer)
      base false up g := by
  let s := begin+i
  let before := completeMarks trim prior base old.words older
  let after := completeMarks trim g base next.words newer
  let picks (k : ℕ) := ReadChoice.shift (lanes k)
  let word (frame : TerminalWords) (k : ℕ) :=
    if k=0 then frame.marks m s up else
      readPicked trim frame base false level cap (s+k*g.score)
        (Rebate.residual trim s m-(k:ℤ)*(g.score-2*trim:ℕ)) (flip up k) (picks k)
  have readSame {k : ℕ} (used : k≤j) : word before k=word old.words k := by
    by_cases first : k=0
    · simpa only [word,first,ite_true,before] using completeMarks_at carry
    · have pos : 0<k := Nat.pos_of_ne_zero first
      have there : lanes k < liveCount level (s+k*g.score) := canRead _ pos used
      simp only [word,first,ite_false,picks,readPicked,Bool.false_eq_true,ite_eq_left there,translated]
      have same := completeMarks_at (trim:=trim) (g:=prior) (base:=base) (stored:=old.words)
        (available _ pos used)
      rw [show before.marks (lanes k) (s+k*g.score) (flip up k) =
        old.words.marks (lanes k) (s+k*g.score) (flip up k) from same]
      rfl
  have totalSame {k : ℕ} (used : k≤j) :
      sumLayers Q g (word before) k=sumLayers Q g (word old.words) k := by
    induction k with
    | zero => exact readSame used
    | succ k ih =>
      rw [sumLayers,sumLayers,ih (by omega),readSame used]
  have paid := (check_picked_at (M:=M) (cap:=cap) (base:=base) positive score live
    degree legal noCorrection canRead passed).2.2
  apply MarkOffer.checked_of_picked trimPos positive (picks:=picks)
  refine ⟨degree,legal,?_⟩
  change sumLayers Q g (word before) j+debit trim Q s m j before g ≤ after.marks m s up
  rw [totalSame le_rfl]
  rw [show debit trim Q s m j before g=debit trim Q s m j old.words g by rfl]
  rw [show after.marks m s up=next.words.marks m s up from completeMarks_at expected]
  exact paid

/-- Degree and correction need only the right endpoint, and availability
of a translated lane needs only the left endpoint. -/
theorem range_conditions {K begin trim level m j readDepth i : ℕ} {up : Bool}
    {g : Group} {lanes : ℕ → ℕ} (live : i<K)
    (degree : j≤depth g (begin+K-1))
    (direction : up=decide (Even j))
    (noCorrection : correctionGap trim (begin+K-1) m j g=0)
    (canRead : ∀ k, 0<k → k≤readDepth → lanes k<liveCount level (begin+k*g.score)) :
    j≤depth g (begin+i) ∧ admits trim g (begin+i) m j up ∧
      correctionGap trim (begin+i) m j g=0 ∧
      (∀ k, 0<k → k≤readDepth → lanes k<liveCount level (begin+i+k*g.score)) := by
  have address : begin+i≤begin+K-1 := by omega
  have available : j≤depth g (begin+i) := by
    apply degree.trans
    exact min_le_min le_rfl (min_le_min le_rfl
      (Nat.div_le_div_right (Nat.sub_le_sub_left address terminalHigh)))
  have charge (used : j<g.size) :
      ((j+1:ℕ):ℤ)*(g.score-2*trim:ℕ)≤Rebate.residual trim (begin+i) m := by
    simp only [correctionGap,used,ite_true] at noCorrection
    have last := Int.toNat_eq_zero.mp noCorrection
    unfold Rebate.residual at last ⊢
    omega
  refine ⟨available,⟨direction,?_⟩,?_,?_⟩
  · intro used impossible
    exact ((not_lt_of_ge (charge used)) impossible).elim
  · unfold correctionGap
    split
    next used => exact Int.toNat_eq_zero.mpr (sub_nonpos.mpr (charge used))
    next => rfl
  · intro k positive used
    apply (canRead k positive used).trans_le
    exact min_le_min le_rfl (Nat.div_le_div_right (by omega))

#print axioms check_inclusion_at
#print axioms rounded_picked_at
#print axioms check_completed_at
#print axioms range_conditions

end OppermannP2.HalfTerminalQuadratic.Shared.ShiftRuns
