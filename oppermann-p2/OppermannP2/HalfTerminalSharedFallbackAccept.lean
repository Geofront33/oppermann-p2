import OppermannP2.HalfTerminalSharedFallbackRun

/-! A packed inclusion budget whose final old-state read uses the coarse
hard-sieve formula. The earlier reads reuse the shifted-run construction. -/

namespace OppermannP2.HalfTerminalQuadratic.Shared.FallbackAccept

open LegendreP2 LegendreP2.FiniteSieve LegendreP2.FiniteSieve.SimdWords
open LegendreP2.Joint.Packed (view)
open Packed (Frame)
open PackedBudget (Layer)
open ShiftRuns (slice)
open private layers layers_at slice_view from OppermannP2.HalfTerminalSharedShiftRuns
open private translated sumLayers from OppermannP2.HalfTerminalSharedSelected
open private layerNumerator dividend correctionGap from OppermannP2.HalfTerminalSharedRoundingBudget

def picks (j : ℕ) (lanes : ℕ → ℕ) (k : ℕ) : ReadChoice :=
  if k=j then .coarse else .shift (lanes k)

private def target (trim begin m j : ℕ) (g : Group) : ℤ :=
  Rebate.residual trim begin m-(j:ℤ)*(g.score-2*trim:ℕ)

private theorem target_at (trim begin m j i : ℕ) (g : Group) :
    target trim begin m j g - i = target trim (begin+i) m j g := by
  simp only [target,Rebate.residual,Nat.cast_add]
  ring

private def charges (K begin trim cap m j coordinates : ℕ) (old base : Frame) (up : Bool)
    (g : Group) (lanes : ℕ → ℕ) : Option (List Layer) := do
  let priorTerms ← layers K begin trim m old up g lanes (j-1)
  let coords ← FallbackRun.unbias K coordinates
  let last ← FallbackRun.value K (begin+j*g.score) cap (target trim begin m j g) coords old base (flip up j)
  return priorTerms ++ [⟨last,g.low j,g.high j,false⟩]

def check (K begin trim Q cap m j coordinates : ℕ) (old base next : Frame) (up : Bool)
    (g : Group) (lanes : ℕ → ℕ) : Bool :=
  match charges K begin trim cap m j coordinates old base up g lanes with
  | none => false
  | some terms => PackedBudget.check K
      (⟨slice begin K (old.marked m up),Q,Q,false⟩ ::
        ⟨slice begin K (next.marked m up),Q,Q,true⟩ :: terms)
      (j*(Q-1)) (Q-1)

private theorem numerator_eq_of_agree {g : Group} {left right : ℕ → ℤ} {j : ℕ}
    (eq : ∀ k, 0<k → k≤j → left k=right k) :
    layerNumerator g left j = layerNumerator g right j := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [layerNumerator,layerNumerator,ih (fun k pos upper => eq k pos (by omega)),eq (n+1) (by omega) le_rfl]

private theorem charges_at {K begin trim cap m j coordinates i : ℕ} {old base : Frame}
    {up : Bool} {g : Group} {lanes : ℕ → ℕ} {terms : List Layer}
    (positive : 0<j) (score : 2*trim≤g.score) (live : i<K) (coordinate : view coordinates i=i)
    {level : ℕ} (canRead : ∀ k, 0<k → k<j → lanes k < liveCount level (begin+i+k*g.score))
    (done : charges K begin trim cap m j coordinates old base up g lanes = some terms) :
    (terms.map (fun q => q.value i)).sum =
      layerNumerator g (fun k => readPicked trim old.words base.hard false level cap (begin+i+k*g.score)
        (target trim (begin+i) m k g) (flip up k) (picks j lanes k)) j := by
  simp only [charges,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
  obtain ⟨priorTerms,hprior,coords,hcoords,last,hlast,rfl⟩ := done
  let readWord (k : ℕ) := readPicked trim old.words base.hard false level cap (begin+i+k*g.score)
    (target trim (begin+i) m k g) (flip up k) (picks j lanes k)
  let aligned (k : ℕ) := alignedOffer trim (begin+i+k*g.score) (m+k) (lanes k) old.words (flip up k)
  have prefixRead (k : ℕ) (pos : 0<k) (used : k≤j-1) : readWord k=aligned k := by
    have allowed := canRead k pos (by omega)
    have other : k≠j := by omega
    simp only [readWord,target,picks,ite_eq_right other]
    rw [←residual_after_shift score]
    simp only [aligned,readPicked,Bool.false_eq_true,ite_false,ite_eq_left allowed,translated,alignedOffer]
    have drift : Rebate.residual trim (begin+i+k*g.score) (m+k) -
        Rebate.residual trim (begin+i+k*g.score) (lanes k) =
        2*(trim:ℤ)*(((m+k:ℕ):ℤ)-lanes k) := by
      unfold Rebate.residual
      ring
    rw [drift]
  have lastRead : view last i=readWord j := by
    have exactLast := FallbackRun.value_readPicked_at_of_checked (trim:=trim) (level:=level) live
      (FallbackRun.unbias_at live coordinate hcoords) hlast
    rw [target_at] at exactLast
    rw [show begin+j*g.score+i=begin+i+j*g.score by omega] at exactLast
    simpa only [readWord,picks,ite_true] using exactLast
  have step : layerNumerator g readWord j = layerNumerator g readWord (j-1) + dividend g (readWord j) j := by
    conv_lhs => rw [show j = j-1+1 by omega, layerNumerator]
    rw [show j-1+1=j by omega]
  change ((priorTerms ++ [Layer.mk last (g.low j) (g.high j) false]).map (fun q : Layer => q.value i)).sum =
    layerNumerator g readWord j
  rw [List.map_append,List.sum_append,layers_at live hprior,step,numerator_eq_of_agree prefixRead]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Layer.value,Bool.false_eq_true,
    ite_false,lastRead,dividend,aligned,ge_iff_le]

theorem check_picked_at {K begin trim Q cap m j coordinates i level M : ℕ} {old base next : Frame}
    {up : Bool} {g : Group} {lanes : ℕ → ℕ}
    (positive : 0<Q) (nonzero : 0<j) (score : 2*trim≤g.score) (live : i<K)
    (coordinate : view coordinates i=i) (degree : j≤depth g (begin+i))
    (legal : admits trim g (begin+i) m j up) (noCorrection : correctionGap trim (begin+i) m j g=0)
    (canRead : ∀ k, 0<k → k<j → lanes k < liveCount level (begin+i+k*g.score))
    (passed : check K begin trim Q cap m j coordinates old base next up g lanes=true) :
    (MarkOffer.inclusion j).picked trim Q level cap M (begin+i) m old.words next.words base.hard false up g
      (picks j lanes) := by
  unfold check at passed
  split at passed
  next => contradiction
  next terms checked =>
    have sum := charges_at nonzero score live coordinate canRead checked
    have all := PackedBudget.check_at live passed
    simp only [List.map_cons,List.sum_cons] at all
    rw [sum] at all
    simp only [Layer.value,ite_self,Bool.false_eq_true,ite_true,ite_false,slice_view live] at all
    have direct : checkNumerator trim Q level cap (begin+i) m j old.words base.hard false up g
        (picks j lanes) (next.words.marks m (begin+i) up) = true := by
      unfold checkNumerator
      rw [noCorrection]
      simp only [Nat.cast_zero,zero_mul,add_zero]
      apply decide_eq_true
      have cast : ((Q-1:ℕ):ℤ)=(Q:ℤ)-1 := Int.natCast_sub (by omega)
      push_cast [cast] at all
      change layerNumerator g (fun k => readPicked trim old.words base.hard false level cap (begin+i+k*g.score)
          (target trim (begin+i) m k g) (flip up k) (picks j lanes k)) j +
          (j:ℤ)*((Q:ℤ)-1) < (Q:ℤ)*(view (next.marked m up) (begin+i)-view (old.marked m up) (begin+i)+1)
      linarith only [all]
    exact ⟨degree,legal,checkNumerator_sound positive direct⟩

theorem check_completed_at {K begin trim Q cap m j coordinates i level M : ℕ} {old base next : Frame}
    {up : Bool} {g prior : Group} {lanes : ℕ → ℕ} {older newer : ℕ → ℕ → Bool → Bool}
    (trimPos : 0<trim) (positive : 0<Q) (nonzero : 0<j) (score : 2*trim≤g.score) (live : i<K)
    (coordinate : view coordinates i=i) (degree : j≤depth g (begin+i))
    (legal : admits trim g (begin+i) m j up) (noCorrection : correctionGap trim (begin+i) m j g=0)
    (canRead : ∀ k, 0<k → k<j → lanes k < liveCount level (begin+i+k*g.score))
    (carry : older m (begin+i) up=true)
    (available : ∀ k, 0<k → k<j → older (lanes k) (begin+i+k*g.score) (flip up k)=true)
    (expected : newer m (begin+i) up=true)
    (passed : check K begin trim Q cap m j coordinates old base next up g lanes=true) :
    (MarkOffer.inclusion j).checked trim Q level cap M (begin+i) m
      (completeMarks trim prior base.hard old.words older) (completeMarks trim g base.hard next.words newer)
      base.hard false up g := by
  let s := begin+i
  let before := completeMarks trim prior base.hard old.words older
  let after := completeMarks trim g base.hard next.words newer
  let word (frame : TerminalWords) (k : ℕ) :=
    if k=0 then frame.marks m s up else readPicked trim frame base.hard false level cap (s+k*g.score)
      (target trim s m k g) (flip up k) (picks j lanes k)
  have readSame {k : ℕ} (used : k≤j) : word before k=word old.words k := by
    by_cases first : k=0
    · simpa only [word,first,ite_true,before] using completeMarks_at carry
    by_cases last : k=j
    · simp only [word,ite_eq_right first,picks,ite_eq_left last,readPicked,Bool.false_eq_true,ite_false,before,completeMarks]
    · have pos : 0<k := Nat.pos_of_ne_zero first
      have early : k<j := lt_of_le_of_ne used last
      simp only [word,ite_eq_right first,picks,ite_eq_right last,readPicked,Bool.false_eq_true,ite_false,translated]
      have same := completeMarks_at (trim:=trim) (g:=prior) (base:=base.hard) (stored:=old.words)
        (available k pos early)
      rw [show before.marks (lanes k) (s+k*g.score) (flip up k) =
        old.words.marks (lanes k) (s+k*g.score) (flip up k) from same]
      rfl
  have totalSame {k : ℕ} (used : k≤j) : sumLayers Q g (word before) k=sumLayers Q g (word old.words) k := by
    induction k with
    | zero => exact readSame used
    | succ k ih => rw [sumLayers,sumLayers,ih (by omega),readSame used]
  have paid := (check_picked_at (M:=M) positive nonzero score live coordinate degree legal noCorrection canRead passed).2.2
  apply MarkOffer.checked_of_picked trimPos positive (picks:=picks j lanes)
  refine ⟨degree,legal,?_⟩
  change sumLayers Q g (word before) j+debit trim Q s m j before g ≤ after.marks m s up
  rw [totalSame le_rfl]
  rw [show debit trim Q s m j before g=debit trim Q s m j old.words g by rfl]
  rw [show after.marks m s up=next.words.marks m s up from completeMarks_at expected]
  exact paid

#print axioms check_picked_at
#print axioms check_completed_at

end OppermannP2.HalfTerminalQuadratic.Shared.FallbackAccept
