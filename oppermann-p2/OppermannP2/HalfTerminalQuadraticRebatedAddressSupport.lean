import OppermannP2.HalfTerminalQuadraticRebatedAdvance
import OppermannP2.HalfTerminalQuadraticSparseReplay

/-! Address-local checks for rebate-dependent marked states. -/

namespace OppermannP2.HalfTerminalQuadratic.Rebate

open Finset LegendreP2 LegendreP2.FiniteSieve HalfJoint
open LegendreP2.Joint (linear)
open LegendreP2.Joint.Direct25 (term)
open TerminalWords.SameOn (Covers)
open private layer layer_zero layer_of_degree from OppermannP2.HalfTerminalQuadraticStateWindow
open private translatedOffer channelOffers from OppermannP2.HalfTerminalQuadraticRebatedAdvance
open private physical_hard_bounds from OppermannP2.HalfTerminalQuadraticLattice

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

variable {a b : TerminalWords} {selected : ℕ → Prop} {s : ℕ}

private theorem read_eq (trim : ℕ) (same : a.SameOn b selected) {x : ℕ}
    (inside : selected x) (initial : Bool) (level residual : ℕ) (up : Bool) :
    readAt trim a initial level x residual up=readAt trim b initial level x residual up := by
  have branches :
      channelOffers trim a.hard a.marks x (TerminalWords.lastChannel initial level x) residual up =
        channelOffers trim b.hard b.marks x (TerminalWords.lastChannel initial level x) residual up := by
    funext m
    simp only [channelOffers,translatedOffer,same.pos x inside,same.neg x inside,
      same.mark x inside]
  simp only [readAt,signedWordAt,branches,translatedOffer,same.pos x inside,
    same.neg x inside,same.mark x inside]

private theorem correction_eq (trim : ℕ) (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (positive : 0 < g.score)
    {m j : ℕ} {up : Bool} (available : truncationAvailable trim g s m j up) (Q : ℕ) :
    correction trim a Q s m j g=correction trim b Q s m j g := by
  unfold correction
  split
  · rename_i more
    by_cases charged : residual trim s m < ((j+1:ℕ):ℤ)*(g.score-2*trim:ℕ)
    · have inside := layer_of_degree covers live positive (available.2.2 more charged)
      rw [same.pos _ inside]
    · rw [show max 0 (((j+1:ℕ):ℤ)*(g.score-2*trim:ℕ)-residual trim s m)=0 from max_eq_left (by omega)]
      simp
  · rfl

private theorem truncated_eq (trim : ℕ) (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (positive : 0 < g.score)
    (base : Table) (initial : Bool) (Q previousWeight : ℕ) {m j : ℕ} {up : Bool}
    (available : truncationAvailable trim g s m j up) :
    truncated trim a base initial up Q previousWeight s m j g (correction trim a Q s m j g)=
      truncated trim b base initial up Q previousWeight s m j g (correction trim b Q s m j g) := by
  unfold truncated
  rw [correction_eq trim same covers live positive available Q]
  congr 1
  apply Finset.sum_congr rfl
  intro i used
  have bound : i ≤ j := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using used
  have inside := layer_of_degree covers live positive (bound.trans available.1)
  have child :
      childAt trim a base initial previousWeight (s+i*g.score) (m+i) (flip up i) =
        childAt trim b base initial previousWeight (s+i*g.score) (m+i) (flip up i) := by
    simp only [childAt,same.pos _ inside,same.neg _ inside,
      same.mark _ inside]
  by_cases zero : i=0
  · subst i
    simpa only [term,ite_eq_left rfl,ite_true] using child
  · simp only [term,ite_eq_right zero,child]

private theorem occupancy_eq (trim : ℕ) (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (positive : 0 < g.score)
    (initial up : Bool) (Q level m M : ℕ) :
    occupancyOffers trim a initial up Q level s m M g=occupancyOffers trim b initial up Q level s m M g := by
  have here := layer_zero covers live
  have one (allowed : s+g.score ≤ terminalHigh) : selected (s+g.score) := by
    simpa only [Nat.one_mul] using layer covers (j:=1) (by omega : 1 ≤ max 2 g.size)
      (by simpa only [Nat.one_mul] using allowed)
  have earlier (allowed : 2 ≤ stageDegree g s) : s+g.score ≤ terminalHigh := by
    have cap := allowed.trans ((min_le_right ..).trans (min_le_right ..))
    have fits := (Nat.le_div_iff_mul_le positive).mp cap
    omega
  have firstOffer (x y : ℕ) :
      (if s+g.score ≤ terminalHigh then [occupied trim a initial Q level s m x y M g] else []) =
      (if s+g.score ≤ terminalHigh then [occupied trim b initial Q level s m x y M g] else []) := by
    split
    · rename_i allowed
      simp only [occupied,same.mark s here,read_eq trim same (one allowed)]
    · rfl
  have secondOffer (x y : ℕ) :
      (if 2 ≤ stageDegree g s then [quadratic trim a initial Q 2 level s m x y M g,
        quadratic trim a initial Q 3 level s m x y M g] else []) =
      (if 2 ≤ stageDegree g s then [quadratic trim b initial Q 2 level s m x y M g,
        quadratic trim b initial Q 3 level s m x y M g] else []) := by
    split
    · rename_i allowed
      have two := layer_of_degree covers live positive allowed
      simp only [quadratic,same.mark s here,
        read_eq trim same (one (earlier allowed)),read_eq trim same two]
    · rfl
  simp only [occupancyOffers,firstOffer,secondOffer]

theorem marked_eq (trim : ℕ) (same : a.SameOn b selected) {g : Group}
    (covers : Covers selected s g) (live : s ≤ terminalHigh) (positive : 0 < g.score)
    (base : Table) (initial up : Bool) (Q level previousWeight M m : ℕ) :
    (advance trim a base initial Q level previousWeight M g).marks m s up=
      (advance trim b base initial Q level previousWeight M g).marks m s up := by
  have hard := same.hard_eq covers live positive Q M
  have ordinary (channel : ℕ) :
      truncationOffers trim a base initial up Q previousWeight s channel g =
        truncationOffers trim b base initial up Q previousWeight s channel g := by
    unfold truncationOffers
    apply List.map_congr_left
    intro j used
    have valid : truncationAvailable trim g s channel j up := of_decide_eq_true (List.mem_filter.mp used).2
    exact truncated_eq trim same covers live positive base initial Q previousWeight valid
  have occupied (channel : ℕ) := occupancy_eq trim same covers live positive initial up Q level channel M
  have localEq (channel : ℕ) :
      localMark trim a base (terminalHardAfter Q M g a.hard) initial up Q level previousWeight s channel M g=
        localMark trim b base (terminalHardAfter Q M g b.hard) initial up Q level previousWeight s channel M g := by
    simp only [localMark,ordinary,occupied,fallbackAt,hard.1,hard.2]
  induction m with
  | zero => exact localEq 0
  | succ m earlier =>
    simp only [advance,nextMark.eq_2] at earlier ⊢
    simp only [localEq,neighborAt,hard.1,hard.2,earlier]


theorem agreement_advanceLocal_at {g : Group}
    (trim : ℕ) (same : a.SameOn b selected) (reads : Covers selected s g)
    (live : s ≤ terminalHigh) (positive : 0 < g.score) (base : Table) (initial : Bool)
    (Q level previousWeight M : ℕ) :
    (advanceLocal trim a base initial Q level previousWeight M g).SameOn
      (advanceLocal trim b base initial Q level previousWeight M g) (·=s) := by
  have hard := same.hard_eq reads live positive Q M
  have left := terminalHardAfter_at Q M g a.hard live
  have right := terminalHardAfter_at Q M g b.hard live
  constructor
  · intro x atAddress
    subst x
    exact left.1.symm.trans (hard.1.trans right.1)
  · intro x atAddress
    subst x
    exact left.2.symm.trans (hard.2.trans right.2)
  · intro x atAddress m up
    subst x
    exact (advance_mark_local trim a base initial up Q level previousWeight M g live m).symm.trans
      ((marked_eq trim same reads live positive base initial up Q level previousWeight M m).trans
        (advance_mark_local trim b base initial up Q level previousWeight M g live m))

theorem agreement_advanceLocal {g : Group}
    (trim : ℕ) (same : a.SameOn b selected) (reads : Covers selected s g)
    (live : s ≤ terminalHigh) (positive : 0 < g.score) (base : Table) (Q level previousWeight M : ℕ) :
    (advanceLocal trim a base false Q level previousWeight M g).SameOn
      (advanceLocal trim b base false Q level previousWeight M g) (·=s) :=
  agreement_advanceLocal_at trim same reads live positive base false Q level previousWeight M

def selectedFill (trim : ℕ) (baseWords : Table) (saved : TerminalWords) (select : ℕ → Prop)
    [DecidablePred select] (cap : ℕ) : TerminalWords :=
  ⟨⟨fun s => if select s then saved.hard.pos s else baseWords.pos s,
    fun s => if select s then saved.hard.neg s else 0⟩,
    fun m s up => if select s then saved.marks m s up else fallbackAt trim baseWords (coarseHard baseWords) s m cap up⟩

theorem transfer_selected {trim Q n A lower level cap : ℕ} {initial : Bool}
    {base P : Finset ℕ} {w : ℕ → ℝ} {expected saved : TerminalWords} {baseWords : Table}
    {select : ℕ → Prop} [DecidablePred select]
    (actual : Sound trim Q n A lower level initial base P w expected)
    (words : ∀ s ≤ terminalHigh,select s → CoversAt expected saved initial level s)
    (weights : ∀ p∈P,0≤w p ∧ w p≤cap)
    (base_bound : ∀ {d s},TerminalCell lower base d s → hardMass Q n A d base ≤ baseWords.pos s) :
    Sound trim Q n A lower level initial base P w (selectedFill trim baseWords saved select cap) := by
  constructor
  · intro d s cell
    by_cases fits : select s
    · obtain ⟨a,b⟩ := actual.hard cell
      obtain ⟨p,m,_⟩ := words s cell.live fits
      have result : hardMass Q n A d (base∪P) ≤ saved.hard.pos s ∧
          -hardMass Q n A d (base∪P) ≤ saved.hard.neg s :=
        ⟨a.trans (by exact_mod_cast p),b.trans (by exact_mod_cast m)⟩
      simpa only [selectedFill,ite_eq_left fits] using result
    · obtain ⟨nonnegative,coarse⟩ := physical_hard_bounds Q n A d base P
      have result : hardMass Q n A d (base∪P) ≤ baseWords.pos s ∧ -hardMass Q n A d (base∪P) ≤ 0 :=
        ⟨coarse.trans (base_bound cell.previous),neg_nonpos.mpr nonnegative⟩
      simpa only [selectedFill,ite_eq_right fits,Int.cast_zero] using result
  · intro d s m cell channel live up
    by_cases fits : select s
    · have result := actual.marked cell channel live up
      obtain ⟨p,m'⟩ := (words s cell.live fits).2.2 ⟨m,channel⟩ live
      have joint : signed Q n A d (jointWeight n A base P w (residual trim s m)) up ≤ saved.marks m s up := by
        cases up
        · exact result.trans (by exact_mod_cast m')
        · exact result.trans (by exact_mod_cast p)
      simpa only [selectedFill,ite_eq_left fits] using joint
    · have source := base_bound cell.previous
      obtain ⟨nonnegative,coarse⟩ := physical_hard_bounds Q n A d base P
      have result := fallbackAt_sound (trim:=trim) (up:=up) (m:=m) w baseWords (coarseHard baseWords) weights
        source (coarse.trans source) (by simpa [coarseHard] using neg_nonpos.mpr nonnegative)
      simpa only [selectedFill,ite_eq_right fits] using result


#print axioms agreement_advanceLocal
#print axioms transfer_selected

end OppermannP2.HalfTerminalQuadratic.Rebate
