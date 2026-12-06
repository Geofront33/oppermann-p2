import OppermannP2.Analytic.D8Pilot1968
import OppermannP2.Analytic.D8GroupedRefund

/-! One arithmetic mask and two affine parity tracks for the first D8 pilot. -/

namespace OppermannP2.D8Pilot1968

open Finset D8GroupedRefund
open AdaptivePairHarmonic (cut)

local instance : DecidableEq (ℕ×ℕ) := instDecidableEqProd
local instance : DecidableEq (ℕ×ℕ×ℕ) := instDecidableEqProd

set_option Elab.async false
set_option maxHeartbeats 500000

def refGap : ℕ := 1006

def slack (even : Bool) : ℕ := if even then 60 else 58

def level (even : Bool) (p q : ℕ) : ℕ := min 624 (8*((1971/2-(4*q+2*p+slack even))/8))

def eligible (even : Bool) (p q : ℕ) : Prop :=
  p<q ∧ cut p+cut q<refGap ∧ 384≤level even p q

instance (even : Bool) (p q : ℕ) : Decidable (eligible even p q) := by unfold eligible; infer_instance

def boxMask (even : Bool) : Finset (ℕ×ℕ) :=
  ((Icc 48 66) ×ˢ (range 252)).filter fun r => eligible even r.1 r.2

theorem mask_facts {even : Bool} {p q : ℕ} (mem : (p,q)∈boxMask even) :
    48 ≤ p ∧ p ≤ 66 ∧ p < q ∧ 192 ≤ cut p ∧ cut p+cut q < refGap ∧
      384 ≤ level even p q ∧ level even p q < 625 ∧ level even p q%8=0 := by
  obtain ⟨packed,lt,live,fit⟩ := mem_filter.mp mem
  obtain ⟨inP,_⟩ := mem_product.mp packed
  obtain ⟨pmin,pmax⟩ := mem_Icc.mp inP
  refine ⟨pmin,pmax,lt,by unfold cut; omega,live,fit,?_,?_⟩
  · unfold level
    omega
  · unfold level
    rcases le_total 624 (8*((1971/2-(4*q+2*p+slack even))/8)) with le | le
    · rw [min_eq_left le]
    · rw [min_eq_right le]
      omega

def groupId (even : Bool) (p q : ℕ) : ℕ×ℕ×ℕ := (p,q+level even p q/4,(q-p)/8)

def groupIds (even : Bool) : Finset (ℕ×ℕ×ℕ) :=
  (boxMask even).image fun r => groupId even r.1 r.2

def groupFromId (even : Bool) (key : ℕ×ℕ×ℕ) : Group :=
  ⟨key.1,key.2.1,(Ico (key.1+8*key.2.2) (key.1+8*(key.2.2+1))).filter fun q =>
    (48 ≤ key.1 ∧ key.1 ≤ 66 ∧ q < 252 ∧ eligible even key.1 q) ∧ groupId even key.1 q=key⟩

def groups (even : Bool) : Finset Group := (groupIds even).image (groupFromId even)

theorem group_fields {even : Bool} {g : Group} (hg : g ∈ groups even) {q : ℕ} (hq : q ∈ g.columns) :
    (g.left,q)∈boxMask even ∧ g.productBit=q+level even g.left q/4 := by
  obtain ⟨key,_,rfl⟩ := mem_image.mp hg
  obtain ⟨_,⟨pmin,pmax,qfit,legal⟩,sel⟩ := mem_filter.mp hq
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨pmin,pmax⟩,mem_range.mpr qfit⟩,legal⟩,
    (congrArg (Prod.fst ∘ Prod.snd) sel).symm⟩

theorem group_left_pos {even : Bool} {g : Group} (hg : g ∈ groups even) : 0 < g.left := by
  obtain ⟨id,hid,rfl⟩ := mem_image.mp hg
  obtain ⟨⟨p,q⟩,hbox,rfl⟩ := mem_image.mp hid
  have hp := (mask_facts hbox).1
  exact (show 0 < p by omega)

theorem groups_disjoint (even : Bool) : (groups even : Set Group).PairwiseDisjoint Group.keys := by
  intro g hg h hh distinct
  apply disjoint_left.mpr
  intro box gin hin
  obtain ⟨k,_,rfl⟩ := mem_image.mp hg
  obtain ⟨l,_,rfl⟩ := mem_image.mp hh
  obtain ⟨q,hq,rfl⟩ := mem_image.mp gin
  obtain ⟨q',hq',matchPair⟩ := mem_image.mp hin
  have matchP := congrArg Prod.fst matchPair
  have matchQ := congrArg Prod.snd matchPair
  have left := (mem_filter.mp hq).2.2
  have right := (mem_filter.mp hq').2.2
  apply distinct
  congr 1
  change l.1=k.1 at matchP
  change q'=q at matchQ
  rw [matchP, matchQ] at right
  exact left.symm.trans right

def J (k : Fin 4) : ℕ := localHeight k+1

def even (k : Fin 4) : Bool := k.val%2==0

def increase (k : Fin 4) : ℕ := 4*(J k-trim k-refGap)

def startWeight (p q : ℕ) : ℕ := 4*(refGap-(cut p+cut q))+30

theorem gap_ge : ∀ k : Fin 4, refGap ≤ J k-trim k := by decide +kernel

theorem group_gap {k : Fin 4} {g : Group} (hg : g ∈ groups (even k)) {q : ℕ} (hq : q ∈ g.columns) :
    trim k+cut g.left+cut q ≤ J k := by
  have live := (mask_facts (group_fields hg hq).1).2.2.2.2.1
  have base := gap_ge k
  unfold refGap at *
  omega

theorem group_weight {k : Fin 4} {g : Group} (hg : g ∈ groups (even k)) {q : ℕ} (hq : q ∈ g.columns) :
    startWeight g.left q+increase k = 4*(J k-trim k-(cut g.left+cut q))+30 := by
  have live := (mask_facts (group_fields hg hq).1).2.2.2.2.1
  have base := gap_ge k
  unfold startWeight increase
  omega

#print axioms groups_disjoint
#print axioms group_weight

end OppermannP2.D8Pilot1968
