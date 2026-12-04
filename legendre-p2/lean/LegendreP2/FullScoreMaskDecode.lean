module

public import LegendreP2.FullScoreMasks
public import LegendreP2.FullScoreConclusion

@[expose] public section

namespace LegendreP2.FullScore.Masks
open NestedGeometry ScoredSieve.Design NestedConclusion Real Finset Rosser
noncomputable section
open scoped Classical

def Axes.accepts {X : ℝ} {b : Bool} (w : Axes X b) {A : ℝ} (z : Routed A b) : Prop :=
  w.mark z.p ∧ (∀q∈z.xs,w.ordinary q) ∧ passes (w.level z.p) w.checked z.xs

private theorem pos_coords {A : ℝ} {b : Bool} (z : Routed A b) : 0<z.coords.1 ∧ 0<z.coords.2 := by
  have h := z.number_pos
  rw [← show z.coords.1*z.coords.2=z.number from z.modulus] at h
  constructor <;> by_contra! hn <;> simp [Nat.eq_zero_of_le_zero hn] at h

theorem routed_cell {X A : ℝ} {b : Bool} (w : Axes X b) (z : Routed A b) (acc : w.accepts z) :
    w.cell A z.slot z.coords.1 z.coords.2 := by
  have hh := z.readSlot
  have h₁ : (z.slot.row z.coords.1).1=z.pieces.pre := congrArg Prod.fst hh.1
  have h₂ : (z.slot.row z.coords.1).2=z.pieces.suf := congrArg Prod.snd hh.1
  have ⟨hp,hmid⟩ := z.readCol
  simp only [Axes.cell,Slot.data,assemble,h₁,h₂,hmid,hp,hh.2,true_and]
  have hm : b=true → z.p.Prime := by rintro rfl; exact z.mark.1
  have ord : (z.pieces.pre++z.pieces.mid++z.pieces.suf).Pairwise (· > ·) := z.pieces.join ▸ z.ord
  have rt : Route A (assemble z.pieces.pre z.pieces.mid z.pieces.suf) := by
    cases z with
    | mk xs p o pp mk v rt =>
      obtain ⟨s,c,h,rfl⟩ := v
      exact rt
  obtain ⟨mark,ps,supp⟩ := acc
  rw [z.pieces.join] at ps supp
  exact ⟨(pos_coords z).1,(pos_coords z).2,hm,mark,ps,ord,rt,supp⟩

private theorem row_join (k : Slot) (m : ℕ) : (k.row m).1++(k.row m).2=factors m := by
  cases k <;> simp only [Slot.row,List.append_nil,List.take_append_drop]

private theorem slot_of_view (k : Slot) (m : ℕ) (h : k.valid m) :
    (if (k.row m).2=[] then Slot.front else if (k.row m).1.length=1 then Slot.one else Slot.two)=k := by
  cases k with
  | front => simp [Slot.row]
  | one => obtain ⟨h1,hn⟩ := h; simp [hn,h1]
  | two => obtain ⟨h2,hn⟩ := h; simp [hn,h2]

private theorem col_div (b : Bool) {l : ℕ} (hl : 0<l) :
    markOf b l*(NestedGeometry.col b l).prod=l := by
  have hp : (factors l).prod=l := by simp [factors,Nat.prod_primeFactorsList hl.ne']
  cases b with
  | false => simpa [markOf,NestedGeometry.col] using hp
  | true =>
    cases e : factors l with
    | nil => simpa [markOf,NestedGeometry.col,e] using hp
    | cons q qs => simpa [markOf,NestedGeometry.col,e] using hp

private theorem col_prime (b : Bool) (q l : ℕ) (hq : q ∈ NestedGeometry.col b l) : q.Prime := by
  have hf : q ∈ factors l := by
    cases b with
    | false => exact hq
    | true =>
      change q ∈ (factors l).tail at hq
      exact List.mem_of_mem_tail hq
  exact Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hf)

theorem Axes.cell_iff {X A : ℝ} {b : Bool} (w : Axes X b) (k : Slot) (m l : ℕ) :
    w.cell A k m l ↔ ∃ z : Routed A b, w.accepts z ∧ z.coords=(m,l) ∧ z.slot=k := by
  constructor
  · rintro ⟨valid,hm,hl,pr,mark,ps,ord,rt,sup⟩
    let v := k.data b m l
    let p := markOf b l
    have pflag : if b then p.Prime ∧ ∀ q ∈ v.pre++v.mid++v.suf, q<p else p=1 := by
      cases b with
      | false => rfl
      | true => exact ⟨pr rfl,fun q hq => w.strict q p (ps q hq) mark rfl⟩
    have allprime : ∀ q ∈ v.pre++v.mid++v.suf, q.Prime := by
      intro q hq
      rcases List.mem_append.mp hq with h₁ | h₂
      · rcases List.mem_append.mp h₁ with a | c
        · have hh : q ∈ (k.row m).1++(k.row m).2 := List.mem_append_left _ a
          rw [row_join] at hh
          exact Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hh)
        · exact col_prime b _ l c
      · have hh : q ∈ (k.row m).1++(k.row m).2 := List.mem_append_right _ h₂
        rw [row_join] at hh
        exact Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hh)
    let z : Routed A b := ⟨_,p,ord,allprime,pflag,v,rt⟩
    have hrow : v.row=m := by
      have hh := congrArg List.prod (row_join k m)
      simpa [v,Slot.data,assemble,Pieces.row,factors,Nat.prod_primeFactorsList hm.ne'] using hh
    exact ⟨z,⟨mark,ps,sup⟩,Prod.ext hrow (col_div b hl),slot_of_view k m valid⟩
  · rintro ⟨z,acc,coord,rfl⟩
    have hm : z.coords.1=m := congrArg Prod.fst coord
    have hl : z.coords.2=l := congrArg Prod.snd coord
    rw [← hm,← hl]
    exact routed_cell w z acc

/-- Distinct named assignments cannot accept the same pair of dyadic
coordinates. The proof includes factorization and both threshold scans. -/
theorem Axes.disjoint_slots {X A : ℝ} {b : Bool} (w : Axes X b) {k k' : Slot} {m l : ℕ}
    (h : w.cell A k m l) (h' : w.cell A k' m l) : k=k' := by
  obtain ⟨z,_,coord,eq⟩ := (w.cell_iff ..).mp h
  obtain ⟨z',_,coord',eq'⟩ := (w.cell_iff ..).mp h'
  have same := coords_injective (coord.trans coord'.symm)
  exact eq.symm.trans ((congrArg Routed.slot same).trans eq')


end
end LegendreP2.FullScore.Masks
