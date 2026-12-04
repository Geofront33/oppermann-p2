import LegendreP2.SimdStage

/-! Run the ordinary hard recurrence using one lane per even address. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.FiniteSieve.Packed (Pair)

set_option Elab.async false
attribute [local irreducible] step

def evenGroup (g : Group) : Group := {g with score := g.score/2}

def evenColumns (t : Table) : Table := ⟨fun i => t.pos (2*i),fun i => t.neg (2*i)⟩

private theorem scan_even (g : Group) (parity : 2∣g.score) (t : Table) (up : Bool) (i : ℕ) (j : ℕ) :
    scan Grid.Q (evenGroup g) (evenColumns t) up i j=scan Grid.Q g t up (2*i) j := by
  have scoreEq : 2*(g.score/2)=g.score := by omega
  induction j with
  | zero => cases up <;> rfl
  | succ j previous =>
    have address : 2*(i+(j+1)*(g.score/2))=2*i+(j+1)*g.score := by
      rw [Nat.mul_add,Nat.mul_left_comm 2,scoreEq]
    have read (u : Bool) : (evenColumns t).atSign u (i+(j+1)*(evenGroup g).score)=
        t.atSign u (2*i+(j+1)*g.score) := by
      cases u <;> simp only [Table.atSign,evenColumns,evenGroup,ite_true,ite_false,
        Bool.false_eq_true,address]
    simp only [scan,previous,read]
    rfl

private theorem best_even (g : Group) (parity : 2∣g.score) (t : Table) (up : Bool) {half top i : ℕ}
    (oddTop : top=2*half+1) (live : i≤half) :
    best Grid.Q half (evenGroup g) (evenColumns t) up i=best Grid.Q top g t up (2*i) := by
  have scoreEq : 2*(g.score/2)=g.score := by omega
  have topEq : top-2*i=2*(half-i)+1 := by omega
  have degree : (top-2*i)/g.score=(half-i)/(g.score/2) := by
    calc
      (top-2*i)/g.score = (2*(half-i)+1)/(2*(g.score/2)) := by rw [topEq,scoreEq]
      _ = ((2*(half-i)+1)/2)/(g.score/2) := (Nat.div_div_eq_div_mul ..).symm
      _ = (half-i)/(g.score/2) := by rw [show (2*(half-i)+1)/2=half-i by omega]
  by_cases empty : g.size=0
  · have halfEmpty : (evenGroup g).size=0 := empty
    simp only [best,halfEmpty,empty,ite_true]
    cases up <;> rfl
  · have halfEmpty : ¬(evenGroup g).size=0 := empty
    simp only [best,halfEmpty,empty,ite_false,degree]
    exact congrArg Prod.snd (scan_even g parity t up i _)

private theorem stepAt (Q top : ℕ) (g : Group) (t : Table) {i : ℕ} (live : i≤top) :
    (step Q top g t).pos i=best Q top g t true i ∧ (step Q top g t).neg i=best Q top g t false i := by
  have fits := Nat.lt_succ_of_le live
  simp only [step,Array.getElem?_eq_getElem,Array.size_ofFn,fits,Array.getElem_ofFn,
    Option.getD_some,and_self]

def evenHardStage (ops : Simd.Ops) (half : ℕ) (g : Group) (before : Pair) : Option Pair :=
  Simd.stage ops half (evenGroup g) before

theorem evenHardStage_agrees {ops : Simd.Ops} (correct : Simd.Correct ops)
    {g : Group} (parity : 2∣g.score) (positive : 0<g.score)
    {half top : ℕ} (oddTop : top=2*half+1)
    {t : Table} {before after : Pair} (known : Simd.Agrees ops half (evenColumns t) before)
    (checked : evenHardStage ops half g before=some after) :
    Simd.Agrees ops half (evenColumns (step Grid.Q top g t)) after := by
  have scale : 0<(evenGroup g).score := by
    change 0<g.score/2
    omega
  have stable := Simd.stage_agrees correct scale known checked
  intro i halfLive
  have fullLive : 2*i≤top := by omega
  obtain ⟨hp,hn⟩ := stepAt Grid.Q half (evenGroup g) (evenColumns t) halfLive
  obtain ⟨fp,fn⟩ := stepAt Grid.Q top g t fullLive
  obtain ⟨ep,en⟩ := stable i halfLive
  exact ⟨fp.trans ((best_even g parity t true oddTop halfLive).symm.trans (hp.symm.trans ep)),
    fn.trans ((best_even g parity t false oddTop halfLive).symm.trans (hn.symm.trans en))⟩

#print axioms evenHardStage_agrees

end OppermannP2.HalfTerminalQuadratic
