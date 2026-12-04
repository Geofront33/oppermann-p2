import OppermannP2.HalfTerminalQuadraticPackedStageProgram
import OppermannP2.HalfTerminalQuadraticPackedSuffixLocal

/-! Correctness of a packed transition restricted to the retained addresses. -/

namespace OppermannP2.HalfTerminalQuadratic

open LegendreP2 LegendreP2.FiniteSieve
open LegendreP2.Joint.Packed (bias)
open LegendreP2.Joint.Terminal.Machine (unitValue)
open PackedProgram (slot)

set_option Elab.async false
set_option maxRecDepth 16000

private def fillEven (outside lanes : ℕ → ℤ) (s : ℕ) : ℤ :=
  if 2 ∣ s ∧ s ≤ terminalHigh then lanes (s/2) else outside s

private theorem fillEven_lane (outside lanes : ℕ → ℤ) {i : ℕ} (live : 2*i ≤ terminalHigh) :
    fillEven outside lanes (2*i)=lanes i := by
  simp only [fillEven,ite_eq_left (show 2 ∣ 2*i ∧ 2*i ≤ terminalHigh from ⟨⟨i,rfl⟩,live⟩),
    show 2*i/2=i by omega]

private theorem fillEven_match {outside lanes : ℕ → ℤ} {offset : ℕ}
    (known : ∀ i, offset ≤ i → 2*i ≤ terminalHigh → lanes i=outside (2*i))
    {s : ℕ} (live : 2*offset ≤ s) : fillEven outside lanes s=outside s := by
  unfold fillEven
  split
  · rename_i even
    obtain ⟨i,rfl⟩ := even.1
    rw [show 2*i/2=i by omega]
    exact known i (by omega) even.2
  · rfl

theorem PackedProgram.markedSuffixValue {offset count i m level previousWeight : ℕ}
    {env : ℕ → ℕ → ℕ} {old : TerminalWords} {base updated : Table} {g : Group}
    (top : 2*(offset+count)=terminalHigh+1) (live : i < count)
    (parity : 2 ∣ g.score) (rebate : 944 ≤ g.score)
    (hard : ∀ j, offset ≤ j → j < offset+count →
      (env 2 j:ℤ)=old.hard.pos (2*j) ∧ -(env 3 j:ℤ)=old.hard.neg (2*j))
    (saved : ∀ m < 4, ∀ j, offset ≤ j → j < offset+count → ∀ up,
      (env (slot m up) j:ℤ)-bias=old.marks m (2*j) up)
    (baseRead : ∀ j, offset ≤ j → j < offset+count → (env 0 j:ℤ)=base.pos (2*j))
    (updatedRead : ∀ j, offset ≤ j → j < offset+count →
      (env 12 j:ℤ)=updated.pos (2*j) ∧ -(env 13 j:ℤ)=updated.neg (2*j))
    (correction : ∀ j < 5, ∀ k < offset+count,
      (env (14+j) k:ℤ)=addterm Grid.Q g (env 2 k) (j+1))
    (zero : ∀ j, env 19 j=0)
    (channel : m < 4) (active : (m+1)*g.score ≤ 2*(offset+i)) (initial up : Bool) :
    unitValue env (offset+count) (offset+i)
        (PackedProgram.markedColumn (offset+count) g initial up level previousWeight m) =
      nextMark (fun j s sign => old.compactOffers base updated initial sign Grid.Q level previousWeight s j g)
        updated m (2*(offset+i)) up := by
  let oldFill : TerminalWords :=
    ⟨⟨fillEven old.hard.pos (fun j => env 2 j),fillEven old.hard.neg (fun j => -(env 3 j:ℤ))⟩,
      fun m s sign => if m < 4 then fillEven (fun s => old.marks m s sign)
        (fun j => (env (slot m sign) j:ℤ)-bias) s else old.marks m s sign⟩
  let baseFill : Table := ⟨fillEven base.pos (fun j => env 0 j),base.neg⟩
  let updatedFill : Table :=
    ⟨fillEven updated.pos (fun j => env 12 j),fillEven updated.neg (fun j => -(env 13 j:ℤ))⟩
  have reads : PackedProgram.StageReads env (offset+count) g oldFill baseFill updatedFill := by
    constructor
    · constructor
      · intro j bound
        exact ⟨(fillEven_lane old.hard.pos (fun k => env 2 k) (i:=j) (by omega)).symm,
          (fillEven_lane old.hard.neg (fun k => -(env 3 k:ℤ)) (i:=j) (by omega)).symm⟩
      · intro m active j bound sign
        simp only [oldFill,ite_eq_left active,fillEven_lane _ _ (show 2*j ≤ terminalHigh by omega)]
    · intro j bound
      exact (fillEven_lane base.pos (fun k => env 0 k) (i:=j) (by omega)).symm
    · intro j bound
      exact ⟨(fillEven_lane updated.pos (fun k => env 12 k) (i:=j) (by omega)).symm,
        (fillEven_lane updated.neg (fun k => -(env 13 k:ℤ)) (i:=j) (by omega)).symm⟩
    · intro j active k bound
      change (env (14+j) k:ℤ)=addterm Grid.Q g (fillEven old.hard.pos (fun v => env 2 v) (2*k)) (j+1)
      rw [fillEven_lane _ _ (i:=k) (by omega)]
      exact correction j active k bound
    · exact zero
  have oldMatch : WordsMatchFrom (2*offset) oldFill old := by
    constructor
    · intro s keep
      exact ⟨fillEven_match (fun j first last => (hard j first (by omega)).1) keep,
        fillEven_match (fun j first last => (hard j first (by omega)).2) keep⟩
    · intro s keep m sign
      change (if m < 4 then fillEven _ _ s else _) = _
      split
      · rename_i valid
        exact fillEven_match (fun j first last => saved m valid j first (by omega) sign) keep
      · rfl
  have baseMatch : TableMatchesFrom (2*offset) baseFill base := by
    intro s keep
    exact ⟨fillEven_match (fun j first last => baseRead j first (by omega)) keep,rfl⟩
  have updatedMatch : TableMatchesFrom (2*offset) updatedFill updated := by
    intro s keep
    exact ⟨fillEven_match (fun j first last => (updatedRead j first (by omega)).1) keep,
      fillEven_match (fun j first last => (updatedRead j first (by omega)).2) keep⟩
  have even : 2*(g.score/2)=g.score := by omega
  have width : 2*((m+1)*(g.score/2))=(m+1)*g.score := by rw [Nat.mul_left_comm 2,even]
  rw [PackedProgram.markedColumn,unitValue,
    ite_eq_right (by omega : ¬offset+i < (m+1)*(g.score/2))]
  exact (PackedProgram.marked_at reads top (by omega) parity rebate channel initial up).trans
    (compactMark_matches oldMatch baseMatch updatedMatch (s:=2*(offset+i)) (by omega) initial up Grid.Q level previousWeight m g)

#print axioms PackedProgram.markedSuffixValue

end OppermannP2.HalfTerminalQuadratic
