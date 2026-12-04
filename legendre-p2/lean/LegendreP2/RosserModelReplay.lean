module

public import LegendreP2.ProofNumeral
public meta import LegendreP2.ProofNumeral

public import LegendreP2.RosserModelBankInputs
public import LegendreP2.RosserVectorStage

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Rosser.Groups.ModelBank
open VectorWords FiniteSieve.SimdWords

def transition (v chan : ℕ) (w : Words) :=
  column (restoredPacket v) length v (peak v chan) (cutoff v) w (chan==0)

def replay (chan : ℕ) : ℕ→Option Words
  | 0=>some (seed chan)
  | v+1=> (replay chan v).bind (transition (v+1) chan)

def table (chan v : ℕ) := (replay chan v).getD ⟨0,0⟩

private theorem bind_step {x : Option Words} {f : Words→Option Words} {a b : Words} (h:x=some a) :
    x.bind f=some b ↔ f a=some b := by rw [h];rfl

theorem verified_link {chan v : ℕ} {a b : Words} (prior:replay chan v=some a)
    (next:transition (v+1) chan a=some b) : replay chan (v+1)=some b := (bind_step (f:=transition (v+1) chan) prior).mpr next

theorem prefix_valid {chan Z : ℕ} {w : Words} (run:replay chan Z=some w) {v : ℕ} (hv:v≤Z) :
    replay chan v=some (table chan v) := by
  have backwards : ∀n≤Z,(replay chan (Z-n)).isSome := by
    intro n;induction n with
    | zero=>intro _;simp [run]
    | succ n ih=>
      intro bound;have good:=ih (by omega)
      have eq:Z-n=Z-(n+1)+1:=by omega
      rw [eq,replay] at good
      cases e:replay chan (Z-(n+1)) with
      | none=>simp [e] at good
      | some y=>rfl
  have val:=(backwards (Z-v) (Nat.sub_le ..))
  rw [show Z-(Z-v)=v by omega] at val
  cases e:replay chan v with
  | none=>simp [e] at val
  | some u=>simp [table,e]

theorem next_valid {chan Z : ℕ} {w : Words} (run:replay chan Z=some w) {v : ℕ} (hv:v<Z) :
    transition (v+1) chan (table chan v)=some (table chan (v+1)) := by
  have h:=prefix_valid run (v:=v+1) (by omega)
  exact (bind_step (f:=transition (v+1) chan) (prefix_valid run hv.le)).mp h

open Lean Meta in
def wordsExpr (w : Words) := mkApp2 (mkConst ``Words.mk) (ProofNumeral.encode w.lower) (ProofNumeral.encode w.upper)

open Lean Elab Command Meta in
elab "rosserPilot " vStx:num chanStx:num : command => liftTermElabM do
  let v:=vStx.getNat
  let chan:=chanStx.getNat
  let some a:=replay chan (v-1) | throwError "invalid previous stage for channel {chan}, group {v}"
  let some b:=transition v chan a | throwError "invalid witness for channel {chan}, group {v}"
  let s←mkAppM ``Option.some #[wordsExpr b]
  let nm:=Name.str ``table s!"pilot{v}_{chan}"
  let ty←mkEq (mkApp3 (mkConst ``transition) (mkNatLit v) (mkNatLit chan) (wordsExpr a)) s
  addDecl (.thmDecl {name:=nm,type:=ty,value:=←mkEqRefl s,levelParams:=[]})

end LegendreP2.Rosser.Groups.ModelBank
