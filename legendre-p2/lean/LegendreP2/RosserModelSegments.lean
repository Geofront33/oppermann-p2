module

public import LegendreP2.RosserModelReplay

@[expose] public section

namespace LegendreP2.Rosser.Groups.ModelBank
open VectorWords

/-- The width and all stage inputs belong to the calling certificate.
A later group can continue a word already certified at its starting score. -/
structure Parameters where
  levels : ℕ
  packet : ℕ→Packet
  peak : ℕ→ℕ→ℕ
  cutoff : ℕ→ℕ

def Parameters.advance (s : Parameters) (v chan : ℕ) (w : Words) :=
  column (s.packet v) s.levels v (s.peak v chan) (s.cutoff v) w (chan==0)

def segment (s : Parameters) (chan start : ℕ) (initial : Words) : ℕ→Option Words
  | 0=>some initial
  | n+1=>(segment s chan start initial n).bind (s.advance (start+n+1) chan)

private theorem bind_known {x : Option Words} {f : Words→Option Words} {a b : Words} (h:x=some a) :
    x.bind f=some b ↔ f a=some b := by rw [h];rfl

theorem segment_link {s : Parameters} {chan start n : ℕ} {initial a b : Words}
    (h:segment s chan start initial n=some a) (one:s.advance (start+n+1) chan a=some b) :
    segment s chan start initial (n+1)=some b := (bind_known (f:=s.advance (start+n+1) chan) h).mpr one

/-- Splitting at any score is exact, including both empty segments. -/
theorem segment_append (s : Parameters) (chan start : ℕ) (initial : Words) (a b : ℕ) :
    segment s chan start initial (a+b)=
      (segment s chan start initial a).bind (fun w=>segment s chan (start+a) w b) := by
  induction b with
  | zero=>simp [segment]
  | succ b ih=>
    change ((segment s chan start initial (a+b)).bind (s.advance (start+(a+b)+1) chan)) =
      (segment s chan start initial a).bind (fun w=>(segment s chan (start+a) w b).bind (s.advance (start+a+b+1) chan))
    rw [ih,Option.bind_assoc,Nat.add_assoc start a b]

/- Produce a compact proof of a finite segment. Arithmetic inputs and both
endpoints are checked by the kernel after witnesses have been selected. -/
open Lean Meta Elab Term in
def certifySegment (ns : Name) (spec : Parameters) (specExpr : Expr) (chan start count : ℕ)
    (initial : Words) : TermElabM (Words×Expr) := do
  let init:=wordsExpr initial
  let k:=mkNatLit chan
  let a:=mkNatLit start
  let someTerm (w : Expr):=mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Words) w
  let mut word:=initial
  let mut old:=init
  let mut proof←mkEqRefl (someTerm init)
  for n in [:count] do
    let v:=start+n+1
    let some out:=spec.advance v chan word | throwError "invalid Rosser step for channel {chan}, score {v}"
    let e:=wordsExpr out
    let terminal:=someTerm e
    let value:=mkAppN (mkConst ``segment_link) #[specExpr,k,a,mkNatLit n,init,old,e,proof,←mkEqRefl terminal]
    let ty←mkEq (mkAppN (mkConst ``segment) #[specExpr,k,a,init,mkNatLit (n+1)]) terminal
    let name:=Name.str ns s!"at{v}"
    addDecl (.thmDecl {name,type:=ty,value,levelParams:=[]})
    word:=out;old:=e;proof:=mkConst name
  return (word,proof)

end LegendreP2.Rosser.Groups.ModelBank
