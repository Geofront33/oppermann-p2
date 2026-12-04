module

public import LegendreP2.ScoredSieveSections

@[expose] public section

namespace LegendreP2.ScoredSieve.Model
open Lean Elab Command Meta

/-- Link a locally verified segment to the global score chain. The entry
word in its binary snapshot must coincide with the preceding proven word. -/
elab "joinScore " start:num "," stop:num : command => liftTermElabM do
  let prev:=Name.str (``at0).getPrefix s!"at{start.getNat}"
  let local_:=Name.str (Name.str (``at0).getPrefix s!"Block{start.getNat}") s!"at{stop.getNat}"
  let proof:=mkApp (mkConst local_) (mkConst prev)
  let ty←inferType proof
  addDecl (.thmDecl {name:=Name.str (``at0).getPrefix s!"at{stop.getNat}",type:=ty,value:=proof,levelParams:=[]})

end LegendreP2.ScoredSieve.Model
