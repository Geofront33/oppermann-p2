module

public import LegendreP2.ScoredSieveSelection

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.ScoredSieve.Design

def SlabClaim (lo hi : ℕ) : Prop := ∀{C : ℝ},Cutpoints.Dusart56 C →
  DusartReduction.ButheTheta2 → DyadicPrimeMass.Theta4 →
  ∀{n : ℕ}, 2500≤NestedConclusion.L n → enclosing n lo hi → 0.0063<main n hi

namespace Slabs
open Lean Elab Term NestedConclusion Rosser.Groups

elab "scoreSlabEndpoints% " text:term : term => do
  let .lit (.strVal src)←elabTerm text (some (mkConst ``String)) | throwError "expected score slab table"
  let mut rows : Array (ℕ×ℕ×ℕ):=#[]
  for line in src.trimAscii.toString.splitOn "\n" do
    let some [a,b,c]:=(line.splitOn " ").mapM String.toNat? | throwError "invalid slab row"
    rows:=rows.push (a,b,c)
  unless rows.size=240 do throwError "expected 240 slabs"
  return toExpr rows

def rows : Array (ℕ×ℕ×ℕ) := scoreSlabEndpoints% (include_str ".."/"dyadic-data"/"scored-sieve-slabs.rows")
def lo (i : ℕ) := (rows[i]?.getD (0,0,0)).1
def hi (i : ℕ) := (rows[i]?.getD (0,0,0)).2.1
def proposedNet (i : ℕ) := (rows[i]?.getD (0,0,0)).2.2

private theorem start : lo 0=1788 := by decide +kernel
private theorem stop : hi 239=6369 := by decide +kernel
private theorem adjacent : ∀i:Fin 239,hi i+1=lo (i.val+1) := by decide +kernel

/-- Every integer cutoff in the range of the physical logarithmic parameter
lies in at least one of the 240 inclusive discrete slabs. -/
theorem covers {t : ℕ} (start' : 1788≤t) (stop' : t≤6369) :
    ∃i<240,lo i≤t ∧ t≤hi i := by
  have go (a : ℕ) (endp : a<240) (hit : t≤hi a) : ∃i≤a,lo i≤t ∧ t≤hi i := by
    induction a with
    | zero=>exact ⟨0,le_rfl,start ▸ start',hit⟩
    | succ a ih=>
      by_cases cut : t≤hi a
      · obtain ⟨i,h,b⟩:=ih (by omega) cut
        exact ⟨i,by omega,b⟩
      · have adjacent' := adjacent ⟨a,by omega⟩
        exact ⟨a+1,le_rfl,adjacent' ▸ Nat.lt_of_not_ge cut,hit⟩
  obtain ⟨i,le,h⟩:=go 239 (by decide) (stop ▸ stop')
  exact ⟨i,by omega,h⟩

theorem all_of_claims (claims : ∀i<240,SlabClaim (lo i) (hi i)) {C : ℝ}
    (hd : Cutpoints.Dusart56 C) (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4)
    {n : ℕ} (bot : 2500≤L n) (top : L n≤8900) :
    ∃i<240,enclosing n (lo i) (hi i) ∧ 0.0063<main n (hi i) := by
  have h:=capIndex_bounds bot top
  obtain ⟨i,idx,l,r⟩:=covers h.1 h.2
  have enc:=enclosing_of_cap (by linarith only [bot]) l r
  exact ⟨i,idx,enc,claims i idx hd bt theta bot enc⟩

/-- A positive normalized main term for every physical height in the closed
logarithmic band, using certified claims on its 240 numerical slabs. -/
theorem main_of_claims (claims : ∀i<240,SlabClaim (lo i) (hi i)) {C : ℝ}
    (hd : Cutpoints.Dusart56 C) (bt : DusartReduction.ButheTheta2) (theta : DyadicPrimeMass.Theta4)
    {n : ℕ} (bot : 2500≤L n) (top : L n≤8900) : ∃cap,(z n)^4≤(2:ℝ)^cap ∧ 0.0063<main n cap := by
  obtain ⟨i,_,enc,h⟩:=all_of_claims claims hd bt theta bot top
  exact ⟨hi i,prime_cap enc,h⟩

end Slabs
end LegendreP2.ScoredSieve.Design
