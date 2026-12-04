module

public import LegendreP2.DyadicSmoothCertificate
public meta import LegendreP2.DyadicSmoothCertificate

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DyadicSmooth.Mesh

structure Entry where
  height : ℕ
  numerator : ℕ
  first : ℕ
  target : ℕ
  words : List ℕ

def Entry.config (r : Entry) : Config := ⟨r.height,(r.height*r.numerator:ℕ)/7200,r.first⟩
def Entry.data (r : Entry) (d s : ℕ) : ℚ :=
  (((r.words.getD d 0 >>> (40*s)) % (2^40) : ℕ) : ℚ)/10^10

def Entry.passes (r : Entry) :=
  let g := r.config
  checked g r.data && decide (r.data 6 0≤(r.target:ℚ)/10000 ∧ 0<g.h ∧ g.first≤24 ∧
    5≤g.t 0 ∧ 0<g.Y)

private def rounded (q : ℚ) : ℕ := ⌈q*10^10⌉₊

/-- The elaborator computes rational witnesses. `Entry.passes` rechecks every
cell with the exact recurrence, independently of how the witnesses were made. -/
private def computed (g : Config) : List ℕ := Id.run do
  let mut previous : Array ℕ := #[]
  let mut words := []
  for d in [:7] do
    let mut current := #[]
    let mut word := 0
    for s in [:145-24*d] do
      let y := g.y s
      let mut val := 0
      if 0<y then
        val := rounded (g.base s)
        if d≠0 && 20≤y && g.W≤(4/5)*y then
          let c := envelope (fun i => (previous[s+g.first+i]?.getD 0 : ℚ)/10^10)
          val := min val (rounded (weighted g c/y))
      current := current.push val
      word := word ||| (val <<< (40*s))
    previous := current
    words := word :: words
  return words.reverse

open Lean Meta Elab Term in
elab "densityRow%[" y:num "," b:num "," k:num "," goal:num "]" : term => do
  let row : Entry := ⟨y.getNat,b.getNat,k.getNat,goal.getNat,[]⟩
  let words ← mkListLit (mkConst ``Nat) ((computed row.config).map mkNatLit)
  return mkAppN (mkConst ``Entry.mk) #[mkNatLit row.height,mkNatLit row.numerator,
    mkNatLit row.first,mkNatLit row.target,words]

def row35 : List Entry := [densityRow%[35,78,14,250],densityRow%[35,90,12,450],
  densityRow%[35,96,11,560],densityRow%[35,103,10,720],densityRow%[35,105,10,760],
  densityRow%[35,120,9,1160],densityRow%[35,135,8,1660]]

def row50 : List Entry := [densityRow%[50,78,10,100],densityRow%[50,90,8,220],
  densityRow%[50,96,8,330],densityRow%[50,103,7,480],densityRow%[50,105,7,530],
  densityRow%[50,120,6,970],densityRow%[50,135,6,1550]]

def row100 : List Entry := [densityRow%[100,78,6,62],densityRow%[100,90,5,184],
  densityRow%[100,96,5,284],densityRow%[100,103,4,436],densityRow%[100,105,4,483],
  densityRow%[100,120,4,920],densityRow%[100,135,3,1480]]

end LegendreP2.DyadicSmooth.Mesh
