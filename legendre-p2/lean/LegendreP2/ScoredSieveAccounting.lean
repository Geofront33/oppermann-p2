module

public import LegendreP2.ScoredSieveMain
public import LegendreP2.ScoredSieveSections

@[expose] public section

namespace LegendreP2.ScoredSieve.Model
open Rosser.Groups Rosser.Groups.VectorWords Design

def boundAt (bounds k : ℕ) := (bounds >>> (64*k)) &&& (2^64-1)

def markOK (lo hi word bounds k : ℕ) :=
  maxOK word ((lo-1)*raw (right k)/U) (hi*raw (left k)/U) (boundAt bounds k)

def totalsOK (lo hi minus bounds target : ℕ) (w : Words) :=
  decide (hi≤8192 ∧ minus≤Q ∧ net minus (boundAt bounds)=target ∧ 630*Q<100000*target) &&
    maxOK w.lower ((lo-1)*Gnum/U) (hi*Gnum/U) minus

/-- The complete list of directed integer comparisons yields a physical
main-term inequality for an arbitrary square index in this slab. -/
theorem main_from_quote (lo hi minus bounds target : ℕ) (w : Words)
    (total : totalsOK lo hi minus bounds target w=true)
    (marks : (List.range 1024).all (markOK lo hi w.upper bounds)=true)
    (done_ : run hi=some w) {C : ℝ} (hd : Cutpoints.Dusart56 C) (bt : DusartReduction.ButheTheta2)
    (theta : DyadicPrimeMass.Theta4) {n : ℕ} (hL : 2500≤NestedConclusion.L n) (enc : enclosing n lo hi) :
    0.0063<main n hi := by
  simp only [totalsOK,Bool.and_eq_true,decide_eq_true_eq] at total
  obtain ⟨⟨cap,ok,eq,pos⟩,base⟩:=total
  apply main_gt_of_maxima hd bt theta hL enc done_ cap ok base
  · intro k hk
    exact List.all_eq_true.mp marks k (List.mem_range.mpr hk)
  · rwa [eq]

end LegendreP2.ScoredSieve.Model
