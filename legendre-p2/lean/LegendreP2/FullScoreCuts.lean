module

public import LegendreP2.FullScoreSupport
public import LegendreP2.NestedReadout

@[expose] public section

namespace LegendreP2.FullScore
open NestedGeometry
noncomputable section
open scoped Classical

private theorem addRank_max (a h k : ℕ) : addRank a (max h k)=max (addRank a h) (addRank a k):=by
  simp only [addRank];split_ifs <;> omega

private theorem addRank_comp (a b h : ℕ) : addRank a (addRank b h)=addRank (a+b) h:=by
  unfold addRank;split_ifs <;> omega

def scoreSum (score : ℕ→ℕ) (xs : List ℕ) := (xs.map score).sum

theorem rank_append (f : ℕ→ℕ) (b : Bool) (s c : List ℕ) :
    rank f b (s++c)=max (rank f b s) (addRank (scoreSum f s) (rank f (after b s) c)):=by
  induction s generalizing b with
  | nil=>simp [scoreSum,rank,after,addRank]
  | cons p s ih=>
    simp only [List.cons_append,rank,ih,addRank_max,←max_assoc,addRank_comp,scoreSum,List.map_cons,List.sum_cons,after]

theorem rank_three (f : ℕ→ℕ) (b : Bool) (s c h : List ℕ) (j : ℕ) :
    rank f b (s++c++h)≤j ↔
    rank f b s≤j ∧ addRank (scoreSum f s) (rank f (after b s) c)≤j ∧
      addRank (scoreSum f s) (rank f (after (after b s) c) h) ≤ j-scoreSum f c :=by
  rw [rank_append,rank_append,after_append]
  simp only [scoreSum,List.map_append,List.sum_append,max_le_iff]
  unfold addRank
  split_ifs <;> omega

/-- A geometrical ordering comparison or a level comparison, with explicitly
bounded integer coordinates for the sharp cyclic Fourier decomposition.
The orientation flag allows either axis to be the left endpoint. -/
structure IntCut (α β : Type*) where
  order : Bool
  flipped : Bool
  left : α→ℕ
  right : β→ℕ
  bound : ℕ
  left_le : ∀i,left i≤bound
  right_le : ∀j,right j≤bound

def IntCut.mask (c : IntCut α β) (i : α) (j : β) : ℂ :=
  if (if c.flipped then c.right j<c.left i else c.left i<c.right j) then 1 else 0

def tests (cs : List (IntCut α β)) (i : α) (j : β) : ℂ :=
  (cs.map (fun c=>c.mask i j)).prod

def comparison (ord flip : Bool) (B : ℕ) (l : α→ℕ) (r : β→ℕ) : IntCut α β :=
  ⟨ord,flip,fun i=>min (l i) B,fun j=>min (r j) B,B,fun _=>min_le_right ..,fun _=>min_le_right ..⟩

private theorem clipped_lt {l r B : ℕ} (h : l<B ∨ r≤B) : min l B<min r B ↔ l<r:=by omega

def prefixCut (f : ℕ→ℕ) (J : ℕ) (s : α→List ℕ) (j : β→ℕ) (b : Bool) :=
  comparison false false (J+2) (fun i=>rank f b (s i)) (fun v=>min J (j v)+1)

def middleCut (f : ℕ→ℕ) (J : ℕ) (s : α→List ℕ) (c : β→List ℕ) (j : β→ℕ) (b : Bool) :=
  comparison false false (J+2) (fun i=>min (scoreSum f (s i)) (J+1)) (fun v=>
    let r:=rank f b (c v)
    if r=0 then J+2 else if r≤min J (j v) then min J (j v)-r+1 else 0)

def suffixCut (f : ℕ→ℕ) (J : ℕ) (s h : α→List ℕ) (c : β→List ℕ) (j : β→ℕ) (b : Bool) :=
  comparison false false (J+2) (fun i=>addRank (scoreSum f (s i)) (rank f b (h i)))
    (fun v=>min J (j v)-scoreSum f (c v)+1)

def levelCuts (f : ℕ→ℕ) (J : ℕ) (s h : α→List ℕ) (c : β→List ℕ) (j : β→ℕ) (b bC bH : Bool) :=
  [prefixCut f J s j b,middleCut f J s c j bC,suffixCut f J s h c j bH]

theorem prefix_exact (f : ℕ→ℕ) (J : ℕ) (s : α→List ℕ) (j : β→ℕ) (b : Bool) (i v) (hj : j v≤J) :
    (prefixCut f J s j b).mask i v = if rank f b (s i)≤j v then (1:ℂ) else 0:=by
  simp only [prefixCut,comparison,IntCut.mask,Bool.false_eq_true,if_false,min_eq_right hj]
  split_ifs <;> first |rfl|omega

theorem levels_exact (f : ℕ→ℕ) (J : ℕ) (s h : α→List ℕ) (c : β→List ℕ)
    (j : β→ℕ) (b bC bH : Bool) (i v) (hj : j v≤J) (hC : after b (s i)=bC)
    (hH : after bC (c v)=bH) :
    tests (levelCuts f J s h c j b bC bH) i v =
      if rank f b (s i++c v++h i)≤j v then (1:ℂ) else 0:=by
  have mid : (middleCut f J s c j bC).mask i v=
      if addRank (scoreSum f (s i)) (rank f bC (c v))≤j v then (1:ℂ) else 0 := by
    simp only [middleCut,comparison,IntCut.mask,Bool.false_eq_true,if_false,min_eq_right hj,addRank]
    split_ifs <;> first |rfl|omega
  have suf : (suffixCut f J s h c j bH).mask i v =
      if addRank (scoreSum f (s i)) (rank f bH (h i))≤j v-scoreSum f (c v) then (1:ℂ) else 0 :=by
    simp only [suffixCut,comparison,IntCut.mask,Bool.false_eq_true,if_false,min_eq_right hj]
    split_ifs <;> first |rfl|omega
  simp only [levelCuts,tests,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [prefix_exact _ _ _ _ _ _ _ hj,mid,suf]
  simp only [rank_three,hC,hH]
  split_ifs <;> simp_all

end
end LegendreP2.FullScore
