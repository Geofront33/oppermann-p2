module

public import LegendreP2.FullScoreCuts
public import LegendreP2.NestedMask

@[expose] public section

namespace LegendreP2.FullScore.Masks
open NestedGeometry
open scoped Classical
noncomputable section
abbrev passes (j : ℕ) (b : Bool) (xs : List ℕ) := rank CompletePrimes.score b xs≤j

private theorem top_le {Z : ℕ} {xs : List ℕ} (hc : ∀q∈xs,q≤Z) : top xs≤Z:=by
  by_cases h : xs=[] <;> simp only [top,h,ne_eq,not_true_eq_false,not_false_eq_true,dif_pos,dif_neg,Nat.zero_le]
  exact hc _ (List.head_mem h)

private theorem bot_le {Z : ℕ} {xs : List ℕ} (hc : ∀q∈xs,q≤Z) : bot xs≤Z:=by
  by_cases h : xs=[] <;> simp only [bot,h,ne_eq,not_true_eq_false,not_false_eq_true,dif_pos,dif_neg,Nat.zero_le]
  exact hc _ (List.getLast_mem h)

def upperOrder (Z : ℕ) (limit : α→ℝ) (c : β→List ℕ) :=
  comparison true true (Z+1) (fun i=>⌈limit i⌉₊) (fun j=>top (c j))

def lowerOrder (Z : ℕ) (h : α→List ℕ) (c : β→List ℕ) :=
  comparison true false (Z+1) (fun i=>top (h i)) (fun j=>bot (c j))

theorem upper_order (Z : ℕ) (limit : α→ℝ) (c : β→List ℕ) (i j) (hc : ∀q∈c j,q≤Z) :
    (upperOrder Z limit c).mask i j=if (top (c j):ℝ)<limit i then (1:ℂ) else 0:=by
  have sp:=top_le hc
  have h : min (top (c j)) (Z+1)<min ⌈limit i⌉₊ (Z+1) ↔ top (c j)<⌈limit i⌉₊:=by omega
  simp only [upperOrder,comparison,IntCut.mask,if_true,h,Nat.lt_ceil]

theorem lower_order (Z : ℕ) (h : α→List ℕ) (c : β→List ℕ) (i j) (hc : ∀q∈c j,q≤Z) :
    (lowerOrder Z h c).mask i j=if top (h i)<bot (c j) then (1:ℂ) else 0:=by
  have sp:=bot_le hc
  have e : min (top (h i)) (Z+1)<min (bot (c j)) (Z+1) ↔ top (h i)<bot (c j):=by omega
  simp only [lowerOrder,comparison,IntCut.mask,Bool.false_eq_true,if_false,e]

def frontTests (Z J : ℕ) (s : α→List ℕ) (c : β→List ℕ) (D : β→ℕ) (b bC : Bool) :=
  upperOrder Z (fun i=>(bot (s i):ℝ)) c ::
    levelCuts CompletePrimes.score J s (fun _=>[]) c D b bC bC

def fiveTests (Z J : ℕ) (s h : α→List ℕ) (c : β→List ℕ) (D : β→ℕ) (b bC bH : Bool)
    (limit : α→ℝ) :=
  upperOrder Z limit c::lowerOrder Z h c::levelCuts CompletePrimes.score J s h c D b bC bH

@[simp] theorem tests_cons (t : IntCut α β) (ts : List (IntCut α β)) (i j) :
    tests (t::ts) i j=t.mask i j*tests ts i j :=rfl

theorem mixed_exact (Z J : ℕ) (A : ℝ) (s h : α → List ℕ) (c : β → List ℕ) (D : β → ℕ)
    (b bC bH : Bool) (i : α) (j : β) (hD : D j≤J ∧ ∀q∈c j,q≤Z)
    (hC : after b (s i)=bC) (hH : after bC (c j)=bH)
    (row : MixedRow A (s i) (h i)) (col : A<(top (c j):ℝ))
    (nc : c j ≠ []) (ns : s i ≠ []) (nh : h i ≠ [])
    (os : (s i).Pairwise (· > ·)) (oc : (c j).Pairwise (· > ·)) (oh : (h i).Pairwise (· > ·))
    (sp : 0 < ((s i).prod:ℝ)) (pretest : A^3/((s i).prod:ℝ) ≤ bot (s i)) :
    tests (fiveTests Z J s h c D b bC bH (fun i => bot (s i))) i j -
      tests (fiveTests Z J s h c D b bC bH (fun i => A^3/((s i).prod:ℝ))) i j =
      (if Route A (assemble (s i) (c j) (h i)) ∧ (s i++c j++h i).Pairwise (· > ·) ∧
        passes (D j) b (s i++c j++h i) then 1 else 0 : ℂ) := by
  simp only [fiveTests,tests_cons,upper_order Z _ c i j hD.2,lower_order Z h c i j hD.2,
    levels_exact _ J s h c D b bC bH i j hD.1 hC hH,←sub_mul,←two_sided pretest]
  have he := mixed_route (A:=A) (assemble (s i) (c j) (h i)) nc nh
  simp only [assemble] at he ⊢
  simp only [he,ordered_three ns nc nh os oc oh,div_le_iff₀ sp,mul_comm (top (c j):ℝ),
    Nat.cast_lt,row,col,true_and,and_assoc,passes]
  split_ifs <;> simp_all <;> grind

private theorem crosses {s c : List ℕ} (ns : s≠[]) (nc : c≠[])
    (os : s.Pairwise (· > ·)) (oc : c.Pairwise (· > ·)) :
    (∀ x ∈ s, ∀ y ∈ c, y<x) ↔ top c < bot s := by
  rw [top,bot,dif_pos ns,dif_pos nc]
  constructor
  · intro h; exact h _ (List.getLast_mem ns) _ (List.head_mem nc)
  · intro h x hx y hy
    have os' : s.Pairwise (· ≥ ·) := os.imp fun hh => hh.le
    have oc' : c.Pairwise (· ≥ ·) := oc.imp fun hh => hh.le
    exact (oc'.rel_head hy).trans_lt (h.trans_le (os'.rel_getLast hx))

/-- Strict ordering of the full mixed list is equivalent to the two boundary
tests when all three blocks are nonempty. -/

theorem front_exact (Z J : ℕ) (A : ℝ) (s : α → List ℕ) (c : β → List ℕ) (D : β → ℕ)
    (b bC : Bool) (i : α) (j : β) (hD : D j≤J ∧ ∀q∈c j,q≤Z) (hC : after b (s i)=bC)
    (row : FrontRow A (s i)) (ns : s i ≠ []) (posS : ∀ p ∈ s i, 0<p)
    (posC : ∀ p ∈ c j, 1≤p) (os : (s i).Pairwise (· > ·)) (oc : (c j).Pairwise (· > ·)) :
    tests (frontTests Z J s c D b bC) i j =
      (if Route A (assemble (s i) (c j) []) ∧ (s i++c j).Pairwise (· > ·) ∧
        passes (D j) b (s i++c j) then 1 else 0 : ℂ) := by
  have hroute := ((front_route (c:=c j) posC).mp row).1
  have ho : (s i++c j).Pairwise (· > ·) ↔ top (c j) < bot (s i) := by
    by_cases hc : c j=[]
    · simpa [hc,os,top,bot,ns] using posS _ (List.getLast_mem ns)
    · rw [List.pairwise_append,← crosses ns hc os oc]
      simp [os,oc]
  have par:=levels_exact CompletePrimes.score J s (fun _=>[]) c D b bC (after bC (c j)) i j hD.1 hC rfl
  have same : tests (levelCuts CompletePrimes.score J s (fun _=>[]) c D b bC bC) i j =
      tests (levelCuts CompletePrimes.score J s (fun _=>[]) c D b bC (after bC (c j))) i j:= by
    simp only [tests,levelCuts,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,suffixCut,rank]
  rw [frontTests,tests_cons,upper_order _ _ _ _ _ hD.2,same,par]
  simp only [List.append_nil,Nat.cast_lt,ho,hroute,true_and,passes]
  split_ifs <;> simp_all <;> grind

theorem empty_exact (J : ℕ) (A : ℝ) (s h : α → List ℕ) (D : β → ℕ) (b bC : Bool)
    (i : α) (j : β) (hD : D j≤J) (hC : after b (s i)=bC) :
    (if Route A (assemble (s i) [] (h i)) ∧ (s i++h i).Pairwise (· > ·) then (1:ℂ) else 0) *
      tests (levelCuts CompletePrimes.score J s h (fun _ : β => []) D b bC bC) i j =
      (if Route A (assemble (s i) [] (h i)) ∧ (s i++h i).Pairwise (· > ·) ∧
        passes (D j) b (s i++h i) then 1 else 0 : ℂ) := by
  rw [levels_exact _ J s h (fun _ : β => []) D b bC bC i j hD hC rfl]
  simp only [List.append_nil,passes]
  split_ifs <;> simp_all <;> grind

end
end LegendreP2.FullScore.Masks
