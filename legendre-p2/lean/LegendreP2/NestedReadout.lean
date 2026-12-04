module

public import LegendreP2.NestedRoute
public import Mathlib.Data.Nat.Factors

@[expose] public section

namespace LegendreP2.NestedGeometry

noncomputable section
open scoped Classical

def factors (m : ℕ) : List ℕ := m.primeFactorsList.reverse

/-- A descending prime list is recovered from its ordinary integer product. -/
theorem factors_prod {xs : List ℕ} (ord : xs.Pairwise (· > ·)) (pr : ∀ q ∈ xs, Nat.Prime q) :
    factors xs.prod = xs := by
  have h := Nat.primeFactorsList_unique (l:=xs.reverse) (n:=xs.prod) (by simp) (by simpa using pr)
  have os : xs.reverse.Pairwise (· ≤ ·) := by
    rw [List.pairwise_reverse]
    exact ord.imp fun hh => hh.le
  have eq := h.eq_of_pairwise' os (Nat.primeFactorsList_sorted _).pairwise
  simpa [factors] using congrArg List.reverse eq.symm

/-- Reading the largest one or two factors of m and retaining the remaining
suffix gives exactly the geometric row decomposition. -/
theorem read_row {xs : List ℕ} (v : Pieces xs) (ord : xs.Pairwise (· > ·))
    (pr : ∀ p ∈ xs, Nat.Prime p) :
    (factors v.row).take v.pre.length=v.pre ∧ (factors v.row).drop v.pre.length=v.suf := by
  have o : (v.pre++v.suf).Pairwise (· > ·) := by
    have hj := ord
    rw [v.join,List.pairwise_append,List.pairwise_append] at hj
    refine List.pairwise_append.mpr ⟨hj.1.1,hj.2.1,?_⟩
    exact fun p hp q hq => hj.2.2 p (List.mem_append_left _ hp) q hq
  have p : ∀ z ∈ v.pre++v.suf, Nat.Prime z := by
    intro z hz
    apply pr
    rcases List.mem_append.mp hz with h | h <;> rw [v.join] <;> simp [h]
  have hf := factors_prod o p
  rw [List.prod_append] at hf
  change factors v.row=_ at hf
  rw [hf]
  exact ⟨List.take_left,List.drop_left⟩

theorem read_unmarked {xs : List ℕ} (v : Pieces xs) (ord : xs.Pairwise (· > ·))
    (pr : ∀ p ∈ xs, Nat.Prime p) : factors v.mid.prod=v.mid := by
  have hj := ord
  rw [v.join,List.pairwise_append,List.pairwise_append] at hj
  exact factors_prod hj.1.2.1 (fun _ hm => pr _ (by rw [v.join]; simp [hm]))

/-- For a marked column the largest factor of l is precisely the mark.
The middle may be empty. -/
theorem read_marked {xs : List ℕ} (v : Pieces xs) (ord : xs.Pairwise (· > ·))
    (pr : ∀ q ∈ xs, Nat.Prime q) {p : ℕ} (pp : p.Prime) (large : ∀ q ∈ xs, q<p) :
    factors (p*v.mid.prod)=p::v.mid := by
  have hj := ord
  rw [v.join,List.pairwise_append,List.pairwise_append] at hj
  have o : (p::v.mid).Pairwise (· > ·) := List.pairwise_cons.mpr
    ⟨fun q hq => large q (by rw [v.join]; simp [hq]),hj.1.2.1⟩
  exact factors_prod o (fun q hq => by
    rcases List.mem_cons.mp hq with rfl | h
    · exact pp
    · exact pr _ (by rw [v.join]; simp [h]))

def top (xs : List ℕ) : ℕ := if h : xs ≠ [] then xs.head h else 0
def bot (xs : List ℕ) : ℕ := if h : xs ≠ [] then xs.getLast h else 0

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
theorem ordered_three {s c h : List ℕ} (ns : s ≠ []) (nc : c ≠ []) (nh : h ≠ [])
    (os : s.Pairwise (· > ·)) (oc : c.Pairwise (· > ·)) (oh : h.Pairwise (· > ·)) :
    (s++c++h).Pairwise (· > ·) ↔ top c<bot s ∧ top h<bot c := by
  rw [← crosses ns nc os oc,← crosses nc nh oc oh,List.pairwise_append,List.pairwise_append]
  constructor
  · intro hx
    exact ⟨hx.1.2.2,fun x hx' y hy => hx.2.2 x (List.mem_append_right _ hx') y hy⟩
  · rintro ⟨sc,ch⟩
    refine ⟨⟨os,oc,sc⟩,oh,?_⟩
    intro x hxc y hy
    rcases List.mem_append.mp hxc with hx | hx
    · have cm := List.head_mem nc
      exact (ch _ cm y hy).trans (sc x hx _ cm)
    · exact ch x hx y hy

/-- Local row tests for the mixed selection, including the shortest suffix. -/
structure MixedRow (A : ℝ) (s h : List ℕ) : Prop where
  count : s.length=1 ∨ s.length=2
  before : (s.prod:ℝ) < A^3
  large : A^2 < (s.prod:ℝ)
  suffixGuard : ∃ (r : ℕ) (z : List ℕ), h=r::z ∧ (s.prod:ℝ)*z.prod < A^3 ∧
    A^3 ≤ (s.prod:ℝ)*z.prod*r

theorem mixed_route {xs : List ℕ} {A : ℝ} (v : Pieces xs) (nc : v.mid ≠ []) (nh : v.suf ≠ []) :
    Route A v ↔ MixedRow A v.pre v.suf ∧ A<(top v.mid:ℝ) ∧ A^3 ≤ (v.pre.prod:ℝ)*top v.mid := by
  obtain ⟨a,as,hc⟩ := List.exists_cons_of_ne_nil nc
  have htop : top v.mid=a := by simp [top,hc]
  rw [htop]
  constructor
  · intro rt
    cases rt with
    | small _ _ _ z => exact (nh z).elim
    | front _ _ _ z => exact (nh z).elim
    | ends q r t z rest suf count before crossed large prev next =>
      have hq : a=q := (List.cons.inj (by simpa only [hc,List.cons_append] using rest)).1
      subst q
      exact ⟨⟨count,before,large.2,r,z,suf,prev,next⟩,large.1,crossed⟩
  · rintro ⟨row,aq,crossed⟩
    obtain ⟨r,z,hsuf,prev,next⟩ := row.suffixGuard
    exact .ends a r (as++v.suf) z (by simp [hc]) hsuf row.count row.before crossed
      ⟨aq,row.large⟩ prev next

def assemble (s c h : List ℕ) : Pieces (s++c++h) := ⟨s,c,h,rfl⟩

/-- For actual local lists, the two five-cut masks test exactly whether the
ordered prime list admits this Rosser assignment, including the choice of
the prefix and the shortest suffix. All hypotheses left at this point are
one-axis tests or their fixed parity flags. -/
theorem mixed_mask_exact (A : ℝ) (s h : α → List ℕ) (c : β → List ℕ) (D : β → ℝ)
    (b bC bH : Bool) (i : α) (j : β) (hD : 0 < D j)
    (hC : after b (s i)=bC) (hH : after bC (c j)=bH)
    (row : MixedRow A (s i) (h i)) (col : A<(top (c j):ℝ))
    (nc : c j ≠ []) (ns : s i ≠ []) (nh : h i ≠ [])
    (os : (s i).Pairwise (· > ·)) (oc : (c j).Pairwise (· > ·)) (oh : (h i).Pairwise (· > ·))
    (sp : 0 < ((s i).prod:ℝ)) (pretest : A^3/((s i).prod:ℝ) ≤ bot (s i)) :
    Comparison.masks (fiveCuts s h c D b bC bH (fun i => bot (s i)) (fun i => top (h i))
      (fun j => top (c j)) (fun j => bot (c j))) i j -
      Comparison.masks (fiveCuts s h c D b bC bH (fun i => A^3/((s i).prod:ℝ))
      (fun i => top (h i)) (fun j => top (c j)) (fun j => bot (c j))) i j =
      (if Route A (assemble (s i) (c j) (h i)) ∧ (s i++c j++h i).Pairwise (· > ·) ∧
        supported (D j) 1 b (s i++c j++h i) then 1 else 0 : ℂ) := by
  rw [fiveCuts_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD hC hH pretest]
  have he := mixed_route (A:=A) (assemble (s i) (c j) (h i)) nc nh
  simp only [assemble] at he ⊢
  simp only [he,ordered_three ns nc nh os oc oh,div_le_iff₀ sp,mul_comm (top (c j):ℝ)]
  simp only [Nat.cast_lt,row,col,true_and,and_assoc]

/-- Acceptance of a threshold-crossing full prefix, decided on the row. -/
def FrontRow (A : ℝ) (s : List ℕ) : Prop :=
  ∃ (pre : List ℕ) (q : ℕ), s=pre++[q] ∧ (pre.prod:ℝ)<A^3 ∧ A^3≤(pre.prod:ℝ)*q ∧
    ((q:ℝ) ≤ A ∨ (pre.prod:ℝ) ≤ A^2)

theorem front_route {s c : List ℕ} {A : ℝ} (pos : ∀ p ∈ c, 1≤p) :
    FrontRow A s ↔ Route A (assemble s c []) ∧ A^3 ≤ (s.prod:ℝ) := by
  constructor
  · rintro ⟨pre,q,h,bef,hit,stop⟩
    exact ⟨.front pre q h rfl bef hit stop,by simpa [h] using hit⟩
  · rintro ⟨route,hit⟩
    cases route with
    | small h _ _ _ =>
      have hc : (1:ℝ) ≤ c.prod := by exact_mod_cast prod_pos pos
      simp only [List.append_nil,List.prod_append,Nat.cast_mul] at h
      nlinarith only [h,hit,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg s.prod)]
    | front s q h _ bef over' stop => exact ⟨s,q,h,bef,over',stop⟩
    | ends _ _ _ _ _ h => cases h

theorem small_route {s : List ℕ} {A : ℝ} (small : (s.prod:ℝ)<A^3) :
    Route A (assemble s [] []) := by
  exact .small (by simpa using small) (by simp [assemble]) rfl rfl

/-- Full-prefix terms need exactly one boundary comparison and two Rosser
levels. Empty middle factors are included without doubling these terms. -/
def frontCuts (s : α → List ℕ) (c : β → List ℕ) (D : β → ℝ) (b bC : Bool) :
    List (Comparison.Cut α β) := [
  linearCut (fun i => -(bot (s i):ℝ)) (fun _ => 1) (fun j => -(top (c j):ℝ)) (fun _ => zero_le_one),
  linearCut (fun i => height 1 b (s i)) (fun _ => 1) D (fun _ => zero_le_one),
  linearCut (fun i => (s i).prod) (fun j => height 1 bC (c j)) D (fun _ => Nat.cast_nonneg _)]

theorem frontCuts_length (s : α → List ℕ) (c : β → List ℕ) (D : β → ℝ) (b bC : Bool) :
    (frontCuts s c D b bC).length=3 := rfl

theorem front_mask_exact (A : ℝ) (s : α → List ℕ) (c : β → List ℕ) (D : β → ℝ)
    (b bC : Bool) (i : α) (j : β) (hD : 0<D j) (hC : after b (s i)=bC)
    (row : FrontRow A (s i)) (ns : s i ≠ []) (posS : ∀ p ∈ s i, 0<p)
    (posC : ∀ p ∈ c j, 1≤p) (os : (s i).Pairwise (· > ·)) (oc : (c j).Pairwise (· > ·)) :
    Comparison.masks (frontCuts s c D b bC) i j =
      (if Route A (assemble (s i) (c j) []) ∧ (s i++c j).Pairwise (· > ·) ∧
        supported (D j) 1 b (s i++c j) then 1 else 0 : ℂ) := by
  have hroute := ((front_route (c:=c j) posC).mp row).1
  have ho : (s i++c j).Pairwise (· > ·) ↔ top (c j) < bot (s i) := by
    by_cases hc : c j=[]
    · simpa [hc,os,top,bot,ns] using posS _ (List.getLast_mem ns)
    · simpa only [List.pairwise_append,os,oc,true_and] using
        (show (s i++c j).Pairwise (· > ·) ↔ top (c j)<bot (s i) by
          rw [List.pairwise_append,← crosses ns hc os oc]
          simp only [os,oc,true_and])
  have hsup := three_layers hD b (s i) (c j) []
  simp only [List.append_nil,height,Nat.cast_zero,mul_zero,zero_mul,hD,and_true,hC] at hsup
  simp only [Comparison.masks,frontCuts,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    linearCut_value,mul_one,neg_lt_neg_iff,Nat.cast_lt,hroute,true_and,ho,hsup]
  split_ifs <;> simp_all
  all_goals grind

/-- In the empty-middle mixed term all selection and ordering checks,
except the three Rosser tests, are row-only. -/
theorem empty_middle_mask (A : ℝ) (s h : α → List ℕ) (D : β → ℝ) (b bC : Bool)
    (i : α) (j : β) (hD : 0<D j) (hC : after b (s i)=bC) :
    (if Route A (assemble (s i) [] (h i)) ∧ (s i++h i).Pairwise (· > ·) then (1:ℂ) else 0) *
      Comparison.masks (rosserCuts s h (fun _ : β => []) D b bC bC) i j =
      (if Route A (assemble (s i) [] (h i)) ∧ (s i++h i).Pairwise (· > ·) ∧
        supported (D j) 1 b (s i++h i) then 1 else 0 : ℂ) := by
  rw [rosserCuts_exact s h (fun _ : β => []) D b bC bC i j hD hC rfl]
  simp only [List.append_nil]
  split_ifs <;> simp_all

end
end LegendreP2.NestedGeometry
