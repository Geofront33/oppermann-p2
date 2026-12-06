import OppermannP2.Analytic.ScoreSieveWordMasksSeams
import Mathlib.Data.List.Sort

/-! A permutation inside the tied bins preserves the ordered key word,
both for the score tests and for the location of the split bins. -/

namespace OppermannP2.ScoreSieveWordMasks

open LegendreP2.NestedWeights
open scoped Classical

section

variable {α κ : Type*}

theorem sorted_key_word {key : α → κ} [LinearOrder κ] {xs ys : List α}
    (px : xs.Pairwise fun p q => key q ≤ key p) (py : ys.Pairwise fun p q => key q ≤ key p)
    (perm : xs.Perm ys) : xs.map key = ys.map key :=
  (perm.map key).eq_of_pairwise' (r := (· ≥ ·)) (List.pairwise_map.mpr px) (List.pairwise_map.mpr py)

theorem map_eq_of_key_eq {γ : Type*} {key : α → κ} {f : α → γ} {xs ys : List α}
    (same : xs.map key=ys.map key)
    (agree : ∀ p ∈ xs, ∀ q ∈ ys, key p=key q → f p=f q) : xs.map f=ys.map f := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons p ps ih =>
    cases ys with
    | nil => simp at same
    | cons q qs =>
      obtain ⟨eq,rest⟩ := List.cons.inj same
      exact congrArg₂ List.cons (agree p List.mem_cons_self q List.mem_cons_self eq)
        (ih rest (fun x hx y hy => agree x (List.mem_cons_of_mem p hx) y (List.mem_cons_of_mem q hy)))

/-- The parity flips on positions, so the entire Rosser predicate is
constant on a key word if the key determines both score coordinates. -/
theorem accepted_key_word {key : ℕ → κ} {terminal charge : ℕ → ℤ} {xs ys : List ℕ}
    (equalWord : xs.map key = ys.map key)
    (agree : ∀ p ∈ xs, ∀ q ∈ ys, key p = key q → charge p = charge q ∧ terminal p = terminal q)
    (budget : ℤ) (checked : Bool) :
    accepted (fun l p => l-charge p) (fun l p => terminal p<l) budget checked xs ↔
      accepted (fun l p => l-charge p) (fun l p => terminal p<l) budget checked ys := by
  induction xs generalizing ys budget checked with
  | nil =>
    cases ys with
    | nil => rfl
    | cons q qs => simp at equalWord
  | cons p ps ih =>
    cases ys with
    | nil => simp at equalWord
    | cons q qs =>
      obtain ⟨headEq,tail⟩ := List.cons.inj equalWord
      have scores := agree p List.mem_cons_self q List.mem_cons_self headEq
      have recur := ih tail (fun i hi j hj eq =>
        agree i (List.mem_cons_of_mem p hi) j (List.mem_cons_of_mem q hj) eq)
        (budget-charge q) (!checked)
      simp only [accepted,scores.1,scores.2,recur]

end

def Shared (key : ℕ → ℕ) (s c : List ℕ) (i : ℕ) : Prop :=
  (∃ p ∈ s, key p=i) ∧ ∃ q ∈ c, key q=i

private theorem to_top {key : ℕ → ℕ} {xs : List ℕ} {p : ℕ} (hp : p∈xs)
    (ord : xs.Pairwise fun p q => key q ≤ key p) : key p ≤ top key xs := by
  cases xs with
  | nil => simp at hp
  | cons q qs => exact ord.rel_head hp

private theorem from_bot {key : ℕ → ℕ} {xs : List ℕ} {p : ℕ} (hp : p∈xs)
    (ord : xs.Pairwise fun p q => key q ≤ key p) : bot key xs ≤ key p := by
  have ne := List.ne_nil_of_mem hp
  unfold bot
  rw [List.getLast?_eq_some_getLast ne]
  exact ord.rel_getLast hp

private theorem mem_top {key : ℕ → ℕ} {xs : List ℕ} (ne : xs≠[]) : ∃ p∈xs, key p=top key xs := by
  cases xs with
  | nil => exact (ne rfl).elim
  | cons q qs => exact ⟨q,List.mem_cons_self,rfl⟩

private theorem mem_bot {key : ℕ → ℕ} {xs : List ℕ} (ne : xs≠[]) : ∃ p∈xs, key p=bot key xs := by
  refine ⟨xs.getLast ne,List.getLast_mem ne,?_⟩
  simp [bot,List.getLast?_eq_some_getLast ne]

/-- In an ordered two-piece split any shared key is exactly the first seam. -/
theorem shared_front {key : ℕ → ℕ} {s c : List ℕ} {i : ℕ}
    (ord : (s++c).Pairwise fun p q => key q ≤ key p) (ns : s≠[]) (nc : c≠[]) :
    Shared key s c i ↔ i=bot key s ∧ i=top key c := by
  constructor
  · rintro ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩
    obtain ⟨os,oc,_⟩ := List.pairwise_append.mp ord
    have seam := (front_order ns os oc).mp ord
    have low := from_bot hp os
    have high := to_top hq oc
    omega
  · rintro ⟨e₁,e₂⟩
    exact ⟨e₁.symm ▸ mem_bot ns,e₂.symm ▸ mem_top nc⟩

/-- A key split between an outside row and the middle column appears at
one of the two seams. If the seam keys coincide there is only one bin. -/
theorem shared_mixed {key : ℕ → ℕ} {s c h : List ℕ} {i : ℕ}
    (ord : (s++c++h).Pairwise fun p q => key q ≤ key p)
    (ns : s≠[]) (nc : c≠[]) (nh : h≠[]) :
    Shared key (s++h) c i ↔ (i=bot key s ∧ i=top key c) ∨ (i=top key h ∧ i=bot key c) := by
  have left := (List.pairwise_append.mp ord).1
  have right := (List.pairwise_append.mp (show (s++(c++h)).Pairwise (fun p q => key q ≤ key p) by
    simpa only [←List.append_assoc] using ord)).2.1
  have flip : (i=top key h ∧ i=bot key c) ↔ (i=bot key c ∧ i=top key h) := and_comm
  rw [←shared_front left ns nc,flip,←shared_front right nc nh]
  unfold Shared
  simp only [List.mem_append,or_and_right,exists_or]
  exact or_congr Iff.rfl and_comm

section Route

open ScoreSieveScoreGeometry

variable {α κ : Type*}

def mapPieces (key : α → κ) {xs : List α} (v : Pieces xs) : Pieces (xs.map key) where
  pre := v.pre.map key
  mid := v.mid.map key
  suf := v.suf.map key
  join := by simpa only [List.map_append] using congrArg (List.map key) v.join

private theorem mapped_score (key : α → κ) (charge : κ → ℝ) (xs : List α) :
    scoreSum charge (xs.map key) = scoreSum (charge ∘ key) xs := by
  simp [scoreSum,Function.comp_def]

private theorem dom_map (key : α → κ) (charge : κ → ℝ) {q : α} {xs : List α}
    (h : ∀ p ∈ xs, (charge ∘ key) q ≤ (charge ∘ key) p) :
    ∀ p ∈ xs.map key, charge (key q) ≤ charge p := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact h x hx

/-- Project every route decision and both crossing tests to the key word. -/
theorem route_map_key {key : α → κ} {charge : κ → ℝ} {A budget : ℝ} {xs : List α} {v : Pieces xs}
    (route : Route (charge ∘ key) A budget v) : Route charge A budget (mapPieces key v) := by
  cases route with
  | small score pre mid suf =>
    exact .small (by simpa only [mapped_score,Function.comp_apply] using score)
      (by simp [mapPieces,pre]) (by simp [mapPieces,mid]) (by simp [mapPieces,suf])
  | front s q pre suf before passed short dominates nonempty =>
    refine .front (s.map key) (key q) (by simp [mapPieces,pre]) (by simp [mapPieces,suf])
      (by simpa only [mapped_score,Function.comp_apply] using before) (by simpa only [mapped_score,Function.comp_apply] using passed)
      (by simpa only [mapped_score,Function.comp_apply] using short) (dom_map key charge dominates) (by simpa using nonempty)
  | ends q r t z rest suf size before passed large lastBefore lastAfter dominates combined =>
    refine .ends (key q) (key r) (t.map key) (z.map key) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (dom_map key charge dominates) ?_
    · simpa only [mapPieces,List.map_append,List.map_cons] using congrArg (List.map key) rest
    · simp [mapPieces,suf]
    · simpa only [mapPieces,List.length_map] using size
    · simpa only [mapPieces,mapped_score,Function.comp_apply] using before
    · simpa only [mapPieces,mapped_score,Function.comp_apply] using passed
    · simpa only [mapPieces,mapped_score,Function.comp_apply] using large
    · simpa only [mapPieces,mapped_score,Function.comp_apply] using lastBefore
    · simpa only [mapPieces,mapped_score,Function.comp_apply] using lastAfter
    · simpa only [Pieces.rowScore,mapPieces,mapped_score] using combined

private theorem lift_cons {key : α → κ} {xs : List α} {q : κ} {t : List κ}
    (h : xs.map key=q::t) : ∃ p ps, xs=p::ps ∧ key p=q ∧ ps.map key=t := by
  cases xs with
  | nil => simp at h
  | cons p ps =>
    obtain ⟨headEq,tailEq⟩ := List.cons.inj h
    exact ⟨p,ps,rfl,headEq,tailEq⟩

private theorem lift_snoc {key : α → κ} {xs : List α} {q : κ} {s : List κ}
    (h : xs.map key=s++[q]) : ∃ ps p, xs=ps++[p] ∧ ps.map key=s ∧ key p=q := by
  have rev : xs.reverse.map key=q::s.reverse := by
    simpa only [List.map_reverse,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append] using congrArg List.reverse h
  obtain ⟨p,ps,r,hp,hps⟩ := lift_cons rev
  have eq : xs=ps.reverse++[p] := by simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse r
  have rs : ps.reverse.map key=s := by simpa only [List.reverse_reverse,List.map_reverse] using congrArg List.reverse hps
  exact ⟨ps.reverse,p,eq,rs,hp⟩

/-- Any replacement of primes preserving the three key words keeps the
route. The projected pieces determine the position of each crossing. -/
theorem route_of_map_key {key : α → κ} {charge : κ → ℝ} {A budget : ℝ} {xs : List α} {v : Pieces xs}
    (route : Route charge A budget (mapPieces key v)) : Route (charge ∘ key) A budget v := by
  cases route with
  | small total pre mid suf =>
    have midEmpty : v.mid=[] := List.map_eq_nil_iff.mp mid
    have sufEmpty : v.suf=[] := List.map_eq_nil_iff.mp suf
    refine .small (by simpa only [mapped_score,Function.comp_apply] using total) ?_ midEmpty sufEmpty
    simpa only [midEmpty,sufEmpty,List.append_nil] using v.join.symm
  | front s q pre suf before passed short dominates nonempty =>
    obtain ⟨xsBefore,p,split,keyBefore,keyP⟩ := lift_snoc (key := key) (xs := v.pre) pre
    refine .front xsBefore p split (List.map_eq_nil_iff.mp suf) ?_ ?_ ?_ ?_ ?_
    · simpa only [←keyBefore,mapped_score] using before
    · simpa only [←keyBefore,←keyP,mapped_score,Function.comp_apply] using passed
    · simpa only [←keyBefore,←keyP,mapped_score,Function.comp_apply] using short
    · intro x hx
      simp only [Function.comp_apply,keyP]
      apply dominates
      rw [←keyBefore]
      exact List.mem_map.mpr ⟨x,hx,rfl⟩
    · intro empty
      exact nonempty (by simpa [empty] using keyBefore.symm)
  | ends q r t z rest suf size before passed large lastBefore lastAfter dominates combined =>
    obtain ⟨p,tail,split,keyP,keyTail⟩ := lift_cons (key := key) (xs := v.mid++v.suf) (by
      simpa only [List.map_append,mapPieces] using rest)
    obtain ⟨p',tail',split',keyP',keyTail'⟩ := lift_cons (key := key) (xs := v.suf) suf
    refine .ends p p' tail tail' split split' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [mapPieces,List.length_map] using size
    · simpa only [mapPieces,mapped_score,Function.comp_apply] using before
    · simpa only [mapPieces,mapped_score,←keyP,Function.comp_apply] using passed
    · simpa only [mapPieces,mapped_score,←keyP,Function.comp_apply] using large
    · simpa only [mapPieces,mapped_score,←keyTail'] using lastBefore
    · simpa only [mapPieces,mapped_score,←keyTail',←keyP',Function.comp_apply] using lastAfter
    · intro x hx
      rw [Function.comp_apply,keyP]
      exact dominates (key x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    · simpa only [Pieces.rowScore,mapPieces,mapped_score] using combined

/-- Equality of the three charge words is sufficient to transfer the
threshold route between two factorizations of a modulus. -/
theorem route_transfer_of_score_parts {charge : α → ℝ} {A budget : ℝ}
    {xs ys : List α} {v : Pieces xs} {w : Pieces ys}
    (preWord : w.pre.map charge=v.pre.map charge) (midWord : w.mid.map charge=v.mid.map charge)
    (sufWord : w.suf.map charge=v.suf.map charge) (route : Route charge A budget v) :
    Route charge A budget w := by
  have whole : ys.map charge=xs.map charge := by
    calc
      _ = w.pre.map charge++w.mid.map charge++w.suf.map charge := by
        simpa only [List.map_append] using congrArg (List.map charge) w.join
      _ = v.pre.map charge++v.mid.map charge++v.suf.map charge := by rw [preWord,midWord,sufWord]
      _ = _ := by simpa only [List.map_append] using (congrArg (List.map charge) v.join).symm
  have total : scoreSum charge ys=scoreSum charge xs := congrArg List.sum whole
  have pre : scoreSum charge w.pre=scoreSum charge v.pre := congrArg List.sum preWord
  have suf : scoreSum charge w.suf=scoreSum charge v.suf := congrArg List.sum sufWord
  have rowEq : w.rowScore charge=v.rowScore charge := by simp only [Pieces.rowScore,pre,suf]
  cases route with
  | small low hp hm hs =>
    have emptyMid : w.mid=[] := List.map_eq_nil_iff.mp (hm ▸ midWord)
    have emptySuf : w.suf=[] := List.map_eq_nil_iff.mp (hs ▸ sufWord)
    refine .small (by rwa [total]) ?_ emptyMid emptySuf
    simpa only [emptyMid,emptySuf,List.append_nil] using w.join.symm
  | front s q hp hs before passed short dominates nonempty =>
    obtain ⟨ws,p,split,wBefore,wP⟩ := lift_snoc (key := charge) (xs := w.pre) (by
      rw [preWord,hp,List.map_append,List.map_cons,List.map_nil])
    have beforeEq : scoreSum charge ws=scoreSum charge s := congrArg List.sum wBefore
    refine .front ws p split (List.map_eq_nil_iff.mp (hs ▸ sufWord)) ?_ ?_ ?_ ?_ ?_
    · simpa only [beforeEq] using before
    · simpa only [beforeEq,wP] using passed
    · simpa only [beforeEq,wP] using short
    · intro x hx
      have mem : charge x∈s.map charge := wBefore ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
      obtain ⟨q',hq',same⟩ := List.mem_map.mp mem
      rw [wP,←same]
      exact dominates q' hq'
    · intro empty
      exact nonempty (List.map_eq_nil_iff.mp (by simpa only [empty,List.map_nil] using wBefore.symm))
  | ends q r t z rest hs size before passed large lastBefore lastAfter dominates combined =>
    obtain ⟨p,ts,split,wP,_⟩ := lift_cons (key := charge) (xs := w.mid++w.suf) (by
      rw [List.map_append,midWord,sufWord,←List.map_append,rest,List.map_cons])
    obtain ⟨p',zs,split',wP',wZ⟩ := lift_cons (key := charge) (xs := w.suf) (by
      rw [sufWord,hs,List.map_cons])
    have len := congrArg List.length preWord
    simp only [List.length_map] at len
    have zEq : scoreSum charge zs=scoreSum charge z := congrArg List.sum wZ
    refine .ends p p' ts zs split split' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa only [len] using size
    · simpa only [pre] using before
    · simpa only [pre,wP] using passed
    · simpa only [pre,wP] using large
    · simpa only [pre,zEq] using lastBefore
    · simpa only [pre,zEq,wP'] using lastAfter
    · intro x hx
      have mem : charge x∈v.pre.map charge := preWord ▸ List.mem_map.mpr ⟨x,hx,rfl⟩
      obtain ⟨q',hq',same⟩ := List.mem_map.mp mem
      rw [wP,←same]
      exact dominates q' hq'
    · simpa only [rowEq,total,pre] using combined

end Route

#print axioms sorted_key_word
#print axioms accepted_key_word
#print axioms shared_front
#print axioms shared_mixed
#print axioms route_map_key
#print axioms route_of_map_key
#print axioms route_transfer_of_score_parts

end OppermannP2.ScoreSieveWordMasks
