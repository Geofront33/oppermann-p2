module

public import LegendreP2.FullScoreMaskGeometry

@[expose] public section

namespace LegendreP2.FullScore.Masks
open NestedGeometry

noncomputable section
open scoped Classical BigOperators

structure Axes (X : ℝ) (b : Bool) where
  ordinary : ℕ→Prop
  mark : ℕ→Prop
  strict : ∀q p,ordinary q→mark p→b=true→q<p
  level : ℕ→ℕ
  checked : Bool
  J : ℕ
  Z : ℕ
  mark_budget : ∀p,mark p→level p≤J
  prime_budget : ∀p,ordinary p→p≤Z

def Axes.cell {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (m l : ℕ) : Prop :=
  let v := k.data b m l
  let p := markOf b l
  k.valid m ∧ 0<m ∧ 0<l ∧ (b=true → p.Prime) ∧ w.mark p ∧
    (∀ q ∈ v.pre++v.mid++v.suf, w.ordinary q) ∧
    (v.pre++v.mid++v.suf).Pairwise (· > ·) ∧ routedParts A v.pre v.mid v.suf ∧
    passes (w.level p) w.checked (v.pre++v.mid++v.suf)


def bit (P : Prop) : ℂ := if P then 1 else 0

private theorem bit_and (P Q : Prop) : bit (P ∧ Q)=bit P*bit Q := by
  by_cases h : P <;> simp [bit,h]

/-- A single term permitted in the dyadic remainder estimate. The outer
sign is absorbed into the row indicator; all cut masks stay bounded by one. -/
structure MaskTerm where
  row : ℕ → ℂ
  col : ℕ → ℂ
  cuts : List (IntCut ℕ ℕ)
  rowBound : ∀ i, ‖row i‖ ≤ 1
  colBound : ∀ j, ‖col j‖ ≤ 1
  count : cuts.length ≤ 5

def MaskTerm.value (t : MaskTerm) (i j : ℕ) := t.row i*t.col j*tests t.cuts i j

private theorem norm_bit (P : Prop) : ‖bit P‖ ≤ 1 := by
  by_cases hh : P <;> simp [bit,hh]

private def guarded (row col : ℕ → Prop) (cs : List (IntCut ℕ ℕ)) (h : cs.length ≤5) :
    MaskTerm := ⟨fun i => bit (row i),fun j => bit (col j),cs,fun _ => norm_bit _,fun _ => norm_bit _,h⟩

private def negateTerm (t : MaskTerm) : MaskTerm :=
  { t with row := fun i => -t.row i, rowBound := fun i => by simpa using t.rowBound i }

private theorem negate_value (t : MaskTerm) (i j : ℕ) :
    (negateTerm t).value i j = -t.value i j := by simp [MaskTerm.value,negateTerm]

private def restrictTerm (r c : ℕ → Prop) (t : MaskTerm) : MaskTerm :=
  { t with
    row := fun i => bit (r i)*t.row i
    col := fun j => bit (c j)*t.col j
    rowBound := fun i => (norm_mul ..).le.trans (mul_le_one₀ (norm_bit _) (norm_nonneg _) (t.rowBound i))
    colBound := fun j => (norm_mul ..).le.trans (mul_le_one₀ (norm_bit _) (norm_nonneg _) (t.colBound j)) }

private theorem restrict_value (r c : ℕ → Prop) (t : MaskTerm) (i j : ℕ) :
    (restrictTerm r c t).value i j = bit (r i)*bit (c j)*t.value i j := by
  simp only [MaskTerm.value,restrictTerm]; ring

private def rowGuard {X : ℝ} {b : Bool} (w : Axes X b) (k : Slot) (m : ℕ) : Prop :=
  let s := (k.row m).1
  let h := (k.row m).2
  k.valid m ∧ 0<m ∧ (∀ q ∈ s++h, w.ordinary q) ∧ s.Pairwise (· > ·) ∧ h.Pairwise (· > ·)

private def colGuard {X : ℝ} {b : Bool} (w : Axes X b) (l : ℕ) : Prop :=
  let p := markOf b l
  0<l ∧ (b=true → p.Prime) ∧ w.mark p ∧ (∀ q ∈ NestedGeometry.col b l, w.ordinary q) ∧ (NestedGeometry.col b l).Pairwise (· > ·)

private def core {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (m l : ℕ) : Prop :=
  let s := (k.row m).1
  let h := (k.row m).2
  let c := NestedGeometry.col b l
  routedParts A s c h ∧ (s++c++h).Pairwise (· > ·) ∧
    passes (w.level (markOf b l)) w.checked (s++c++h)

private theorem cell_guards {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (m l : ℕ) :
    w.cell A k m l ↔ rowGuard w k m ∧ colGuard w l ∧ core w A k m l := by
  dsimp only [Axes.cell,Slot.data,assemble,rowGuard,colGuard,core]
  simp only [List.forall_mem_append,List.pairwise_append]
  grind

private def lowerOne (J : ℕ) (s : ℕ→List ℕ) (D : ℕ→ℕ) (b : Bool) :=
  [prefixCut CompletePrimes.score J s D b]

private theorem lowerOne_exact (J : ℕ) (s : ℕ→List ℕ) (D : ℕ→ℕ) (b : Bool)
    (i j : ℕ) (hd : D j≤J) :
    tests (lowerOne J s D b) i j=bit (passes (D j) b (s i)):=by
  simp only [lowerOne,tests,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    prefix_exact _ _ _ _ _ _ _ hd,bit,passes]
  split_ifs <;> rfl

private def smallTerm {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :=
  let s i := factors i
  let D j := w.level (markOf b j)
  guarded (fun i => ((s i).prod:ℝ)<A^3) (fun j => NestedGeometry.col b j=[]) (lowerOne w.J s D w.checked) (by change 1 ≤ 5; decide)

private def fullTerm {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (flag : Bool) :=
  let s i := factors i
  let D j := w.level (markOf b j)
  guarded (fun i => FrontRow A (s i) ∧ after w.checked (s i)=flag) (fun _ => True)
    (frontTests w.Z w.J s (NestedGeometry.col b) D w.checked flag) (by change 4≤5;decide)

private def fullSelected {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (m l : ℕ) : Prop :=
  FrontRow A (factors m) ∧ core w A .front m l

private theorem fullTerm_exact {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (flag : Bool) (m l : ℕ)
    (orow : (factors m).Pairwise (· > ·)) (ocol : (NestedGeometry.col b l).Pairwise (· > ·))
    (hd : w.level (markOf b l)≤w.J ∧ ∀q∈NestedGeometry.col b l,q≤w.Z) :
    (fullTerm w A flag).value m l =
      bit (fullSelected w A m l ∧ after w.checked (factors m)=flag) := by
  let s := factors m
  by_cases row : FrontRow A (factors m)
  · by_cases parity : after w.checked (factors m)=flag
    · have ns : factors m ≠ [] := by
        obtain ⟨pre,q,h,_,_,_⟩ := row; simp [h]
      have ps : ∀ p ∈ factors m, 0<p := fun p hp =>
        (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hp)).pos
      have pc : ∀ p ∈ NestedGeometry.col b l, 1≤p := by
        intro q hq
        apply Nat.Prime.one_le
        have hh : q ∈ factors l := by
          cases b with
          | false => exact hq
          | true => exact List.mem_of_mem_tail hq
        exact Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hh)
      have h := front_exact w.Z w.J A factors (NestedGeometry.col b) (fun j => w.level (markOf b j)) w.checked flag
        m l hd parity row ns ps pc orow ocol
      simpa only [fullTerm,guarded,MaskTerm.value,bit,row,parity,true_and,and_true,if_true,
        one_mul,fullSelected,core,Slot.row,routedParts,List.append_nil] using h
    · simp [fullTerm,guarded,MaskTerm.value,bit,parity,fullSelected]
  · simp [fullTerm,guarded,MaskTerm.value,bit,row,fullSelected]

private theorem smallTerm_exact {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (m l : ℕ)
    (ord : (factors m).Pairwise (· > ·)) (hd : w.level (markOf b l)≤w.J ∧ ∀q∈NestedGeometry.col b l,q≤w.Z) :
    (smallTerm w A).value m l = bit (((factors m).prod:ℝ)<A^3 ∧ NestedGeometry.col b l=[] ∧ core w A .front m l) := by
  by_cases small : ((factors m).prod:ℝ)<A^3
  · by_cases hc : NestedGeometry.col b l=[]
    · have rt : routedParts A (factors m) [] [] := small_route small
      have core' : core w A .front m l ↔ passes (w.level (markOf b l)) w.checked (factors m) := by
        simp only [core,Slot.row,rt,true_and,hc,List.append_nil,ord]
      simp only [smallTerm,guarded,MaskTerm.value,bit,small,hc,if_true,one_mul,true_and,core']
      have e:=lowerOne_exact w.J factors (fun j => w.level (markOf b j)) w.checked m l hd.1
      rw [e]
      unfold bit
      split_ifs <;> rfl
    · simp only [smallTerm,guarded,MaskTerm.value,bit,hc,small,if_false,if_true,false_and,
        and_false,mul_zero,zero_mul]
  · simp only [smallTerm,guarded,MaskTerm.value,bit,small,if_false,false_and,zero_mul]

private theorem col_pos (b : Bool) (l q : ℕ) (hq : q ∈ NestedGeometry.col b l) : 1≤q := by
  have hh : q ∈ factors l := by
    cases b with
    | false => exact hq
    | true => exact List.mem_of_mem_tail hq
  exact (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hh)).one_le

private theorem prefix_sum {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (m l : ℕ)
    (orow : (factors m).Pairwise (· > ·)) (ocol : (NestedGeometry.col b l).Pairwise (· > ·))
    (hd : w.level (markOf b l)≤w.J ∧ ∀q∈NestedGeometry.col b l,q≤w.Z) :
    (smallTerm w A).value m l + (fullTerm w A false).value m l + (fullTerm w A true).value m l =
      bit (core w A .front m l) := by
  rw [smallTerm_exact _ _ _ _ orow hd,fullTerm_exact _ _ _ _ _ orow ocol hd,
    fullTerm_exact _ _ _ _ _ orow ocol hd]
  by_cases h : core w A .front m l
  · have route := h.1
    change Route A (assemble (factors m) (NestedGeometry.col b l) []) at route
    have front := front_route (s:=factors m) (A:=A) (col_pos b l)
    by_cases small : ((factors m).prod:ℝ) < A^3
    · have c : NestedGeometry.col b l=[] := by
        cases route with
        | small _ _ c _ => exact c
        | front s q pr _ _ hit _ =>
          change factors m=s++[q] at pr
          rw [pr] at small
          exact (small.not_ge (by simpa using hit)).elim
        | ends _ _ _ _ _ sf => cases sf
      have hf : ¬FrontRow A (factors m) := fun v => small.not_ge (front.mp v).2
      simp only [bit,fullSelected,h,hf,c,small,and_true,false_and,if_true,if_false,add_zero]
    · have hf := front.mpr ⟨route,le_of_not_gt small⟩
      cases par : after w.checked (factors m) <;> simp only [bit,fullSelected,h,hf,small] <;> norm_num
  · simp [bit,fullSelected,h]

private theorem after_length (b : Bool) {s h : List ℕ} (eq : s.length=h.length) : after b s=after b h := by
  induction s generalizing b h with
  | nil => obtain rfl := List.length_eq_zero_iff.mp eq.symm; rfl
  | cons q s ih =>
    cases h with
    | nil => simp at eq
    | cons r h => exact ih (!b) (by simpa using eq)

private def fixed (b : Bool) (k : Slot) : Bool :=
  match k with
  | .front => b
  | .one => !b
  | .two => b

private theorem mix_shape (b : Bool) {k : Slot} (hk : k≠.front) {m : ℕ} (valid : k.valid m) :
    (k.row m).1 ≠ [] ∧ (k.row m).2 ≠ [] ∧ after b (k.row m).1=fixed b k := by
  cases k with
  | front => exact (hk rfl).elim
  | one =>
    have ⟨h,hn⟩ := valid
    have he := after_length (s:=(Slot.one.row m).1) (h:=[0]) b h
    exact ⟨fun e => by rw [e] at h; contradiction,hn,he⟩
  | two =>
    have ⟨h,hn⟩ := valid
    have he := after_length (s:=(Slot.two.row m).1) (h:=[0,0]) b h
    exact ⟨fun e => by rw [e] at h; contradiction,hn,by simpa [after,fixed] using he⟩

private def emptyTerm {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) :=
  let s i := (k.row i).1
  let h i := (k.row i).2
  let f := fixed w.checked k
  guarded (fun i => Route A (assemble (s i) [] (h i)) ∧ (s i++h i).Pairwise (· > ·))
    (fun j => NestedGeometry.col b j=[])
    (levelCuts CompletePrimes.score w.J s h (fun _ => []) (fun j => w.level (markOf b j)) w.checked f f)
    (by change 3 ≤ 5; decide)

private theorem emptyTerm_exact {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (m l : ℕ)
    (hk : k≠.front) (valid : k.valid m) (hd : w.level (markOf b l)≤w.J ∧ ∀q∈NestedGeometry.col b l,q≤w.Z) :
    (emptyTerm w A k).value m l = bit (NestedGeometry.col b l=[] ∧ core w A k m l) := by
  by_cases hc : NestedGeometry.col b l=[]
  · have flag := (mix_shape w.checked hk valid).2.2
    have h := empty_exact w.J A (fun i => (k.row i).1) (fun i => (k.row i).2)
      (fun j => w.level (markOf b j)) w.checked (fixed w.checked k) m l hd.1 flag
    have ec : core w A k m l ↔ Route A (assemble (k.row m).1 [] (k.row m).2) ∧
        ((k.row m).1++(k.row m).2).Pairwise (· > ·) ∧
        passes (w.level (markOf b l)) w.checked ((k.row m).1++(k.row m).2) := by
      simp only [core,hc,List.append_nil]; rfl
    simp only [emptyTerm,guarded,MaskTerm.value,bit,hc,if_true,mul_one,true_and,ec]
    by_cases row : Route A (assemble (k.row m).1 [] (k.row m).2) ∧
        ((k.row m).1++(k.row m).2).Pairwise (· > ·) <;> simpa only [row,if_pos,if_neg] using h
  · simp [emptyTerm,guarded,MaskTerm.value,bit,hc]

private def mixLeft (A : ℝ) (k : Slot) (m : ℕ) : Prop :=
  let s := (k.row m).1
  MixedRow A s (k.row m).2 ∧ A^3/(s.prod:ℝ) ≤ bot s

private def mixRight {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (flag : Bool) (l : ℕ) : Prop :=
  NestedGeometry.col b l≠[] ∧ A<(top (NestedGeometry.col b l):ℝ) ∧ after (fixed w.checked k) (NestedGeometry.col b l)=flag

private def mixTerm {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (f : Bool) (high : Bool) :=
  let s i := (k.row i).1
  let h i := (k.row i).2
  let cutoff i : ℝ := if high then bot (s i) else A^3/((s i).prod:ℝ)
  let cs := fiveTests w.Z w.J s h (NestedGeometry.col b) (fun l => w.level (markOf b l)) w.checked (fixed w.checked k) f
    cutoff
  guarded (mixLeft A k) (mixRight w A k f) cs (by change 5 ≤ 5; rfl)

private theorem rowProd_pos (k : Slot) (m : ℕ) : 0 < (((k.row m).1.prod:ℕ):ℝ) := by
  apply Nat.cast_pos.mpr
  apply prod_pos
  intro q h
  have hh : q ∈ (k.row m).1++(k.row m).2 := List.mem_append_left _ h
  have j : (k.row m).1++(k.row m).2=factors m := by
    cases k <;> simp only [Slot.row,List.append_nil,List.take_append_drop]
  rw [j] at hh
  exact (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hh)).one_le

private theorem mixTerm_exact {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (flag : Bool) (m l : ℕ)
    (hk : k≠.front) (valid : k.valid m) (hd : w.level (markOf b l)≤w.J ∧ ∀q∈NestedGeometry.col b l,q≤w.Z)
    (os : (k.row m).1.Pairwise (· > ·)) (oh : (k.row m).2.Pairwise (· > ·))
    (oc : (NestedGeometry.col b l).Pairwise (· > ·)) :
    (mixTerm w A k flag true).value m l - (mixTerm w A k flag false).value m l =
      bit (NestedGeometry.col b l≠[] ∧ after (fixed w.checked k) (NestedGeometry.col b l)=flag ∧ core w A k m l) := by
  obtain ⟨ns,nh,preFlag⟩ := mix_shape w.checked hk valid
  have sp := rowProd_pos k m
  have necessary (nc : NestedGeometry.col b l≠[]) (f : after (fixed w.checked k) (NestedGeometry.col b l)=flag)
      (core' : core w A k m l) : mixLeft A k m ∧ mixRight w A k flag l := by
    have ⟨mr,qlo,crossed⟩ := (mixed_route (assemble (k.row m).1 (NestedGeometry.col b l) (k.row m).2) nc nh).mp core'.1
    have order := (ordered_three ns nc nh os oc oh).mp core'.2.1
    have hkey : A^3/(((k.row m).1.prod:ℕ):ℝ) ≤ top (NestedGeometry.col b l) :=
      (div_le_iff₀ sp).mpr (by simpa only [assemble,mul_comm] using crossed)
    exact ⟨⟨mr,hkey.trans (by exact_mod_cast order.1.le)⟩,nc,qlo,f⟩
  by_cases h : mixLeft A k m ∧ mixRight w A k flag l
  · have ⟨hl,hr⟩ := h
    have he := mixed_exact w.Z w.J A (fun i => (k.row i).1) (fun i => (k.row i).2) (NestedGeometry.col b)
      (fun l => w.level (markOf b l)) w.checked (fixed w.checked k) flag m l hd preFlag hr.2.2
      hl.1 hr.2.1 hr.1 ns nh os oc oh sp hl.2
    simp only [mixTerm,guarded,MaskTerm.value,bit,hl,hr,if_true,one_mul,Bool.false_eq_true,
      if_false,true_and,hr.2.2] 
    have gate : (NestedGeometry.col b l≠[] ∧ core w A k m l) ↔ core w A k m l := and_iff_right hr.1
    simp only [gate]
    by_cases yes : core w A k m l
    · have he' : routedParts A (k.row m).1 (NestedGeometry.col b l) (k.row m).2 ∧ _ := yes
      rw [if_pos yes]
      exact he.trans (if_pos he')
    · rw [if_neg yes]
      exact he.trans (if_neg (show ¬(routedParts A (k.row m).1 (NestedGeometry.col b l) (k.row m).2 ∧ _) from yes))
  · have rhs : ¬(NestedGeometry.col b l≠[] ∧ after (fixed w.checked k) (NestedGeometry.col b l)=flag ∧ core w A k m l) :=
      fun p => h (necessary p.1 p.2.1 p.2.2)
    rw [bit,if_neg rhs]
    by_cases left : mixLeft A k m
    · have right : ¬mixRight w A k flag l := fun r => h ⟨left,r⟩
      simp only [mixTerm,guarded,MaskTerm.value,bit,right,if_false,mul_zero,zero_mul,sub_self]
    · simp only [mixTerm,guarded,MaskTerm.value,bit,left,if_false,zero_mul,sub_self]

private def prefixTerms {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :=
  [smallTerm w A,fullTerm w A false,fullTerm w A true]

private def mixedTerms {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) :=
  [emptyTerm w A k, mixTerm w A k false true, negateTerm (mixTerm w A k false false),
   mixTerm w A k true true, negateTerm (mixTerm w A k true false)]

@[no_expose] def slotTerms {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) : List MaskTerm :=
  (if k=.front then prefixTerms w A else mixedTerms w A k).map
    (restrictTerm (rowGuard w k) (colGuard w))

theorem slotTerms_count {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) :
    (slotTerms w A k).length=(if k=.front then 3 else 5) := by
  cases k <;> rfl

theorem slotTerms_exact {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (m l : ℕ)
    :
    ((slotTerms w A k).map (fun t => t.value m l)).sum=bit (w.cell A k m l) := by
  simp only [slotTerms,List.map_map,Function.comp_def,restrict_value,List.sum_map_mul_left,
    cell_guards,bit_and,mul_assoc]
  by_cases row : rowGuard w k m
  · by_cases col' : colGuard w l
    · have hd : w.level (markOf b l)≤w.J ∧ ∀q∈NestedGeometry.col b l,q≤w.Z:=
        ⟨w.mark_budget _ col'.2.2.1,fun q hq=>w.prime_budget q (col'.2.2.2.1 q hq)⟩
      simp only [bit,row,col',if_true,one_mul]
      by_cases hk : k=.front
      · subst k
        simp only [if_true,prefixTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
        by_cases e : core w A .front m l <;> simpa only [add_assoc,bit,e,if_pos,if_neg] using prefix_sum w A m l row.2.2.2.1 col'.2.2.2.2 hd
      · have empty := emptyTerm_exact w A k m l hk row.1 hd
        have f := mixTerm_exact w A k false m l hk row.1 hd row.2.2.2.1 row.2.2.2.2 col'.2.2.2.2
        have t := mixTerm_exact w A k true m l hk row.1 hd row.2.2.2.1 row.2.2.2.2 col'.2.2.2.2
        simp only [if_neg hk,mixedTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
          add_zero,negate_value,empty]
        rw [show (mixTerm w A k false true).value m l +
            (-(mixTerm w A k false false).value m l + ((mixTerm w A k true true).value m l +
            -(mixTerm w A k true false).value m l)) =
            ((mixTerm w A k false true).value m l-(mixTerm w A k false false).value m l) +
            ((mixTerm w A k true true).value m l-(mixTerm w A k true false).value m l) by ring,f,t]
        by_cases nc : NestedGeometry.col b l=[] <;> cases flag : after (fixed w.checked k) (NestedGeometry.col b l) <;>
          simp [bit,nc]
    · simp only [bit,col',if_false,zero_mul,mul_zero]
  · simp only [bit,row,if_false,zero_mul]

def allTerms {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :=
  slotTerms w A .front ++ slotTerms w A .one ++ slotTerms w A .two

theorem allTerms_length {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :
    (allTerms w A).length=13 := by simp [allTerms,slotTerms_count]

/-- One un-crossed prefix and twelve threshold-crossed terms per original
weight. There are two original weights in the signed Richert combination. -/
theorem term_count {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :
    (allTerms w A).length=1+12 ∧ 2*((allTerms w A).length-1)=24 :=by
  simp [allTerms_length]

@[no_expose] def shortTerm {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) : MaskTerm :=
  restrictTerm (rowGuard w .front) (colGuard w) (smallTerm w A)

def longTerms {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :=
  (allTerms w A).drop 1

theorem split_terms {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :
    allTerms w A=shortTerm w A::longTerms w A := (rfl)

theorem long_length {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :
    (longTerms w A).length=12 :=by simp [longTerms,allTerms_length]

def Priced {X : ℝ} {b : Bool} (w : Axes X b) (t : MaskTerm) (os levels : ℕ) :=
  (t.cuts.filter IntCut.order).length≤os ∧
  (t.cuts.filter (fun c=>!c.order)).length≤levels ∧
  ∀c∈t.cuts,c.bound ≤ (if c.order then w.Z+1 else w.J+2)

theorem short_priced {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :
    Priced w (shortTerm w A) 0 1 :=by
  simp [Priced,shortTerm,restrictTerm,smallTerm,guarded,lowerOne,prefixCut,comparison]

theorem long_priced {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :
    ∀t∈longTerms w A,Priced w t 2 3 :=by
  simp [longTerms,allTerms,slotTerms,prefixTerms,mixedTerms,Priced,restrictTerm,smallTerm,fullTerm,
    emptyTerm,mixTerm,guarded,negateTerm,lowerOne,frontTests,fiveTests,levelCuts,prefixCut,
    middleCut,suffixCut,upperOrder,lowerOrder,comparison]

theorem short_exact {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (m l : ℕ) :
    (shortTerm w A).value m l=bit (w.cell A .front m l ∧ (m:ℝ)<A^3) :=by
  rw [shortTerm,restrict_value,cell_guards]
  by_cases hr : rowGuard w .front m
  · by_cases hc : colGuard w l
    · have fits : w.level (markOf b l)≤w.J ∧ ∀q∈NestedGeometry.col b l,q≤w.Z :=
        ⟨w.mark_budget _ hc.2.2.1,fun q hq=>w.prime_budget q (hc.2.2.2.1 q hq)⟩
      rw [smallTerm_exact w A m l hr.2.2.2.1 fits]
      have prod : (factors m).prod=m:=by simp [factors,Nat.prod_primeFactorsList hr.2.1.ne']
      have empty (core' : core w A .front m l) (small : (m:ℝ)<A^3) : NestedGeometry.col b l=[] :=by
        have route:=core'.1
        change Route A (assemble (factors m) (NestedGeometry.col b l) []) at route
        cases route with
        | small _ _ e _=>exact e
        | front s q eqn _ _ hit _=>
          change factors m=s++[q] at eqn
          have h := congrArg (fun xs : List ℕ=>(xs.prod:ℝ)) eqn
          rw [prod] at h
          simp only [List.prod_append,List.prod_singleton,Nat.cast_mul] at h
          exact (small.not_ge (by rwa [h])).elim
        | ends _ _ _ _ _ e=>cases e
      simp only [bit,hr,hc,true_and,if_true,one_mul,prod]
      split_ifs <;> simp_all <;> grind
    · simp [bit,hc]
  · simp [bit,hr]

end
end LegendreP2.FullScore.Masks
