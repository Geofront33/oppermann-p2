module

public import LegendreP2.NestedSupport

@[expose] public section

namespace LegendreP2.NestedGeometry

noncomputable section
open scoped Classical BigOperators

def bit (P : Prop) : ℂ := if P then 1 else 0

private theorem bit_and (P Q : Prop) : bit (P ∧ Q)=bit P*bit Q := by
  by_cases h : P <;> simp [bit,h]

/-- A single term permitted in the dyadic remainder estimate. The outer
sign is absorbed into the row indicator; all cut masks stay bounded by one. -/
structure MaskTerm where
  row : ℕ → ℂ
  col : ℕ → ℂ
  cuts : List (Comparison.Cut ℕ ℕ)
  rowBound : ∀ i, ‖row i‖ ≤ 1
  colBound : ∀ j, ‖col j‖ ≤ 1
  count : cuts.length ≤ 5

def MaskTerm.value (t : MaskTerm) (i j : ℕ) := t.row i*t.col j*Comparison.masks t.cuts i j

private theorem norm_bit (P : Prop) : ‖bit P‖ ≤ 1 := by
  by_cases hh : P <;> simp [bit,hh]

private def guarded (row col : ℕ → Prop) (cs : List (Comparison.Cut ℕ ℕ)) (h : cs.length ≤5) :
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

def colGuard {X : ℝ} {b : Bool} (w : Axes X b) (l : ℕ) : Prop :=
  let p := markOf b l
  0<l ∧ (b=true → p.Prime) ∧ w.mark p ∧ (∀ q ∈ col b l, w.ordinary q) ∧ (col b l).Pairwise (· > ·)

private def core {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (m l : ℕ) : Prop :=
  let s := (k.row m).1
  let h := (k.row m).2
  let c := col b l
  routedParts A s c h ∧ (s++c++h).Pairwise (· > ·) ∧
    supported (w.level (markOf b l)) 1 w.checked (s++c++h)

private theorem cell_guards {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (m l : ℕ) :
    w.cell A k m l ↔ rowGuard w k m ∧ colGuard w l ∧ core w A k m l := by
  dsimp only [Axes.cell,Slot.data,assemble,rowGuard,colGuard,core]
  simp only [List.forall_mem_append,List.pairwise_append]
  grind

private def lowerOne (s : ℕ → List ℕ) (D : ℕ → ℝ) (b : Bool) : List (Comparison.Cut ℕ ℕ) :=
  [linearCut (fun i => height 1 b (s i)) (fun _ => 1) D (fun _ => zero_le_one)]

private theorem lowerOne_exact (s : ℕ → List ℕ) (D : ℕ → ℝ) (b : Bool) (i j : ℕ) (hd : 0<D j) :
    Comparison.masks (lowerOne s D b) i j=bit (supported (D j) 1 b (s i)) := by
  simp only [Comparison.masks,lowerOne,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    linearCut_value,mul_one,bit,supported_iff_height hd]

private def smallTerm {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :=
  let s i := factors i
  let D j := w.level (markOf b j)
  guarded (fun i => ((s i).prod:ℝ)<A^3) (fun j => col b j=[]) (lowerOne s D w.checked) (by change 1 ≤ 5; decide)

private def fullTerm {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (flag : Bool) :=
  let s i := factors i
  let D j := w.level (markOf b j)
  guarded (fun i => FrontRow A (s i) ∧ after w.checked (s i)=flag) (fun _ => True)
    (frontCuts s (col b) D w.checked flag) (by rw [frontCuts_length]; decide)

private def fullSelected {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (m l : ℕ) : Prop :=
  FrontRow A (factors m) ∧ core w A .front m l

private theorem fullTerm_exact {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (flag : Bool) (m l : ℕ)
    (orow : (factors m).Pairwise (· > ·)) (ocol : (col b l).Pairwise (· > ·))
    (hd : 0<w.level (markOf b l)) :
    (fullTerm w A flag).value m l =
      bit (fullSelected w A m l ∧ after w.checked (factors m)=flag) := by
  let s := factors m
  by_cases row : FrontRow A (factors m)
  · by_cases parity : after w.checked (factors m)=flag
    · have ns : factors m ≠ [] := by
        obtain ⟨pre,q,h,_,_,_⟩ := row; simp [h]
      have ps : ∀ p ∈ factors m, 0<p := fun p hp =>
        (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hp)).pos
      have pc : ∀ p ∈ col b l, 1≤p := by
        intro q hq
        apply Nat.Prime.one_le
        have hh : q ∈ factors l := by
          cases b with
          | false => exact hq
          | true => exact List.mem_of_mem_tail hq
        exact Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hh)
      have h := front_mask_exact A factors (col b) (fun j => w.level (markOf b j)) w.checked flag
        m l hd parity row ns ps pc orow ocol
      simpa only [fullTerm,guarded,MaskTerm.value,bit,row,parity,true_and,and_true,if_true,
        one_mul,fullSelected,core,Slot.row,routedParts,List.append_nil] using h
    · simp [fullTerm,guarded,MaskTerm.value,bit,parity,fullSelected]
  · simp [fullTerm,guarded,MaskTerm.value,bit,row,fullSelected]

private theorem smallTerm_exact {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (m l : ℕ)
    (ord : (factors m).Pairwise (· > ·)) (hd : 0<w.level (markOf b l)) :
    (smallTerm w A).value m l = bit (((factors m).prod:ℝ)<A^3 ∧ col b l=[] ∧ core w A .front m l) := by
  by_cases small : ((factors m).prod:ℝ)<A^3
  · by_cases hc : col b l=[]
    · have rt : routedParts A (factors m) [] [] := small_route small
      have core' : core w A .front m l ↔ supported (w.level (markOf b l)) 1 w.checked (factors m) := by
        simp only [core,Slot.row,rt,true_and,hc,List.append_nil,ord]
      simp only [smallTerm,guarded,MaskTerm.value,bit,small,hc,if_true,one_mul,true_and,core']
      exact lowerOne_exact factors (fun j => w.level (markOf b j)) w.checked m l hd
    · simp only [smallTerm,guarded,MaskTerm.value,bit,hc,small,if_false,if_true,false_and,
        and_false,mul_zero,zero_mul]
  · simp only [smallTerm,guarded,MaskTerm.value,bit,small,if_false,false_and,zero_mul]

private theorem col_pos (b : Bool) (l q : ℕ) (hq : q ∈ col b l) : 1≤q := by
  have hh : q ∈ factors l := by
    cases b with
    | false => exact hq
    | true => exact List.mem_of_mem_tail hq
  exact (Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hh)).one_le

private theorem prefix_sum {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (m l : ℕ)
    (orow : (factors m).Pairwise (· > ·)) (ocol : (col b l).Pairwise (· > ·))
    (hd : 0<w.level (markOf b l)) :
    (smallTerm w A).value m l + (fullTerm w A false).value m l + (fullTerm w A true).value m l =
      bit (core w A .front m l) := by
  rw [smallTerm_exact _ _ _ _ orow hd,fullTerm_exact _ _ _ _ _ orow ocol hd,
    fullTerm_exact _ _ _ _ _ orow ocol hd]
  by_cases h : core w A .front m l
  · have route := h.1
    change Route A (assemble (factors m) (col b l) []) at route
    have front := front_route (s:=factors m) (A:=A) (col_pos b l)
    by_cases small : ((factors m).prod:ℝ) < A^3
    · have c : col b l=[] := by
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
    (fun j => col b j=[])
    (rosserCuts s h (fun _ => []) (fun j => w.level (markOf b j)) w.checked f f)
    (by change 3 ≤ 5; decide)

private theorem emptyTerm_exact {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (m l : ℕ)
    (hk : k≠.front) (valid : k.valid m) (hd : 0<w.level (markOf b l)) :
    (emptyTerm w A k).value m l = bit (col b l=[] ∧ core w A k m l) := by
  by_cases hc : col b l=[]
  · have flag := (mix_shape w.checked hk valid).2.2
    have h := empty_middle_mask A (fun i => (k.row i).1) (fun i => (k.row i).2)
      (fun j => w.level (markOf b j)) w.checked (fixed w.checked k) m l hd flag
    have ec : core w A k m l ↔ Route A (assemble (k.row m).1 [] (k.row m).2) ∧
        ((k.row m).1++(k.row m).2).Pairwise (· > ·) ∧
        supported (w.level (markOf b l)) 1 w.checked ((k.row m).1++(k.row m).2) := by
      simp only [core,hc,List.append_nil]; rfl
    simp only [emptyTerm,guarded,MaskTerm.value,bit,hc,if_true,mul_one,true_and,ec]
    by_cases row : Route A (assemble (k.row m).1 [] (k.row m).2) ∧
        ((k.row m).1++(k.row m).2).Pairwise (· > ·) <;> simpa only [row,if_pos,if_neg] using h
  · simp [emptyTerm,guarded,MaskTerm.value,bit,hc]

private def mixLeft (A : ℝ) (k : Slot) (m : ℕ) : Prop :=
  let s := (k.row m).1
  MixedRow A s (k.row m).2 ∧ A^3/(s.prod:ℝ) ≤ bot s

private def mixRight {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (flag : Bool) (l : ℕ) : Prop :=
  col b l≠[] ∧ A<(top (col b l):ℝ) ∧ after (fixed w.checked k) (col b l)=flag

private def mixTerm {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) (k : Slot) (f : Bool) (high : Bool) :=
  let s i := (k.row i).1
  let h i := (k.row i).2
  let cutoff i : ℝ := if high then bot (s i) else A^3/((s i).prod:ℝ)
  let cs := fiveCuts s h (col b) (fun l => w.level (markOf b l)) w.checked (fixed w.checked k) f
    cutoff (fun i => top (h i)) (fun j => top (col b j)) (fun j => bot (col b j))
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
    (hk : k≠.front) (valid : k.valid m) (hd : 0<w.level (markOf b l))
    (os : (k.row m).1.Pairwise (· > ·)) (oh : (k.row m).2.Pairwise (· > ·))
    (oc : (col b l).Pairwise (· > ·)) :
    (mixTerm w A k flag true).value m l - (mixTerm w A k flag false).value m l =
      bit (col b l≠[] ∧ after (fixed w.checked k) (col b l)=flag ∧ core w A k m l) := by
  obtain ⟨ns,nh,preFlag⟩ := mix_shape w.checked hk valid
  have sp := rowProd_pos k m
  have necessary (nc : col b l≠[]) (f : after (fixed w.checked k) (col b l)=flag)
      (core' : core w A k m l) : mixLeft A k m ∧ mixRight w A k flag l := by
    have ⟨mr,qlo,crossed⟩ := (mixed_route (assemble (k.row m).1 (col b l) (k.row m).2) nc nh).mp core'.1
    have order := (ordered_three ns nc nh os oc oh).mp core'.2.1
    have hkey : A^3/(((k.row m).1.prod:ℕ):ℝ) ≤ top (col b l) :=
      (div_le_iff₀ sp).mpr (by simpa only [assemble,mul_comm] using crossed)
    exact ⟨⟨mr,hkey.trans (by exact_mod_cast order.1.le)⟩,nc,qlo,f⟩
  by_cases h : mixLeft A k m ∧ mixRight w A k flag l
  · have ⟨hl,hr⟩ := h
    have he := mixed_mask_exact A (fun i => (k.row i).1) (fun i => (k.row i).2) (col b)
      (fun l => w.level (markOf b l)) w.checked (fixed w.checked k) flag m l hd preFlag hr.2.2
      hl.1 hr.2.1 hr.1 ns nh os oc oh sp hl.2
    simp only [mixTerm,guarded,MaskTerm.value,bit,hl,hr,if_true,one_mul,Bool.false_eq_true,
      if_false,true_and,hr.2.2] 
    have gate : (col b l≠[] ∧ core w A k m l) ↔ core w A k m l := and_iff_right hr.1
    simp only [gate]
    by_cases yes : core w A k m l
    · have he' : routedParts A (k.row m).1 (col b l) (k.row m).2 ∧ _ := yes
      rw [if_pos yes]
      exact he.trans (if_pos he')
    · rw [if_neg yes]
      exact he.trans (if_neg (show ¬(routedParts A (k.row m).1 (col b l) (k.row m).2 ∧ _) from yes))
  · have rhs : ¬(col b l≠[] ∧ after (fixed w.checked k) (col b l)=flag ∧ core w A k m l) :=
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
    (Dpos : colGuard w l → 0<w.level (markOf b l)) :
    ((slotTerms w A k).map (fun t => t.value m l)).sum=bit (w.cell A k m l) := by
  simp only [slotTerms,List.map_map,Function.comp_def,restrict_value,List.sum_map_mul_left,
    cell_guards,bit_and,mul_assoc]
  by_cases row : rowGuard w k m
  · by_cases col' : colGuard w l
    · have hd := Dpos col'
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
        by_cases nc : col b l=[] <;> cases flag : after (fixed w.checked k) (col b l) <;>
          simp [bit,nc]
    · simp only [bit,col',if_false,zero_mul,mul_zero]
  · simp only [bit,row,if_false,zero_mul]

def allTerms {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :=
  slotTerms w A .front ++ slotTerms w A .one ++ slotTerms w A .two

theorem allTerms_length {X : ℝ} {b : Bool} (w : Axes X b) (A : ℝ) :
    (allTerms w A).length=13 := by simp [allTerms,slotTerms_count]

/-- The complete physical coefficient mask at (m,l) is the sum of thirteen
terms. This covers the full input domain, with no division by zero or assumed
nonempty row/column at rejected coordinates. -/
theorem allTerms_exact {X : ℝ} (hX : 1<X) (b upper : Bool) (m l : ℕ) :
    let w := paperAxes X b upper
    let A := X^(alpha/3)
    ((allTerms w A).map (fun t => t.value m l)).sum =
      bit (∃ k, w.cell A k m l) := by
  let w := paperAxes X b upper
  let A := X^(alpha/3)
  change ((allTerms w A).map _).sum=_
  have hd (hc : colGuard w l) : 0<w.level (markOf b l) :=
    zero_lt_one.trans_le (level_bounds hX (paper_level hX b upper hc.2.1 hc.2.2.1)).2.1
  have alt : (∃ k, w.cell A k m l) ↔ w.cell A .front m l ∨ w.cell A .one m l ∨ w.cell A .two m l := by
    constructor
    · rintro ⟨k,h⟩
      cases k with
      | front => exact .inl h
      | one => exact .inr (.inl h)
      | two => exact .inr (.inr h)
    · rintro (h|h|h) <;> exact ⟨_,h⟩
  change _ = bit (∃ k, w.cell A k m l)
  simp only [allTerms,List.map_append,List.sum_append,slotTerms_exact w A _ m l hd,bit,alt]
  have dis (i j) (h : w.cell A i m l) (h' : w.cell A j m l) := w.disjoint_slots h h'
  split_ifs <;> norm_num <;> grind

end
end LegendreP2.NestedGeometry
