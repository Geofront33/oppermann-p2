module

public import LegendreP2.NestedPhysical

@[expose] public section

namespace LegendreP2.NestedGeometry

open scoped Classical BigOperators
open Finset
noncomputable section

def index (i : ℕ×ℕ) := (i.1.log2,i.2.log2)
def grid (X : ℝ) := axis X 0.38 ×ˢ axis X 0.70
def band (k : ℕ) := Ico (2^k) (2*2^k)

private theorem band_iff {i k : ℕ} (hi : 0 < i) : i ∈ band k ↔ i.log2=k := by
  rw [Nat.log2_eq_iff hi.ne']
  simp only [band,mem_Ico,pow_succ,Nat.mul_comm]

theorem cell_grid {X : ℝ} (hX : 1<X) (hlog : 8900 ≤ Real.log X) {b upper : Bool} {i : ℕ×ℕ}
    (hi : i∈Cells X b upper) : index i∈grid X := by
  have ⟨m,l,_,geo⟩ := live_facts hX ((mem_cells hX ..).mp hi)
  obtain ⟨_,gM,_,_,gL⟩ := geo i.1 i.2 le_rfl le_rfl
  obtain ⟨a,c,_⟩ := dyadic_axes m l hX hlog gM gL
  exact mem_product.mpr ⟨a,c⟩

theorem fibre_eq {X : ℝ} (hX : 1<X) (b upper : Bool) (k : ℕ×ℕ) :
    (Cells X b upper).filter (fun i => index i=k)=
      (band k.1 ×ˢ band k.2).filter (fun i => Live X b upper i.1 i.2) := by
  ext i
  simp only [mem_filter,mem_cells hX,mem_product]
  constructor
  · rintro ⟨h,eq⟩
    have fact := live_facts hX h
    exact ⟨⟨(band_iff fact.1).mpr (congrArg Prod.fst eq),
      (band_iff fact.2.1).mpr (congrArg Prod.snd eq)⟩,h⟩
  · rintro ⟨⟨hm,hl⟩,h⟩
    have fact := live_facts hX h
    exact ⟨h,Prod.ext ((band_iff fact.1).mp hm) ((band_iff fact.2.1).mp hl)⟩

private theorem list_grid (ts : List α) (I : Finset β) (w : α → β → ℂ) :
    (ts.map (fun t => ∑ i ∈ I, w t i)).sum=∑ i ∈ I,(ts.map (fun t => w t i)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

private theorem list_norm_le (ts : List α) (w : α → ℂ) (S : ℝ) (h : ∀ t ∈ ts, ‖w t‖ ≤ S) :
    ‖(ts.map w).sum‖ ≤ (ts.length:ℝ)*S := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (norm_add_le ..).trans (by
      linarith only [h t List.mem_cons_self,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))])

def ceilingError (X : ℝ) := (0.19*Real.log X)^5*(100*(1+Real.log X)*X^beta)

theorem box_sum_bound {X : ℝ} (hX : 1<X) (hlog : 8900 ≤ Real.log X) (b upper : Bool)
    {e : ℕ} (he : 1 ≤ e) (hecap : (e:ℝ) ≤ X^(0.009:ℝ)) {u v : ℝ}
    (hu : X/2 ≤ u ∧ u ≤ 2*X) (hv : X/2 ≤ v ∧ v ≤ 2*X)
    (W : ℕ → ℂ) (hW : ∀ p, ‖W p‖ ≤ 1) (k : ℕ×ℕ) :
    ‖∑ i ∈ (Cells X b upper).filter (fun i => index i=k), entry b W u v e i.1 i.2‖ ≤
      13*ceilingError X := by
  rw [fibre_eq hX]
  let J := band k.1 ×ˢ band k.2
  let T := allTerms (paperAxes X b upper) (X^(alpha/3))
  let F (t : MaskTerm) := ∑ i ∈ J, entry b W u v e i.1 i.2*t.value i.1 i.2
  have hp : 0≤ceilingError X := by
    have logp := Real.log_nonneg hX.le
    have hx := zero_lt_one.trans hX
    unfold ceilingError; positivity
  by_cases live : ∃ i ∈ J, Live X b upper i.1 i.2
  · obtain ⟨i,hJ,active⟩ := live
    obtain ⟨mpos,lpos,_,geo⟩ := live_facts hX active
    obtain ⟨hm,hl⟩ := mem_product.mp hJ
    have ⟨gD,gM,gP,gB,gL⟩ := geo (2^k.1) (2^k.2) (mem_Ico.mp hm).1 (mem_Ico.mp hl).1
    have term (t : MaskTerm) : ‖F t‖ ≤ ceilingError X := by
      let a m := parity (factors m)*t.row m
      let c l := (W (markOf b l)*parity (col b l))*t.col l
      have ha m (_ : m∈band k.1) : ‖a m‖ ≤ 1 := by simp [a,parity_norm,t.rowBound]
      have hc l (_ : l∈band k.2) : ‖c l‖ ≤ 1 := by
        simp only [c,norm_mul,parity_norm,mul_one]
        exact mul_le_one₀ (hW _) (norm_nonneg _) (t.colBound l)
      have h := Comparison.nested_floor_with_cuts_sharp (M:=2^k.1) (L:=2^k.2) (by positivity)
        (by positivity) hX.le hlog he hecap gB gD gP gM hu hv t.cuts t.count a c ha hc
      apply le_trans (le_of_eq ?_) h
      congr 1
      unfold F J
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro l _
      simp only [entry,MaskTerm.value,a,c]
      ring
    have ident : (∑ i ∈ J.filter (fun i => Live X b upper i.1 i.2),entry b W u v e i.1 i.2) =
        (T.map F).sum := by
      rw [sum_filter]
      symm
      calc
        _ = ∑ i ∈ J, entry b W u v e i.1 i.2*(T.map (fun t => t.value i.1 i.2)).sum := by
          rw [list_grid]
          apply sum_congr rfl
          intro i _
          exact List.sum_map_mul_left ..
        _ = _ := by
          apply sum_congr rfl
          intro i _
          have eq := allTerms_exact hX b upper i.1 i.2
          change (T.map _).sum = bit (Live X b upper i.1 i.2) at eq
          rw [eq]
          by_cases h : Live X b upper i.1 i.2 <;> simp only [bit,h,if_true,if_false,mul_one,mul_zero]
    rw [show band k.1 ×ˢ band k.2=J from rfl,ident]
    simpa only [T,allTerms_length,Nat.cast_ofNat] using list_norm_le T F _ (fun t _ => term t)
  · have empty : J.filter (fun i => Live X b upper i.1 i.2)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact live ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    rw [show band k.1 ×ˢ band k.2=J from rfl,empty]
    simp [hp]

def oneWeightBudget (X : ℝ) :=
  (0.38*Real.log X)*(0.70*Real.log X)*(13*ceilingError X)

/-- Complete ordinary-divisor remainder for any one of the three sieve
weights, at fixed presieve divisor e. The sum on the left is over the
concrete numerical source (p,d) and includes the Möbius sign. -/
theorem sourceError_bound {X : ℝ} (hX : 1<X) (hlog : 8900 ≤ Real.log X)
    (b upper : Bool) {e : ℕ} (he : 1 ≤ e) (hecap : (e:ℝ) ≤ X^(0.009:ℝ)) {u v : ℝ}
    (hu : X/2 ≤ u ∧ u ≤ 2*X) (hv : X/2 ≤ v ∧ v ≤ 2*X)
    (W : ℕ → ℂ) (hW : ∀ p, ‖W p‖ ≤ 1) :
    ‖sourceError X b upper W u v e‖ ≤ oneWeightBudget X := by
  rw [source_reindex hX]
  have hp : 0 ≤ Real.log X := Real.log_nonneg hX.le
  have hE : 0≤ceilingError X := by
    have hx := zero_lt_one.trans hX
    unfold ceilingError; positivity
  have hg : ((grid X).card:ℝ) ≤ (0.38*Real.log X)*(0.70*Real.log X) := by
    have f (a : ℝ) (ha : 0≤a) : ((axis X a).card:ℝ) ≤ a*Real.log X := by
      simpa [axis] using Nat.floor_le (mul_nonneg ha hp)
    simp only [grid,card_product,Nat.cast_mul]
    exact mul_le_mul (f _ (by norm_num)) (f _ (by norm_num)) (Nat.cast_nonneg _) (by positivity)
  rw [← Finset.sum_fiberwise_of_maps_to (g:=index) (t:=grid X) (fun _ hi => cell_grid hX hlog hi)]
  calc
    _ ≤ ∑ k ∈ grid X, ‖∑ i ∈ (Cells X b upper).filter (fun i => index i=k),entry b W u v e i.1 i.2‖ := norm_sum_le ..
    _ ≤ ∑ _k ∈ grid X, 13*ceilingError X := sum_le_sum (fun k _ => box_sum_bound hX hlog b upper he hecap hu hv W hW k)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,oneWeightBudget]
      exact mul_le_mul_of_nonneg_right hg (by positivity)

end
end LegendreP2.NestedGeometry
