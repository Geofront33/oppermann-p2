module

public import LegendreP2.NestedMask

@[expose] public section

namespace LegendreP2.NestedGeometry

noncomputable section
open scoped Classical BigOperators
open Finset

def Live (X : ℝ) (b upper : Bool) (m l : ℕ) := ∃ k, (paperAxes X b upper).cell (X^(alpha/3)) k m l

def Cells (X : ℝ) (b upper : Bool) : Finset (ℕ×ℕ) :=
  ((Icc 1 ⌊X^G⌋₊) ×ˢ (Icc 1 ⌊X^G⌋₊)).filter (fun i => Live X b upper i.1 i.2)

def Sources (X : ℝ) (b upper : Bool) : Finset (ℕ×ℕ) :=
  ((Icc 1 ⌊X^G⌋₊) ×ˢ (Icc 1 ⌊X^G⌋₊)).filter (fun i => Source X b upper i.1 i.2)

theorem Routed.source {X : ℝ} {b upper : Bool} (z : Routed (X^(alpha/3)) b)
    (acc : (paperAxes X b upper).accepts z) : Source X b upper z.p z.xs.prod := by
  have prime : b=true → z.p.Prime := by rintro rfl; exact z.mark.1
  obtain ⟨mk,op,supp⟩ := acc
  unfold Source
  rw [factors_prod z.ord z.primes]
  exact ⟨prod_pos (fun q h => (z.primes q h).one_le),prime,mk,op,z.ord,supp⟩

theorem live_facts {X : ℝ} (hX : 1<X) {b upper : Bool} {m l : ℕ} (hlive : Live X b upper m l) :
    0<m ∧ 0<l ∧ Source X b upper (readPair b (m,l)).1 (readPair b (m,l)).2 ∧
      (∀ M N : ℕ, M≤m → N≤l → (M:ℝ)*N ≤ X^G ∧ (M:ℝ) ≤ X^(alpha+u) ∧
        ((M:ℝ)*N)*M ≤ X^(4*alpha/3+G) ∧ ((M:ℝ)*N)*(max M N:ℕ) ≤ (X^beta)^2 ∧ (N:ℝ) ≤ X^vmax) := by
  obtain ⟨k,h⟩ := hlive
  obtain ⟨z,acc,co,_⟩ := ((paperAxes X b upper).cell_iff ..).mp h
  have src := z.source acc
  obtain ⟨z',_,hp,dd,geom⟩ := source_geometry hX src
  have same := Routed.ext_modulus hp dd
  subst z'
  have hm : z.coords.1=m := congrArg Prod.fst co
  have hl : z.coords.2=l := congrArg Prod.snd co
  have number := z.number_pos
  rw [←show z.coords.1*z.coords.2=z.number from z.modulus, hm,hl] at number
  have pos : 0<m ∧ 0<l := by constructor <;> by_contra! hn <;> simp [Nat.eq_zero_of_le_zero hn] at number
  have read := z.readPair_coords
  rw [co] at read
  rw [read]
  exact ⟨pos.1,pos.2,src,by simpa [hm,hl] using geom⟩

theorem mem_cells {X : ℝ} (hX : 1<X) (b upper : Bool) (i : ℕ×ℕ) :
    i ∈ Cells X b upper ↔ Live X b upper i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨hm,hl,_,geo⟩ := live_facts hX h
  have hd := (geo i.1 i.2 le_rfl le_rfl).1
  have h₁ : (1:ℝ) ≤ i.1 := by exact_mod_cast hm
  have h₂ : (1:ℝ) ≤ i.2 := by exact_mod_cast hl
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hm,Nat.le_floor (by nlinarith only [hd,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg i.1)])⟩,
    mem_Icc.mpr ⟨hl,Nat.le_floor (by nlinarith only [hd,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg i.2)])⟩⟩

theorem mem_sources {X : ℝ} (hX : 1<X) (b upper : Bool) (i : ℕ×ℕ) :
    i ∈ Sources X b upper ↔ Source X b upper i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨z,acc,hp,dd,geo⟩ := source_geometry hX h
  have pd := (geo z.coords.1 z.coords.2 le_rfl le_rfl).1
  have hg : (i.1:ℝ)*i.2 ≤ X^G := by
    have he := z.modulus
    rw [hp,dd] at he
    exact_mod_cast (show ((i.1*i.2:ℕ):ℝ) ≤ X^G by rw [← he]; exact_mod_cast pd)
  have nh := z.number_pos
  change 0<z.p*z.xs.prod at nh
  rw [hp,dd] at nh
  have p : 0 < i.1 ∧ 0 < i.2 := by constructor <;> by_contra! hn <;> simp [Nat.eq_zero_of_le_zero hn] at nh
  have h₁ : (1:ℝ) ≤ i.1 := by exact_mod_cast p.1
  have h₂ : (1:ℝ) ≤ i.2 := by exact_mod_cast p.2
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨p.1,Nat.le_floor (by nlinarith only [hg,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg i.1)])⟩,
    mem_Icc.mpr ⟨p.2,Nat.le_floor (by nlinarith only [hg,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg i.2)])⟩⟩

theorem decode_image {X : ℝ} (hX : 1<X) (b upper : Bool) :
    (Cells X b upper).image (readPair b) = Sources X b upper := by
  ext i
  rw [mem_image,mem_sources hX,source_iff_cells hX]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨k,hk⟩ := (mem_cells hX ..).mp hj
    exact ⟨k,j.1,j.2,hk,rfl⟩
  · rintro ⟨k,m,l,h,eq⟩
    exact ⟨(m,l),(mem_cells hX ..).mpr ⟨k,h⟩,eq⟩

theorem decode_injOn {X : ℝ} (hX : 1<X) (b upper : Bool) :
    Set.InjOn (readPair b) (Cells X b upper) := by
  intro i hi j hj eq
  obtain ⟨k,hk⟩ := (mem_cells hX ..).mp hi
  obtain ⟨k',hk'⟩ := (mem_cells hX ..).mp hj
  obtain ⟨z,_,co,_⟩ := ((paperAxes X b upper).cell_iff ..).mp hk
  obtain ⟨z',_,co',_⟩ := ((paperAxes X b upper).cell_iff ..).mp hk'
  change z.coords=i at co
  change z'.coords=j at co'
  rw [← co,← co',z.readPair_coords,z'.readPair_coords] at eq
  have zz := Routed.ext_modulus (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
  exact co.symm.trans ((congrArg Routed.coords zz).trans co')

def parity (ps : List ℕ) : ℂ := (-1:ℂ)^ps.length

theorem parity_norm (ps : List ℕ) : ‖parity ps‖=1 := by simp [parity,norm_pow]

theorem Routed.sign {A : ℝ} {b : Bool} (z : Routed A b) :
    parity (factors z.xs.prod)=parity (factors z.coords.1)*parity (col b z.coords.2) := by
  have ⟨ht,hd⟩ := read_row z.pieces z.ord z.primes
  have eq : factors z.coords.1=z.pieces.pre++z.pieces.suf := by rw [←ht,←hd,List.take_append_drop]; rfl
  rw [eq,z.readCol.2,factors_prod z.ord z.primes]
  have len : z.xs.length=(z.pieces.pre++z.pieces.suf).length+z.pieces.mid.length := by
    calc
      _ = (z.pieces.pre++z.pieces.mid++z.pieces.suf).length := congrArg List.length z.pieces.join
      _ = _ := by simp only [List.length_append]; omega
  simp only [parity,len,pow_add]

def sourceError (X : ℝ) (b upper : Bool) (W : ℕ → ℂ) (u v : ℝ) (e : ℕ) :=
  ∑ i ∈ Sources X b upper, W i.1 * parity (factors i.2) *
    (Bilinear.remainder u v ((e:ℝ)*i.1*i.2):ℂ)

def entry (b : Bool) (W : ℕ → ℂ) (u v : ℝ) (e m l : ℕ) :=
  parity (factors m) * (W (markOf b l)*parity (col b l)) * (Bilinear.remainder u v ((e:ℝ)*m*l):ℂ)

theorem source_reindex {X : ℝ} (hX : 1<X) (b upper : Bool) (W : ℕ → ℂ) (u v : ℝ) (e : ℕ) :
    sourceError X b upper W u v e = ∑ i ∈ Cells X b upper, entry b W u v e i.1 i.2 := by
  unfold sourceError
  rw [←decode_image hX b upper,Finset.sum_image (decode_injOn hX b upper)]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨k,hk⟩ := (mem_cells hX ..).mp hi
  obtain ⟨z,_,co,_⟩ := ((paperAxes X b upper).cell_iff ..).mp hk
  change z.coords=i at co
  rw [←co,z.readPair_coords,z.sign,entry,z.readCol.1]
  have mod : (e:ℝ)*z.p*z.xs.prod=(e:ℝ)*z.coords.1*z.coords.2 := by
    rw [mul_assoc,mul_assoc]
    congr 1
    exact_mod_cast z.modulus.symm
  rw [mod]
  ring

end
end LegendreP2.NestedGeometry
