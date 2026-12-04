module

public import LegendreP2.GreavesWheelInputs

@[expose] public section
namespace LegendreP2.Greaves.Wheel.Full
open Finset FiniteSieve
open SimdWords (digit radix)
set_option maxRecDepth 16000
set_option maxHeartbeats 350000
attribute [local irreducible] primes classes points

private theorem in_classes (W : ℕ) (P : Finset ℕ) (r : ℤ) (hr : r∈(residues W P).image (fun v : ℕ=>(v:ℤ))) : 0≤r ∧ r<(W:ℤ) := by
  obtain ⟨v,h,rfl⟩:=mem_image.mp hr
  exact ⟨by positivity,by exact_mod_cast mem_range.mp (mem_filter.mp h).1⟩

theorem classes_range (r : ℤ) (hr : r∈classes) : 0≤r ∧ r<(2310:ℤ) := by
  unfold classes at hr
  exact in_classes 2310 primes r hr

private theorem tile_origin (W : ℕ) (R : Finset ℤ) (hr : ∀r∈R,0≤r) (k : ℤ)
    (hk : k∈tile W R) : -(W:ℤ)≤k := by
  unfold tile at hk
  obtain ⟨⟨r,j⟩,h,e⟩:=mem_image.mp hk
  obtain ⟨rr,jj⟩:=mem_product.mp h
  have sr:=hr r rr
  simp only [threePeriods,mem_insert,mem_singleton] at jj
  change r+j*W=k at e
  rcases jj with rfl|rfl|rfl <;> simp at e <;> omega

private theorem twice_bound (W : ℕ) (R : Finset ℤ) (hr : ∀r∈R,0≤r) (lim : W≤2311) (k : ℤ) (h : k∈tile W R) : -(4622:ℤ)≤2*k := by
  have s:=tile_origin W R hr k h
  omega

private theorem of_tile {Q R : Finset ℤ} {W : ℕ} (e : Q=tile W R)
    (hr : ∀r∈R,0≤r) (lim : W≤2311) (k : ℤ) (h : k∈Q) : -(4622:ℤ)≤2*k := by
  subst Q
  exact twice_bound W R hr lim k h

private theorem points_tile : points=tile 2310 classes := by unfold points;rfl

theorem locations : ∀k∈points,-(4622:ℤ)≤2*k := @of_tile points classes 2310 points_tile
  (fun r e=>(classes_range r e).1) (show 2310≤2311 by decide)

private theorem residues_card (W : ℕ) (P : Finset ℕ) :
    ((residues W P).image (fun r : ℕ=>(r:ℤ))).card≤W :=
  Finset.card_image_le.trans ((card_le_card (filter_subset _ _)).trans_eq (card_range W))

private theorem tile_card (W : ℕ) (R : Finset ℤ) : (tile W R).card≤R.card*3 := by
  unfold tile
  apply Finset.card_image_le.trans_eq
  rw [card_product,show threePeriods.card=3 by decide +kernel]

private theorem cap_aux (W : ℕ) (P : Finset ℕ) (R : Finset ℤ)
    (limit : W≤2310) (eq : (residues W P).image (fun v : ℕ=>(v:ℤ))=R) :
    (4622+2)*((tile W R).card+2)<radix := by
  have r:=residues_card W P
  rw [eq] at r
  have t:=tile_card W R
  have s : (tile W R).card+2≤2310*3+2 := by omega
  exact (Nat.mul_le_mul_left 4624 s).trans_lt (by decide +kernel)

private theorem as_named {Q R : Finset ℤ} {W : ℕ} (e : Q=tile W R) (h : (4622+2)*((tile W R).card+2)<radix) : (4622+2)*(Q.card+2)<radix := by subst Q;exact h

theorem capacity : (4622+2)*(points.card+2)<radix := by
  exact @as_named points classes 2310 points_tile (@cap_aux 2310 primes classes (by decide) (by unfold classes;rfl))

end LegendreP2.Greaves.Wheel.Full
