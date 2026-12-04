module

public import LegendreP2.GreavesWeight
public import LegendreP2.JointMass

@[expose] public section

namespace LegendreP2.Joint
open Finset
noncomputable section
open scoped Classical

/-- A later mark can be dropped once two smaller primes already pay the entire debit. -/
def paidBefore (P : Finset ℕ) (τ : ℕ→ℝ) (T : ℝ) (p : ℕ) : Prop :=
  ∃ q∈P, ∃ r∈P, q<r ∧ r<p ∧ τ q+τ r < T

noncomputable def mark (P : Finset ℕ) (τ : ℕ→ℝ) (J Y : ℝ) (p : ℕ) : ℝ :=
  if paidBefore P τ (J-Y) p then 0 else Greaves.charge P τ (J-2*Y) Y p

theorem mark_nonneg {P : Finset ℕ} {τ : ℕ→ℝ} {J Y : ℝ} (hr : ∀ q∈P,J-2*Y≤τ q) (p : ℕ) :
    0≤mark P τ J Y p := by unfold mark; split <;> first | rfl | exact Greaves.charge_nonneg hr p

theorem mark_threshold {P : Finset ℕ} {τ : ℕ→ℝ} {J Y : ℝ}
    (hc : 3≤P.card) (hy : 0≤Y) (mono : MonotoneOn τ (P:Set ℕ))
    (hr : ∀ q∈P,J-2*Y≤τ q) (hs : ∑ p∈P,τ p≤J) :
    3*Y-J≤∑ p∈P,mark P τ J Y p := by
  let a:=P.min' (card_pos.mp (by omega : 0<P.card))
  have ha : a∈P:=min'_mem _ _
  have least (i : ℕ) (hi : i∈P) : a≤ i:=min'_le _ _ hi
  have ec : (P.erase a).card=P.card-1:=card_erase_of_mem ha
  let b:=(P.erase a).min' (card_pos.mp (by omega : 0<(P.erase a).card))
  obtain ⟨ba,hb⟩ := mem_erase.mp (show b∈P.erase a from min'_mem _ _)
  have ab := lt_of_le_of_ne (least b hb) ba.symm
  have next (i : ℕ) (hi : i∈P) (ne : i≠a) : b≤ i:=min'_le _ _ (mem_erase.mpr ⟨ne,hi⟩)
  by_cases near : τ a+τ b<J-Y
  · have nob (p : ℕ) (lp : p≤b) : ¬paidBefore P τ (J-Y) p := by
      rintro ⟨q,hq,r,hr',qr,rp,_⟩
      have ne : r≠a := ne_of_gt ((least q hq).trans_lt qr)
      have := next r hr' ne
      omega
    have aY : τ a<Y := by linarith [mono ha hb ab.le,hr a ha]
    have bY : τ b<Y := by linarith [hr a ha]
    have as : P.filter (·<a)=∅ := filter_eq_empty_iff.mpr fun q hq hl=>(least q hq).not_gt hl
    have bs : P.filter (·<b)={a} := by
      ext u; simp only [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hu,lt⟩; by_contra ne; exact (next u hu ne).not_gt lt
      · rintro rfl;exact ⟨ha,ab⟩
    have va : mark P τ J Y a=Y-τ a := by simp [mark,nob a ab.le,Greaves.charge,aY,as]
    have vb : mark P τ J Y b=τ a-(J-2*Y) := by
      simp only [mark,if_neg (nob b le_rfl),Greaves.charge,if_pos bY,bs,prod_singleton]
      rw [min_eq_right ((div_le_one (by linarith)).mpr (by linarith))]
      field_simp [show Y-τ b ≠ 0 by linarith]
    have sub : ({a,b}:Finset ℕ)⊆P:=insert_subset ha (singleton_subset_iff.mpr hb)
    have pair := sum_le_sum_of_subset_of_nonneg (f:=mark P τ J Y) sub (fun p hp _=>mark_nonneg hr p)
    rw [sum_pair ab.ne,va,vb] at pair
    linarith
  · have no (p : ℕ) : ¬paidBefore P τ (J-Y) p := by
      rintro ⟨q,hq,r,hr',qr,_,sr⟩
      have neq := ne_of_gt ((least q hq).trans_lt qr)
      linarith only [near,sr,mono ha hq (least q hq),mono hb hr' (next r hr' neq)]
    simpa only [mark,if_neg (no _)] using Greaves.three_paid hc hy mono hr hs

theorem mark_le_raw {P : Finset ℕ} {τ : ℕ→ℝ} {J Y k : ℝ} {p : ℕ}
    (hr : ∀ q∈P,J-2*Y≤τ q) (hp : k≤τ p) (hk : k≤Y) : mark P τ J Y p≤Y-k := by
  unfold mark Greaves.charge
  split_ifs with gone ht
  · linarith
  · have bound : (∏ q∈P.filter (·<p),min 1 ((τ q-(J-2*Y))/(Y-τ p))) ≤ 1 := by
      apply prod_le_one₀
      · intro q hq;apply le_min (by norm_num); exact div_nonneg (by linarith [hr q (mem_filter.mp hq).1]) (by linarith)
      · intro q _;exact min_le_left .. 
    nlinarith only [mul_le_mul_of_nonneg_left bound (by linarith : 0≤Y-τ p),hp]
  · linarith

theorem mark_le_one {P : Finset ℕ} {τ : ℕ→ℝ} {J Y : ℝ} {q p : ℕ}
    (hr : ∀ t∈P,J-2*Y≤τ t) (hq : q∈P) (qp : q<p) : mark P τ J Y p≤τ q-(J-2*Y) := by
  have non := hr q hq
  unfold mark Greaves.charge
  split_ifs with gone ht
  · linarith
  · let S:=P.filter (·<p)
    let f:=fun u=>min 1 ((τ u-(J-2*Y))/(Y-τ p))
    have mem : q∈S := mem_filter.mpr ⟨hq,qp⟩
    have bounded (u : ℕ) (hu : u∈S) : 0≤f u :=
      le_min (by norm_num) (div_nonneg (by linarith [hr u (mem_filter.mp hu).1]) (by linarith))
    have h : (∏ u∈S.erase q,f u) ≤ 1 := prod_le_one₀
      (fun u hu=>bounded u (mem_of_mem_erase hu)) (fun _ _=>min_le_left ..)
    have prod : ∏ u∈S,f u ≤ f q := by
      rw [←mul_prod_erase _ _ mem]
      simpa using mul_le_mul_of_nonneg_left h (bounded q mem)
    exact (mul_le_mul_of_nonneg_left (prod.trans (min_le_right ..)) (by linarith)).trans_eq
      (by field_simp [show Y-τ p≠0 by linarith])
  · linarith

/-- The block state bounds exactly the retained mark. Its whole set of medium
primes may be replaced by any earlier cutoff meeting the two score bounds. -/
theorem mark_le_actual {m p : ℕ} {B : Finset ℕ} {J Y k v : ℝ} (τ w : ℕ→ℝ)
    (rough : ∀ q∈m.primeFactors,J-2*Y≤τ q) (hp : k≤τ p) (hk : k≤Y)
    (processed : ∀ q∈hits B m, q∈m.primeFactors ∧ q<p ∧ τ q<v ∧ τ q-(J-2*Y)≤w q)
    (low : 2*v≤J-Y) : mark m.primeFactors τ J Y p ≤ actual B w m (Y-k) := by
  let S:=hits B m
  change _ ≤ (if S.card=0 then 1 else 0)*(Y-k)+(if S.card=1 then ∑ q∈S,w q else 0)
  rcases Nat.lt_trichotomy S.card 1 with z|one|many
  · simp only [show S.card=0 by omega,if_true,one_mul,zero_ne_one,if_false,add_zero]
    exact mark_le_raw rough hp hk
  · obtain ⟨q,eq⟩ := card_eq_one.mp one
    have hq : q∈S := by simp [eq]
    obtain ⟨mem,qp,_,wt⟩ := processed q hq
    rw [eq];simp only [card_singleton,one_ne_zero,if_false,zero_mul,if_true,sum_singleton,zero_add]
    exact (mark_le_one rough mem qp).trans wt
  · obtain ⟨q,hq,r,hr,neq⟩ := Finset.one_lt_card.mp many
    obtain ⟨qp,qsmall,qv,_⟩ := processed q hq
    obtain ⟨rp,rsmall,rv,_⟩ := processed r hr
    have gone : paidBefore m.primeFactors τ (J-Y) p := by
      rcases lt_or_gt_of_ne neq with h|h
      · exact ⟨q,qp,r,rp,h,rsmall,by linarith⟩
      · exact ⟨r,rp,q,qp,h,qsmall,by linarith⟩
    simp [mark,gone,show S.card≠0 by omega,show S.card≠1 by omega]

end
end LegendreP2.Joint
