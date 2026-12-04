module

public import LegendreP2.GreavesBank
public import LegendreP2.GreavesSymmetric

@[expose] public section

namespace LegendreP2.Greaves.Bank
open Finset FiniteSieve FiniteTriangle MarkBuckets Cutpoints
noncomputable section

def scale : ℕ := 2^27
def lowMass (count total : ℕ) := (total-count)/scale
def highMass (total : ℕ) := Elementary.up total scale

private theorem up_le (L : ℕ) {p : ℕ} (pp : 0<p) :
    (Elementary.up L p:ℝ)≤(L:ℝ)/p+1 := by
  have t : Elementary.up L p*p≤L+p := (Nat.div_mul_le_self (L+p-1) p).trans (by omega)
  have h : (Elementary.up L p:ℝ)≤((L:ℝ)+p)/p :=
    (le_div_iff₀ (by exact_mod_cast pp : 0<(p:ℝ))).mpr (by exact_mod_cast t)
  simpa [add_div,div_self (by exact_mod_cast pp.ne' : (p:ℝ)≠0)] using h

private theorem bounds {a b : ℕ} (hb : b≤2816) :
    let pair := numbers a b
    (lowMass pair.1 pair.2:ℝ) ≤ Grid.Q*∑p∈bucket a b,(p:ℝ)⁻¹ ∧
      (Grid.Q:ℝ)*(∑p∈bucket a b,(p:ℝ)⁻¹)≤highMass pair.2 := by
  rw [numbers_eq hb]
  let B := bucket a b
  let S := ∑p∈B,(p:ℝ)⁻¹
  let N := ∑p∈B,Elementary.up (2^70) p
  have below := sum_le_sum (s:=B) (fun p hp => up_real (2^70) p (mem_filter.mp hp).2.1.pos)
  have above := sum_le_sum (s:=B) (fun p hp=>up_le (2^70) (mem_filter.mp hp).2.1.pos)
  push_cast at below above
  have l : (N:ℝ)≤2^70*S+B.card := by
    dsimp [N,S];push_cast;norm_num; simpa [mul_sum,div_eq_mul_inv,nsmul_eq_mul,Finset.sum_add_distrib] using above
  have u : (2:ℝ)^70*S≤N := by
    dsimp [N,S];push_cast;norm_num;simpa [mul_sum,div_eq_mul_inv] using below
  have sp : 0≤S := sum_nonneg fun _ _=>by positivity
  change (lowMass B.card N:ℝ)≤Grid.Q*S ∧ (Grid.Q:ℝ)*S≤highMass N
  have sc : 0<(scale:ℝ) := by norm_num [scale]
  constructor
  · by_cases h : B.card≤N
    · have div : ((lowMass B.card N):ℝ)≤((N:ℝ)-B.card)/scale := by
        rw [←Nat.cast_sub h]; apply (le_div_iff₀ sc).mpr
        exact_mod_cast Nat.div_mul_le_self (N-B.card) scale
      apply div.trans;apply (div_le_iff₀ sc).mpr;norm_num [scale,Grid.Q] at l ⊢;linarith
    · simp [lowMass,Nat.sub_eq_zero_of_le (by omega : N≤B.card),mul_nonneg (Nat.cast_nonneg _) sp]
  · apply le_trans _ (up_real N scale (by decide))
    apply (le_div_iff₀ sc).mpr;norm_num [Grid.Q,scale] at u ⊢;linarith

/-- A verified small block spanning any number of adjacent entries from the
complete 2²² prime bank. The caller certifies the two integral endpoints. -/
def group (a b X U : ℕ) : Group :=
  let v := numbers a b
  let lo := Elementary.enclose Grid.Q X (lowMass v.1 v.2) (highMass v.2)
  ⟨b,v.1,fun j=>(lo j).1,hiCoeff Grid.Q U (highMass v.2)⟩

theorem group_certificate {a b X U top : ℕ} (b0 : 0<b) (bb : b≤2816) (hx : 0<X)
    (left : X^128≤2^a) (right : 2^b≤U^128) :
    GroupCertificate Grid.Q top (bucket a b) (group a b X U) 1 := by
  have lu : edge b≤(U:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=128) (by decide) (Nat.cast_nonneg _)
    rw [edge,←Real.rpow_mul_natCast (by norm_num)]
    norm_num only [Nat.cast_ofNat];rw [show (b:ℝ)/128*128=b by ring,Real.rpow_natCast]
    exact_mod_cast right
  have uu : 0<U := by
    by_contra! z;have e : U=0 := by omega
    simp [e] at right
  let B := bucket a b
  have px (p : ℕ) (hp : p∈B) : X≤p := Nat.cast_le.mp (((scored_iff _ _).mp left).trans (mem_filter.mp hp).2.2.1)
  have pu (p : ℕ) (hp : p∈B) : p≤U := Nat.cast_le.mp ((mem_filter.mp hp).2.2.2.le.trans lu)
  have pr (p : ℕ) (hp : p∈B) := (mem_filter.mp hp).2.1
  have bnd := bounds (a:=a) bb
  refine ⟨b0,?_,pr,fun p hp=>(scored_iff _ _).mpr (mem_filter.mp hp).2.2.2.le,?_⟩
  · intro _;simp only [group,numbers_eq bb];exact le_rfl
  · intro i _
    have low := (Elementary.reciprocal_enclose B (by decide : 0<Grid.Q) hx px bnd.1 bnd.2 i).1
    have hi := hiCoeff_sound B (by decide : 0<Grid.Q) uu (fun p hp=>(pr p hp).pos) pu bnd.2 i
    simpa [group] using And.intro low hi

/-- From the same bank, a direct upper bound on the previous sum of individual
43-bit ceilings in a marked cell. -/
def markedMass (k : ℕ) := let p:=numbers k (k+1); p.1+highMass p.2

theorem cell_le {k : ℕ} (hk : k+1≤2816) : cellMass Grid.Q k≤markedMass k := by
  let B := bucket k (k+1)
  have t := sum_le_sum (s:=B) (fun p hp=>up_le Grid.Q (mem_filter.mp hp).2.1.pos)
  have b := (bounds (a:=k) hk).2
  have e : (cellMass Grid.Q k:ℝ)=(∑ p∈B,(Elementary.up Grid.Q p:ℝ)) := by simp [cellMass,B]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [e]
  unfold markedMass
  push_cast;rw [show (numbers k (k+1)).1=B.card by rw [numbers_eq hk]]
  have t' : (∑p∈B,(Elementary.up Grid.Q p:ℝ)) ≤ (B.card:ℝ)+Grid.Q*(∑p∈B,(p:ℝ)⁻¹) := by
    simpa [Finset.sum_add_distrib,mul_sum,div_eq_mul_inv,nsmul_eq_mul,add_comm] using t
  exact t'.trans (add_le_add_right b _)

end
end LegendreP2.Greaves.Bank
