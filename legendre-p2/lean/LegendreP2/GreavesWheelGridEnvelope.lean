module

public import LegendreP2.GreavesWheelNormalization

@[expose] public section

namespace LegendreP2.Greaves.Wheel
open Finset
noncomputable section
set_option maxHeartbeats 600000

def scaledNode (f : ℕ→ℕ) (k : ℕ) := (64-k%64)*f (k/64)+(k%64)*f (k/64+1)

private theorem scale_values (k : ℕ) (f : ℕ→ℕ) :
    64*Blend (fun i=>(f i:ℝ)) (k/64) ((k:ℝ)/64-(k/64:ℕ))=scaledNode f k := by
  have eq : (k:ℝ)=64*((k/64:ℕ):ℝ)+((k%64:ℕ):ℝ) := by
    exact_mod_cast (Nat.div_add_mod k 64).symm
  have rem : k%64≤64 := (Nat.mod_lt _ (by decide)).le
  unfold Blend scaledNode
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub rem]
  push_cast
  rw [show (k:ℝ)/64-(k/64:ℕ)=((k%64:ℕ):ℝ)/64 by linarith only [eq]]
  ring

theorem scale_node {W : ℕ} {R : Finset ℤ} {l u : ℕ→ℕ}
    (phase : Phase W R (fun i=>(l i:ℝ)) (fun i=>(u i:ℝ))) {k : ℕ} (kw : k≤128*W)
    {c : ℝ} (c0 : 0≤c) (c1 : c≤W) :
    (scaledNode l k:ℝ)≤128*mass W R (k/128) c ∧
      128*mass W R (k/128) c≤(scaledNode u k:ℝ) := by
  have base : (k:ℝ)=64*((k/64:ℕ):ℝ)+((k%64:ℕ):ℝ) := by exact_mod_cast (Nat.div_add_mod k 64).symm
  have rem0 : (0:ℝ)≤(k%64:ℕ) := Nat.cast_nonneg _
  have rem1 : ((k%64:ℕ):ℝ)<64 := by exact_mod_cast Nat.mod_lt k (by decide : 0<64)
  have floor : ⌊(k:ℝ)/64⌋₊=k/64 :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith only [base,rem0],by linarith only [base,rem1]⟩
  have kwr : (k:ℝ)≤128*W := by exact_mod_cast kw
  have h:=phase (k/128) c (by positivity) (by linarith) c0 c1
  change Blend _ _ _≤_ ∧ _≤Blend _ _ _ at h
  rw [show (2:ℝ)*(k/128)=(k:ℝ)/64 by ring,floor] at h
  have pl:=mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ)≤64)
  have pu:=mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ)≤64)
  rw [scale_values] at pl pu
  constructor <;> linarith only [pl,pu]

private theorem unit_mono {W : ℕ} (wp : 0<W) (R : Finset ℤ) (hr : ∀r∈R,0≤r ∧ r<(W:ℤ))
    {a b c : ℝ} (ab : a≤b) (bw : b≤W) (c0 : 0≤c) (cw : c≤W) : mass W R a c≤mass W R b c := by
  have h : raw (tile W R) (2*c) (2*a)≤raw (tile W R) (2*c) (2*b) := by
    apply sum_le_sum;intro k _
    apply max_le_max_left
    linarith only [ab]
  rw [tile_raw wp R hr (ab.trans bw) c0 cw,tile_raw wp R hr bw c0 cw] at h
  linarith

theorem scale_cell {W : ℕ} (wp : 0<W) (R : Finset ℤ) (hr : ∀r∈R,0≤r ∧ r<(W:ℤ))
    {l u : ℕ→ℕ} (phase : Phase W R (fun i=>(l i:ℝ)) (fun i=>(u i:ℝ)))
    {a : ℝ} (a0 : 0≤a) (aW : a<W) (c : ℝ) :
    let j:=⌊128*a⌋₊
    (scaledNode l j:ℝ)≤128*mass W R a c ∧ 128*mass W R a c≤(scaledNode u (j+1):ℝ) := by
  let j:=⌊128*a⌋₊
  have h0 : (j:ℝ)≤128*a := Nat.floor_le (by linarith : 0≤128*a)
  have h1 : 128*a<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have jw : j<128*W := by
    exact_mod_cast (show (j:ℝ)<128*W by linarith)
  have endW : ((j+1:ℕ):ℝ)/128≤W := by
    have q : ((j+1:ℕ):ℝ)≤128*W := by exact_mod_cast (show j+1≤128*W by omega)
    linarith
  obtain ⟨v,v0,vw,eq⟩:=reduce_center wp c
  rw [eq R a]
  have L:=unit_mono wp R hr (by linarith : (j:ℝ)/128≤a) aW.le v0 vw
  have U:=unit_mono wp R hr (by push_cast;linarith : a≤((j+1:ℕ):ℝ)/128) endW v0 vw
  have first:=scale_node phase jw.le v0 vw
  have last:=scale_node phase (by omega : j+1≤128*W) v0 vw
  change (scaledNode l j:ℝ)≤_ ∧ _≤(scaledNode u (j+1):ℝ)
  constructor <;> linarith only [L,U,first.1,last.2]

/-- Each normalized bound is compared to the near or far end of the
1/128-wide radius cell, with its denominator in the direction of the bound. -/
theorem normalized_cell {Q j low high lo hi : ℕ} {a m : ℝ} (jp : 0<j) (ap : 0<a)
    (lower : (j:ℝ)≤128*a) (upper : 128*a≤j+1)
    (encl : (low:ℝ)≤128*m ∧ 128*m≤high)
    (loTest : lo*(j+1)^2≤Q*128*low) (hiTest : Q*128*high≤hi*j^2) :
    (lo:ℝ)≤Q*m/a^2 ∧ Q*m/a^2≤(hi:ℝ) := by
  have ltest : (lo:ℝ)*(j+1)^2≤Q*128*low := by exact_mod_cast loTest
  have htest : (Q:ℝ)*128*high≤hi*j^2 := by exact_mod_cast hiTest
  have lj:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by exact Nat.cast_nonneg _ : 0≤(j:ℝ)) lower 2) (Nat.cast_nonneg hi)
  have uj:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0≤128*a) upper 2) (Nat.cast_nonneg lo)
  have ml:=mul_le_mul_of_nonneg_left encl.1 (Nat.cast_nonneg Q); have mu:=mul_le_mul_of_nonneg_left encl.2 (Nat.cast_nonneg Q)
  rw [le_div_iff₀ (sq_pos_of_pos ap),div_le_iff₀ (sq_pos_of_pos ap)]
  constructor <;> nlinarith only [ltest,htest,lj,uj,ml,mu]

end
end LegendreP2.Greaves.Wheel
