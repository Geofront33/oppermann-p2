module

public import LegendreP2.GreavesWheelPositions

@[expose] public section

namespace LegendreP2.Greaves.Wheel.Full
open FiniteSieve SimdWords
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
set_option Elab.async false

open Finset

private theorem tile_sum {W : ℕ} (hW : 0<W) (R : Finset ℤ)
    (rangeR : ∀r∈R,0≤r ∧ r<(W:ℤ)) (f : ℤ→ℕ) :
    ∑k∈tile W R,f k = ∑r∈R,(f (r-W)+f r+f (r+W)) := by
  classical
  have inj : ∀p∈R×ˢthreePeriods,∀q∈R×ˢthreePeriods,
      p.1+(p.2:ℤ)*W=q.1+q.2*W → p=q := by
    rintro ⟨r,i⟩ hp ⟨s,j⟩ hq e
    obtain ⟨ar,br⟩:=rangeR r (mem_product.mp hp).1
    obtain ⟨as',bs⟩:=rangeR s (mem_product.mp hq).1
    change r+i*(W:ℤ)=s+j*W at e
    have m:=congrArg (fun t : ℤ=>t%(W:ℤ)) e
    simp only [Int.add_mul_emod_self_right,Int.emod_eq_of_lt ar br,Int.emod_eq_of_lt as' bs] at m
    have eq : r=s := m
    subst s
    have z:=add_left_cancel e
    have nz : (W:ℤ)≠0 := by exact_mod_cast hW.ne'
    simpa using (mul_right_cancel₀ nz z : i=j)
  rw [tile,Finset.sum_image inj,Finset.sum_product]
  apply sum_congr rfl;intro r _
  simp [threePeriods,add_assoc,sub_eq_add_neg]

private def powers (W : ℕ) (left : ℤ) (r : ℕ) : ℕ :=
  let f:=fun k : ℤ=>radix^(2*k-left).toNat
  f ((r:ℤ)-W)+f r+f (r+W)

private def arithmetic (W : ℕ) (P : Finset ℕ) (left : ℤ) (stop : ℕ) : ℕ :=
  ∑r∈range stop,if ∀p∈P,¬p∣r then powers W left r else 0

private theorem locations_sum (W : ℕ) (wp : 0<W) (P : Finset ℕ) (left : ℤ) :
    code (tile W ((residues W P).image (fun r : ℕ=>(r:ℤ)))) left = arithmetic W P left W := by
  classical
  let R:=(residues W P).image (fun r : ℕ=>(r:ℤ))
  have mem (r : ℤ) (h : r∈R) : 0≤r ∧ r<(W:ℤ) := by
    change r∈(residues W P).image (fun v : ℕ=>(v:ℤ)) at h
    obtain ⟨v,hv,rfl⟩:=mem_image.mp h
    exact ⟨by positivity,by exact_mod_cast mem_range.mp (mem_filter.mp hv).1⟩
  rw [code,tile_sum wp R mem]
  dsimp only [R]
  rw [sum_image (fun x _ y _ e=>Int.ofNat_inj.mp e)]
  rw [arithmetic,←sum_filter]
  rfl

private theorem computational_word : pointWord=arithmetic 2310 primes (-4622) 2310 := by rfl

theorem pointWord_eq : pointWord=code points (-(4622:ℤ)) :=
  computational_word.trans (locations_sum 2310 (by decide) primes (-4622)).symm

theorem point_spec (i : ℕ) : digit pointWord i=hit points (-(4622:ℤ)+i) :=
  (congrArg (fun b : ℕ=>digit b i) pointWord_eq).trans (code_digit points _ locations i)

end LegendreP2.Greaves.Wheel.Full
