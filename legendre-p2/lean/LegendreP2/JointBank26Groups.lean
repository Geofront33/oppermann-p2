module

public import LegendreP2.JointRecordedBank26

@[expose] public section

namespace LegendreP2.Joint.PrimeSegments
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
open Finset FiniteSieve FiniteTriangle Greaves MarkBuckets Cutpoints

def group (i : ℕ) : Group :=
  let a:=scoreAt i
  let b:=scoreAt (i+1)
  let v:=recorded i
  let massL:=v.lower/Bank.scale
  let massU:=Bank.highMass v.upper
  ⟨b, v.count, fun j=>(Elementary.enclose Grid.Q (First.lowerCut a) massL massU j).1,
    Bank.hiCoeff Grid.Q (First.upperCut b) massU⟩

theorem group_certificate (i : ℕ) (hi : i<128) (top : ℕ) :
    GroupCertificate Grid.Q top (bucket (scoreAt i) (scoreAt (i+1))) (group i) 1 := by
  let B:=bucket (scoreAt i) (scoreAt (i+1))
  let v:=recorded i
  let X:=First.lowerCut (scoreAt i)
  let U:=First.upperCut (scoreAt (i+1))
  have enc := recorded_sound i hi
  have ct : v.count=B.card := enc.size.trans (congrArg Finset.card (bucket_eq i hi).symm)
  have lower : (v.lower:ℝ)≤(2:ℝ)^70*∑p∈B,(p:ℝ)⁻¹ := by
    simpa only [v,B,bucket_eq i hi,mul_sum,div_eq_mul_inv] using enc.lower
  have upper : (2:ℝ)^70*(∑p∈B,(p:ℝ)⁻¹)≤v.upper := by
    simpa only [v,B,bucket_eq i hi,mul_sum,div_eq_mul_inv] using enc.upper
  have l : (v.lower/Bank.scale:ℕ)≤(Grid.Q:ℝ)*(∑p∈B,(p:ℝ)⁻¹) := by
    have scaled : (((v.lower/Bank.scale:ℕ):ℝ))*(Bank.scale:ℝ)≤v.lower :=
      by exact_mod_cast Nat.div_mul_le_self v.lower Bank.scale
    norm_num only [Bank.scale,Grid.Q,Nat.cast_pow,Nat.cast_ofNat,Nat.reducePow, Nat.cast_ofNat] at scaled ⊢
    linarith only [lower,scaled]
  have u : (Grid.Q:ℝ)*(∑p∈B,(p:ℝ)⁻¹)≤Bank.highMass v.upper := by
    apply le_trans _ (up_real v.upper Bank.scale (by decide))
    apply (le_div_iff₀ (by norm_num [Bank.scale])).mpr
    norm_num only [Bank.scale,Grid.Q,Nat.cast_pow,Nat.cast_ofNat,Nat.reducePow]
    linarith only [upper]
  have lx:=First.lowerCut_bounds (scoreAt i)
  have ux:=First.upperCut_bounds (scoreAt (i+1))
  have eu : edge (scoreAt (i+1))≤(U:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=128) (by decide) (Nat.cast_nonneg _)
    rw [edge,←Real.rpow_mul_natCast (by norm_num)]
    norm_num only [Nat.cast_ofNat]
    rw [show (scoreAt (i+1):ℝ)/128*128=scoreAt (i+1) by ring,Real.rpow_natCast]
    exact_mod_cast ux
  have upos : 0<U := by
    by_contra! h
    have e : U=0 := by omega
    change 2^scoreAt (i+1)≤U^128 at ux
    simp [e] at ux
  have px (p : ℕ) (hp : p∈B) : X≤p :=
    Nat.cast_le.mp (((scored_iff _ _).mp lx.2).trans (mem_filter.mp hp).2.2.1)
  have pu (p : ℕ) (hp : p∈B) : p≤U :=
    Nat.cast_le.mp ((mem_filter.mp hp).2.2.2.le.trans eu)
  have pr (p : ℕ) (hp : p∈B) := (mem_filter.mp hp).2.1
  refine ⟨by change 0<2816+4*(i+1);omega,fun _=>by change B.card≤v.count;exact ct.ge,pr,
    fun p hp=>(scored_iff _ _).mpr (mem_filter.mp hp).2.2.2.le,?_⟩
  intro j _
  simp only [one_pow,one_mul]
  exact ⟨(Elementary.reciprocal_enclose B (by decide : 0<Grid.Q) lx.1 px l u j).1,
    Bank.hiCoeff_sound B (by decide : 0<Grid.Q) upos (fun p hp=>(pr p hp).pos) pu u j⟩

end LegendreP2.Joint.PrimeSegments
